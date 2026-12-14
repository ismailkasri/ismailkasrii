const axios = require('axios');
const http = require('http');

// ==========================================
// 1. Configuration & Constants
// ==========================================
const TELEGRAM_BOT_TOKEN = process.env.TELEGRAM_BOT_TOKEN;
const TELEGRAM_CHAT_ID = process.env.TELEGRAM_CHAT_ID;

if (!TELEGRAM_BOT_TOKEN || !TELEGRAM_CHAT_ID) {
  console.error('❌ Error: Missing required environment variables: TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID');
  process.exit(1);
}

const PORT = process.env.PORT || 10000;

// Free APIs (BSC Network)
const GECKO_NEW_POOLS_URL = 'https://api.geckoterminal.com/api/v2/networks/bsc/new_pools?include=base_token,dex&page=1';
const GECKO_TOKEN_PRICE_BASE_URL = 'https://api.geckoterminal.com/api/v2/simple/networks/bsc/token_price';
const GOPLUS_BSC_URL = 'https://api.gopluslabs.io/api/v1/token_security/56';

// Special Addresses to Exclude from Top 10 Holders Calculation
const FOUR_MEME_MANAGER = '0x5c952063c7fc8610ffdb798152d69f0b9550762b';
const DEAD_ADDRESS = '0x000000000000000000000000000000000000dead';
const ZERO_ADDRESS = '0x0000000000000000000000000000000000000000';

// Discovery & Filter Thresholds
const DISCOVERY_INTERVAL_MS = 60 * 1000;          // Poll new_pools every 60s
const MAX_TOKEN_AGE_MINUTES = 45;                 // Age < 45 minutes
const MIN_M5_VOLUME_USD = 1000;                   // 5m volume > $1,000
const MIN_M5_BUYS = 5;                            // 5m buys >= 5

// GoPlus Security Thresholds
const MAX_TAX_PERCENT = 5;                        // Buy & Sell tax <= 5% (when available)
const MAX_TOP10_PERCENT = 25;                     // Top 10 holders < 25% (when available)
const REJECT_COOLDOWN_MS = 5 * 60 * 1000;         // Avoid re-checking rejected coins for 5m

// Hard Sleep After Sending Alert
const HARD_PAUSE_DURATION_MS = 10 * 60 * 1000;    // 10 minutes hard sleep

// Multiplier Tracker Settings
const MULTIPLIER_LEVELS = [1.5, 2, 3, 5, 8, 10, 15, 20, 50];
const MULTIPLIER_CHECK_INTERVAL_MS = 60 * 1000;   // Every 60s
const MULTIPLIER_TRACK_DURATION_MS = 3 * 60 * 60 * 1000; // 3 hours
const GECKO_BATCH_SIZE = 30;

// GeckoTerminal Rate-Limit Guard (Anti-429)
const GECKO_MIN_SPACING_MS = 25 * 1000;           // At least 25s between any two GeckoTerminal calls
const GECKO_429_COOLDOWN_MS = 90 * 1000;          // Pause GeckoTerminal calls 90s if 429 occurs

// Cleanup Interval
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000;

// In-Memory State
const alertedTokens = new Set();                  // tokenLower
const rejectedTokensCache = new Map();            // tokenLower -> rejectedAt timestamp
const trackedTokens = new Map();                  // tokenLower -> { messageId, symbol, initialMC, initialPriceUsd, totalSupply, alertTime, lastMultiplier }

let isSleeping = false;
let sleepUntil = 0;
let sleepTimer = null;

let isScanningNewPools = false;
let isCheckingMultipliers = false;

// GeckoTerminal Shared Rate-Limit State
let lastGeckoCallAt = 0;
let geckoRateLimitUntil = 0;
let geckoRequestLock = Promise.resolve();

// ==========================================
// 2. Helper Functions
// ==========================================
function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function getSleepRemainingMinutes() {
  if (!isSleeping || sleepUntil <= Date.now()) return 0;
  return Number(((sleepUntil - Date.now()) / 60000).toFixed(1));
}

function escapeHtml(text) {
  try {
    if (text === null || text === undefined) return '';
    return String(text)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
  } catch (err) {
    return '';
  }
}

function formatUsd(amount) {
  try {
    if (!Number.isFinite(amount) || amount <= 0) return '$0';
    if (amount >= 1_000_000) return `$${(amount / 1_000_000).toFixed(2)}M`;
    if (amount >= 1_000) return `$${(amount / 1_000).toFixed(2)}K`;
    return `$${amount.toFixed(0)}`;
  } catch (err) {
    return '$0';
  }
}

function formatPriceUsd(price) {
  try {
    if (!Number.isFinite(price) || price <= 0) return '$0';
    if (price >= 1) return `$${price.toFixed(4)}`;
    if (price >= 0.01) return `$${price.toFixed(5)}`;
    if (price >= 0.0001) return `$${price.toFixed(6)}`;
    return `$${price.toFixed(8)}`;
  } catch (err) {
    return '$0';
  }
}

function formatMultiplierMc(amount) {
  try {
    if (!Number.isFinite(amount) || amount <= 0) return '0';
    if (amount >= 1_000_000) return `${(amount / 1_000_000).toFixed(1)}M`;
    if (amount >= 1_000) return `${(amount / 1_000).toFixed(1)}K`;
    return `${amount.toFixed(0)}`;
  } catch (err) {
    return '0';
  }
}

function formatElapsedTime(alertTime) {
  try {
    const totalMinutes = Math.max(0, Math.floor((Date.now() - alertTime) / 60000));
    const hours = Math.floor(totalMinutes / 60);
    const minutes = totalMinutes % 60;
    if (hours > 0) {
      return `${hours}h:${minutes}m`;
    }
    return `${minutes}m`;
  } catch (err) {
    return '0m';
  }
}

// ==========================================
// 3. Centralized GeckoTerminal Request Guard (Anti-429)
// ==========================================
function geckoGet(url) {
  const run = async () => {
    try {
      const now = Date.now();
      if (now < geckoRateLimitUntil) {
        const waitLeft = Math.ceil((geckoRateLimitUntil - now) / 1000);
        console.log(`⏳ Skipping GeckoTerminal call (429 cooldown: ${waitLeft}s left)`);
        return null;
      }

      const elapsed = now - lastGeckoCallAt;
      if (elapsed < GECKO_MIN_SPACING_MS) {
        await sleep(GECKO_MIN_SPACING_MS - elapsed);
      }

      if (Date.now() < geckoRateLimitUntil) {
        return null;
      }

      lastGeckoCallAt = Date.now();
      const response = await axios.get(url, {
        headers: {
          Accept: 'application/json;version=20230203',
          'User-Agent': 'Mozilla/5.0 (compatible; BscVolumeMonitor/1.0)',
        },
        timeout: 10000,
      });

      return response.data;
    } catch (err) {
      if (err.response?.status === 429) {
        geckoRateLimitUntil = Date.now() + GECKO_429_COOLDOWN_MS;
        console.warn(`⚠️ GeckoTerminal 429 Too Many Requests. Cooling down for ${GECKO_429_COOLDOWN_MS / 1000}s...`);
      } else {
        console.error('⚠️ GeckoTerminal request failed:', err.message);
      }
      return null;
    }
  };

  const next = geckoRequestLock.then(run, run);
  geckoRequestLock = next.catch(() => null);
  return next;
}

// ==========================================
// 4. GoPlus Security API Analysis (BSC Chain 56)
// ==========================================
async function analyzeTokenWithGoPlus(candidate) {
  try {
    const addrLower = candidate.tokenAddress.toLowerCase();
    const res = await axios.get(GOPLUS_BSC_URL, {
      params: { contract_addresses: addrLower },
      timeout: 8000,
    });

    const sec = res?.data?.code === 1 ? res?.data?.result?.[addrLower] : null;

    // If token is brand new and not yet indexed by GoPlus, allow it to pass (is_honeypot is undefined)
    if (!sec) {
      return {
        passed: true,
        honeypotStatus: 'Pending ⏳ (Too New)',
        buyTaxPercent: null,
        sellTaxPercent: null,
        top10Percent: null,
      };
    }

    if ((!candidate.name || candidate.name === 'Unknown Token') && sec.token_name) {
      candidate.name = sec.token_name;
    }
    if ((!candidate.symbol || candidate.symbol === 'UNKNOWN') && sec.token_symbol) {
      candidate.symbol = sec.token_symbol;
    }
    if (Number(sec.total_supply) > 0) {
      candidate.totalSupply = Number(sec.total_supply);
    }

    // 1. Honeypot check: Reject ONLY if confirmed is_honeypot === "1"
    if (sec.is_honeypot === '1') {
      return { passed: false, reason: 'Confirmed honeypot (is_honeypot=1)' };
    }

    const honeypotStatus =
      sec.is_honeypot === '0' ? 'Safe ✅ (Not Honeypot)' : 'Pending ⏳ (Too New)';

    // 2. Buy & Sell tax check (<= 5%) — applied only if values are available
    let buyTaxPercent = null;
    let sellTaxPercent = null;

    if (sec.buy_tax !== undefined && sec.buy_tax !== null && sec.buy_tax !== '') {
      const parsedBuyTax = Number(sec.buy_tax) * 100;
      if (Number.isFinite(parsedBuyTax)) {
        if (parsedBuyTax > MAX_TAX_PERCENT) {
          return {
            passed: false,
            reason: `High buy tax (${parsedBuyTax.toFixed(1)}% > ${MAX_TAX_PERCENT}%)`,
          };
        }
        buyTaxPercent = parsedBuyTax;
      }
    }

    if (sec.sell_tax !== undefined && sec.sell_tax !== null && sec.sell_tax !== '') {
      const parsedSellTax = Number(sec.sell_tax) * 100;
      if (Number.isFinite(parsedSellTax)) {
        if (parsedSellTax > MAX_TAX_PERCENT) {
          return {
            passed: false,
            reason: `High sell tax (${parsedSellTax.toFixed(1)}% > ${MAX_TAX_PERCENT}%)`,
          };
        }
        sellTaxPercent = parsedSellTax;
      }
    }

    // 3. Top 10 Holders check (< 25%) — applied only if holders list is available
    let top10Percent = null;

    if (Array.isArray(sec.holders) && sec.holders.length > 0) {
      const excludedAddresses = new Set([
        FOUR_MEME_MANAGER,
        ZERO_ADDRESS,
        DEAD_ADDRESS,
        candidate.poolAddress.toLowerCase(),
      ]);
      if (Array.isArray(sec.dex)) {
        for (const dexItem of sec.dex) {
          if (dexItem?.pair) {
            excludedAddresses.add(String(dexItem.pair).toLowerCase());
          }
        }
      }

      const nonLpHolders = [];
      for (const h of sec.holders) {
        const holderAddr = String(h.address || '').toLowerCase();
        const tag = String(h.tag || '').toLowerCase();

        if (!holderAddr || excludedAddresses.has(holderAddr)) continue;
        if (tag.includes('pancakeswap') || tag.includes('four.meme') || tag.includes('null address')) {
          continue;
        }

        const pct = Number(h.percent || 0) * 100;
        if (Number.isFinite(pct) && pct > 0) {
          nonLpHolders.push(pct);
        }
        if (nonLpHolders.length >= 10) break;
      }

      top10Percent = nonLpHolders.reduce((sum, p) => sum + p, 0);
      if (top10Percent >= MAX_TOP10_PERCENT) {
        return {
          passed: false,
          reason: `Top 10 holders too concentrated (${top10Percent.toFixed(2)}% >= ${MAX_TOP10_PERCENT}%)`,
        };
      }
    }

    return {
      passed: true,
      honeypotStatus,
      buyTaxPercent,
      sellTaxPercent,
      top10Percent,
    };
  } catch (err) {
    return { passed: false, reason: `GoPlus request failed: ${err.message}` };
  }
}

// ==========================================
// 5. Hard Sleep Control (10 Minutes After Alert)
// ==========================================
function activateHardSleep() {
  try {
    isSleeping = true;
    sleepUntil = Date.now() + HARD_PAUSE_DURATION_MS;

    if (sleepTimer) {
      clearTimeout(sleepTimer);
    }

    console.log(
      `😴 Hard sleep activated for ${HARD_PAUSE_DURATION_MS / 60000} minutes. New pool scanning paused; multiplier tracker remains active.`
    );

    sleepTimer = setTimeout(() => {
      try {
        isSleeping = false;
        sleepUntil = 0;
        sleepTimer = null;
        console.log('🔥 Bot woke up from 10-minute sleep! Resuming BSC new pools scanning...');
      } catch (err) {
        console.error('⚠️ Error waking up from sleep:', err.message);
      }
    }, HARD_PAUSE_DURATION_MS);
  } catch (err) {
    console.error('⚠️ Error in activateHardSleep:', err.message);
  }
}

// ==========================================
// 6. Telegram Alerts & Multiplier Tracker
// ==========================================
async function sendTelegramAlert(candidate, security) {
  try {
    const safeName = escapeHtml(candidate.name || 'Unknown Token');
    const safeSymbol = escapeHtml(candidate.symbol || 'UNKNOWN');
    const safeDex = escapeHtml(candidate.dexName || 'BSC DEX');
    const tokenAddr = candidate.tokenAddress;
    const poolAddr = candidate.poolAddress;

    const securityDisplay = security.honeypotStatus || 'Pending ⏳ (Too New)';

    const top10Display =
      security.top10Percent !== null && Number.isFinite(security.top10Percent)
        ? `${security.top10Percent.toFixed(2)}%`
        : 'N/A (Pending)';

    const buyTaxDisplay =
      security.buyTaxPercent !== null && Number.isFinite(security.buyTaxPercent)
        ? `${security.buyTaxPercent.toFixed(1)}%`
        : 'N/A';

    const sellTaxDisplay =
      security.sellTaxPercent !== null && Number.isFinite(security.sellTaxPercent)
        ? `${security.sellTaxPercent.toFixed(1)}%`
        : 'N/A';

    const message = [
      `🟡🚨 <b>NEW BNB VOLUME ALERT!</b> 🚨🟡`,
      `🏆 <b>${safeName} ($${safeSymbol})</b>`,
      `📌 <i>DEX: ${safeDex}</i>`,
      ``,
      `💵 <b>Price (USD):</b> <code>${formatPriceUsd(candidate.priceUsd)}</code>`,
      `💎 <b>Market Cap (MC):</b> <code>${formatUsd(candidate.marketCapUsd)}</code>`,
      `💰 <b>Volume (Last 5m):</b> <code>${formatUsd(candidate.volumeM5)}</code>`,
      `📊 <b>5m Txs:</b> <code>${candidate.buysM5} Buys / ${candidate.sellsM5} Sells</code>`,
      `⏱ <b>Pool Age:</b> <code>${candidate.ageMinutes.toFixed(1)} min</code>`,
      ``,
      `🛡 <b>GoPlus Security:</b> <code>${securityDisplay}</code>`,
      `👥 <b>Top 10 Holders:</b> <code>${top10Display}</code>`,
      `⚖️ <b>Taxes:</b> <code>Buy: ${buyTaxDisplay} | Sell: ${sellTaxDisplay}</code>`,
      ``,
      `📋 <b>Contract Address (CA):</b>`,
      `<code>${tokenAddr}</code>`,
      ``,
      `🔗 <b>Quick Links:</b>`,
      `<a href="https://four.meme/token/${tokenAddr}">Four.meme</a> • ` +
        `<a href="https://www.geckoterminal.com/bsc/pools/${poolAddr}">GeckoTerminal</a> • ` +
        `<a href="https://gmgn.ai/bsc/token/${tokenAddr}">GMGN (BSC)</a>`,
    ].join('\n');

    const url = `https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/sendMessage`;
    const response = await axios.post(
      url,
      {
        chat_id: TELEGRAM_CHAT_ID,
        text: message,
        parse_mode: 'HTML',
        disable_web_page_preview: true,
      },
      { timeout: 8000 }
    );

    const messageId = response?.data?.result?.message_id || null;
    console.log(
      `✅ BSC alert sent: $${candidate.symbol} (${tokenAddr}) | 5m Vol: ${formatUsd(candidate.volumeM5)} [msg_id: ${messageId}]`
    );
    return messageId;
  } catch (err) {
    console.error(
      '❌ Failed to send Telegram message:',
      err.response?.data?.description || err.message
    );
    return null;
  }
}

async function sendMultiplierReply(tokenAddr, tracker, multiplier, currentMC) {
  try {
    const elapsed = formatElapsedTime(tracker.alertTime);
    const safeSymbol = escapeHtml(tracker.symbol || 'UNKNOWN');
    const text = `🟡 $${safeSymbol} ${multiplier.toFixed(1)}x 💹 ${formatMultiplierMc(tracker.initialMC)} ↗️ ${formatMultiplierMc(currentMC)} in ${elapsed}`;

    const url = `https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/sendMessage`;
    await axios.post(
      url,
      {
        chat_id: TELEGRAM_CHAT_ID,
        text,
        parse_mode: 'HTML',
        reply_to_message_id: tracker.messageId,
        allow_sending_without_reply: true,
        disable_web_page_preview: true,
      },
      { timeout: 8000 }
    );

    console.log(`🚀 BSC Multiplier alert sent: $${tracker.symbol} ${multiplier.toFixed(1)}x (${tokenAddr})`);
    return true;
  } catch (err) {
    console.error(
      `❌ Failed to send multiplier reply for $${tracker.symbol} (${tokenAddr}):`,
      err.response?.data?.description || err.message
    );
    return false;
  }
}

async function fetchGeckoTokenPrices(addresses) {
  const priceMap = new Map();
  try {
    if (!Array.isArray(addresses) || addresses.length === 0) return priceMap;

    for (let i = 0; i < addresses.length; i += GECKO_BATCH_SIZE) {
      const chunk = addresses.slice(i, i + GECKO_BATCH_SIZE);
      const data = await geckoGet(`${GECKO_TOKEN_PRICE_BASE_URL}/${chunk.join(',')}`);
      const tokenPrices = data?.data?.attributes?.token_prices;

      if (tokenPrices && typeof tokenPrices === 'object') {
        for (const addr of chunk) {
          const p = Number(tokenPrices[addr]);
          if (Number.isFinite(p) && p > 0) {
            priceMap.set(addr, p);
          }
        }
      }
    }
  } catch (err) {
    console.error('⚠️ Error in fetchGeckoTokenPrices:', err.message);
  }
  return priceMap;
}

async function checkAllMultipliers() {
  if (isCheckingMultipliers) return;
  isCheckingMultipliers = true;

  try {
    const now = Date.now();
    const activeAddresses = [];

    for (const [addr, tracker] of trackedTokens.entries()) {
      if (now - tracker.alertTime >= MULTIPLIER_TRACK_DURATION_MS) {
        trackedTokens.delete(addr);
        console.log(`⏹️ Multiplier tracking ended (3h limit) for $${tracker.symbol} (${addr})`);
      } else {
        activeAddresses.push(addr);
      }
    }

    if (activeAddresses.length === 0) return;

    const pricesMap = await fetchGeckoTokenPrices(activeAddresses);
    if (pricesMap.size === 0) return;

    for (const addr of activeAddresses) {
      const tracker = trackedTokens.get(addr);
      if (!tracker || tracker.initialMC <= 0) continue;

      const currentPrice = pricesMap.get(addr);
      if (!currentPrice || currentPrice <= 0) continue;

      let currentMC = 0;
      if (tracker.initialPriceUsd > 0) {
        currentMC = tracker.initialMC * (currentPrice / tracker.initialPriceUsd);
      } else {
        currentMC = currentPrice * (tracker.totalSupply || 1_000_000_000);
      }

      let targetLevel = null;
      for (const level of MULTIPLIER_LEVELS) {
        if (level > tracker.lastMultiplier && currentMC >= tracker.initialMC * level) {
          targetLevel = level;
        }
      }

      if (targetLevel !== null) {
        const sent = await sendMultiplierReply(addr, tracker, targetLevel, currentMC);
        if (sent) {
          tracker.lastMultiplier = targetLevel;
        }
        await sleep(300);
      }
    }
  } catch (err) {
    console.error('⚠️ Error in checkAllMultipliers:', err.message);
  } finally {
    isCheckingMultipliers = false;
  }
}

// ==========================================
// 7. GeckoTerminal New Pools Scanner (Top 1 Pick)
// ==========================================
function parseGeckoNewPools(payload) {
  const candidates = [];

  try {
    const pools = payload?.data;
    if (!Array.isArray(pools) || pools.length === 0) return candidates;

    const includedTokens = new Map();
    const includedDexes = new Map();
    if (Array.isArray(payload.included)) {
      for (const item of payload.included) {
        if (item.type === 'token' && item.id) {
          includedTokens.set(item.id, item.attributes || {});
        } else if (item.type === 'dex' && item.id) {
          includedDexes.set(item.id, item.attributes?.name || item.id);
        }
      }
    }

    const now = Date.now();

    for (const pool of pools) {
      const attr = pool?.attributes;
      if (!attr) continue;

      const baseTokenId = pool?.relationships?.base_token?.data?.id || '';
      const tokenAddress = baseTokenId.replace(/^bsc_/i, '').toLowerCase();
      if (!tokenAddress || !tokenAddress.startsWith('0x')) continue;

      if (alertedTokens.has(tokenAddress)) continue;

      const rejectedAt = rejectedTokensCache.get(tokenAddress);
      if (rejectedAt && now - rejectedAt < REJECT_COOLDOWN_MS) continue;

      const createdMs = Date.parse(attr.pool_created_at);
      if (!Number.isFinite(createdMs)) continue;

      const ageMinutes = (now - createdMs) / 60000;
      if (ageMinutes < 0 || ageMinutes >= MAX_TOKEN_AGE_MINUTES) continue;

      const volumeM5 = Number(attr.volume_usd?.m5) || 0;
      const buysM5 = Number(attr.transactions?.m5?.buys) || 0;
      const sellsM5 = Number(attr.transactions?.m5?.sells) || 0;

      if (volumeM5 <= MIN_M5_VOLUME_USD || buysM5 < MIN_M5_BUYS) continue;

      const tokenMeta = includedTokens.get(baseTokenId) || {};
      const dexId = pool?.relationships?.dex?.data?.id || '';
      const dexName = includedDexes.get(dexId) || dexId || 'BSC DEX';

      const fallbackSymbol = attr.name ? String(attr.name).split('/')[0].trim() : 'UNKNOWN';
      const priceUsd = Number(attr.base_token_price_usd) || 0;
      const marketCapUsd = Number(attr.market_cap_usd) || Number(attr.fdv_usd) || 0;

      candidates.push({
        tokenAddress,
        poolAddress: String(attr.address || '').toLowerCase(),
        name: tokenMeta.name || fallbackSymbol,
        symbol: tokenMeta.symbol || fallbackSymbol,
        dexName,
        priceUsd,
        marketCapUsd,
        totalSupply: 1_000_000_000,
        volumeM5,
        buysM5,
        sellsM5,
        ageMinutes,
      });
    }
  } catch (err) {
    console.error('⚠️ Error parsing GeckoTerminal new_pools payload:', err.message);
  }

  candidates.sort((a, b) => b.volumeM5 - a.volumeM5);
  return candidates;
}

async function scanNewBscPools() {
  if (isSleeping || isScanningNewPools) return;
  isScanningNewPools = true;

  try {
    const payload = await geckoGet(GECKO_NEW_POOLS_URL);
    if (!payload) return;

    const candidates = parseGeckoNewPools(payload);
    if (candidates.length === 0) {
      console.log('🔎 Scanned BSC new_pools: 0 candidates met age/volume/buy filters.');
      return;
    }

    console.log(`🔎 Scanned BSC new_pools: ${candidates.length} active candidates found. Checking security (Top volume first)...`);

    for (const candidate of candidates) {
      if (isSleeping) break;

      const security = await analyzeTokenWithGoPlus(candidate);
      if (!security.passed) {
        console.log(`🚫 GoPlus rejected $${candidate.symbol} (${candidate.tokenAddress}): ${security.reason}`);
        rejectedTokensCache.set(candidate.tokenAddress, Date.now());
        await sleep(300);
        continue;
      }

      if (candidate.marketCapUsd <= 0 && candidate.priceUsd > 0 && candidate.totalSupply > 0) {
        candidate.marketCapUsd = candidate.priceUsd * candidate.totalSupply;
      }

      const messageId = await sendTelegramAlert(candidate, security);
      if (messageId) {
        alertedTokens.add(candidate.tokenAddress);

        if (candidate.marketCapUsd > 0) {
          trackedTokens.set(candidate.tokenAddress, {
            messageId,
            symbol: candidate.symbol || 'UNKNOWN',
            initialMC: candidate.marketCapUsd,
            initialPriceUsd: candidate.priceUsd,
            totalSupply: candidate.totalSupply || 1_000_000_000,
            alertTime: Date.now(),
            lastMultiplier: 1,
          });
        }

        activateHardSleep();
        break;
      }
    }
  } catch (err) {
    console.error('⚠️ Error in scanNewBscPools:', err.message);
  } finally {
    isScanningNewPools = false;
  }
}

function startSchedulers() {
  setTimeout(() => {
    scanNewBscPools();
  }, 2000);

  setInterval(() => {
    scanNewBscPools();
  }, DISCOVERY_INTERVAL_MS);

  setTimeout(() => {
    checkAllMultipliers();
    setInterval(() => {
      checkAllMultipliers();
    }, MULTIPLIER_CHECK_INTERVAL_MS);
  }, 30 * 1000);

  console.log('⏱️ Schedulers started: New Pools (60s) & Multiplier Tracker (60s, staggered by 30s)');
}

// ==========================================
// 8. Memory Cleanup
// ==========================================
function startMemoryCleanup() {
  setInterval(() => {
    try {
      const now = Date.now();
      let clearedRejects = 0;

      for (const [addr, rejectedAt] of rejectedTokensCache.entries()) {
        if (now - rejectedAt > REJECT_COOLDOWN_MS) {
          rejectedTokensCache.delete(addr);
          clearedRejects++;
        }
      }

      const statusLabel = isSleeping
        ? `Sleeping (${getSleepRemainingMinutes()}m left)`
        : 'Scanning Active';

      console.log(
        `🧹 Memory cleanup [${statusLabel}]: Cleared ${clearedRejects} rejected cache | Multiplier Tracked: ${trackedTokens.size} | Alerts Sent: ${alertedTokens.size}`
      );
    } catch (err) {
      console.error('⚠️ Error in memory cleanup:', err.message);
    }
  }, CLEANUP_INTERVAL_MS);
}

// ==========================================
// 9. Process Protection & Keep-Alive HTTP Server (Render)
// ==========================================
process.on('uncaughtException', (err) => {
  console.error('🛡️ Uncaught Exception caught:', err.message);
});

process.on('unhandledRejection', (reason) => {
  console.error('🛡️ Unhandled Rejection caught:', reason);
});

try {
  const server = http.createServer((req, res) => {
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(
      JSON.stringify({
        status: 'ok',
        chain: 'BSC',
        source: 'GeckoTerminal + GoPlus',
        pollingIntervalSeconds: 60,
        isSleeping,
        sleepRemainingMinutes: getSleepRemainingMinutes(),
        trackedMultipliers: trackedTokens.size,
        alertedCount: alertedTokens.size,
        uptimeSeconds: Math.floor(process.uptime()),
      })
    );
  });

  server.listen(PORT, () => {
    console.log(`🌐 Keep-alive HTTP server listening on port ${PORT}`);
  });
} catch (err) {
  console.error('⚠️ Unable to start HTTP server:', err.message);
}

// ==========================================
// 10. Start Bot
// ==========================================
function startBot() {
  try {
    console.log('🚀 Starting BSC GeckoTerminal + GoPlus Volume Sniper Bot (60s polling | 10m sleep after alert)...');
    startMemoryCleanup();
    startSchedulers();
  } catch (err) {
    console.error('❌ Startup error:', err.message);
  }
}

startBot();
