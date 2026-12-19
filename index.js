require('dotenv').config();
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
const BROWSER_USER_AGENT = 'Mozilla/5.0';

// Free APIs (BSC Network)
const DEXSCREENER_BOOSTS_URL = 'https://api.dexscreener.com/token-boosts/latest/v1';
const DEXSCREENER_PROFILES_URL = 'https://api.dexscreener.com/token-profiles/latest/v1';
const DEXSCREENER_TOKENS_URL = 'https://api.dexscreener.com/latest/dex/tokens';
const GOPLUS_BSC_URL = 'https://api.gopluslabs.io/api/v1/token_security/56';

// Special Addresses to Exclude from Whale Concentration Checks
const FOUR_MEME_MANAGER = '0x5c952063c7fc8610ffdb798152d69f0b9550762b';
const DEAD_ADDRESS = '0x000000000000000000000000000000000000dead';
const ZERO_ADDRESS = '0x0000000000000000000000000000000000000000';

// Golden Filter Thresholds (BSC 14m - 28m)
const DISCOVERY_INTERVAL_MS = 45 * 1000;          // Scan every 45s
const GOLDEN_MIN_AGE_MINUTES = 14;                // Min age: 14 minutes
const GOLDEN_MAX_AGE_MINUTES = 28;                // Max age: 28 minutes
const GOLDEN_MIN_H1_BUYS = 250;                   // >= 250 buys in 1h
const GOLDEN_MIN_H1_VOLUME_USD = 35000;           // > $35,000 volume in 1h
const GOLDEN_MIN_LIQUIDITY_USD = 10000;           // >= $10,000 liquidity (PancakeSwap/DEX)
const GOLDEN_MIN_FOURMEME_LIQ_USD = 4000;         // >= $4,000 liquidity (Four.meme)

// GoPlus Security Thresholds
const MAX_TAX_PERCENT = 5;                        // Buy & Sell tax <= 5%
const MAX_TOP10_PERCENT = 24;                     // Top 10 holders <= 24%
const MAX_TOP1_PERCENT = 4;                       // Top 1 single holder <= 4%

// Sleep & Cache Settings
const HARD_PAUSE_DURATION_MS = 10 * 60 * 1000;    // 10-minute sleep after alert
const REJECT_COOLDOWN_MS = 15 * 60 * 1000;        // Avoid re-checking failed coins for 15m
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000;
const DEX_429_COOLDOWN_MS = 60 * 1000;

// Multiplier Tracker Settings (45s via DexScreener)
const MULTIPLIER_LEVELS = [1.5, 2, 3, 5, 8, 10, 15, 20, 50];
const MULTIPLIER_CHECK_INTERVAL_MS = 45 * 1000;
const MULTIPLIER_TRACK_DURATION_MS = 3 * 60 * 60 * 1000; // 3 hours
const DEXSCREENER_BATCH_SIZE = 30;

// In-Memory State
const alertedTokens = new Set();                  // tokenLower
const rejectedTokensCache = new Map();            // tokenLower -> rejectedAt
const trackedTokens = new Map();                  // tokenLower -> { displayAddress, messageId, symbol, initialMC, initialPriceUsd, alertTime, lastMultiplier }

let isSleeping = false;
let sleepUntil = 0;
let sleepTimer = null;

let isScanningDexScreener = false;
let isCheckingMultipliers = false;
let dexRateLimitUntil = 0;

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
    if (amount >= 1_000) return `$${(amount / 1_000).toFixed(1)}K`;
    return `$${amount.toFixed(0)}`;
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
// 3. DexScreener HTTP Helper (User-Agent + 429 Protection)
// ==========================================
async function dexScreenerGet(url) {
  try {
    const now = Date.now();
    if (now < dexRateLimitUntil) {
      const waitSec = Math.ceil((dexRateLimitUntil - now) / 1000);
      console.log(`⏳ Skipping DexScreener call (429 cooldown: ${waitSec}s left)`);
      return null;
    }

    const res = await axios.get(url, {
      headers: {
        'User-Agent': BROWSER_USER_AGENT,
        Accept: 'application/json',
      },
      timeout: 8000,
    });

    return res.data;
  } catch (err) {
    if (err.response?.status === 429) {
      dexRateLimitUntil = Date.now() + DEX_429_COOLDOWN_MS;
      console.warn(`⚠️ DexScreener 429 Too Many Requests. Cooling down for ${DEX_429_COOLDOWN_MS / 1000}s...`);
    } else {
      console.error('⚠️ DexScreener request failed:', err.message);
    }
    return null;
  }
}

async function fetchLatestBscCandidateAddresses() {
  const addresses = new Set();
  try {
    const [boostsData, profilesData] = await Promise.all([
      dexScreenerGet(DEXSCREENER_BOOSTS_URL),
      dexScreenerGet(DEXSCREENER_PROFILES_URL),
    ]);

    const collectBsc = (list) => {
      if (!Array.isArray(list)) return;
      for (const item of list) {
        if (String(item?.chainId || '').toLowerCase() === 'bsc' && item?.tokenAddress) {
          addresses.add(String(item.tokenAddress).trim());
        }
      }
    };

    collectBsc(boostsData);
    collectBsc(profilesData);
  } catch (err) {
    console.error('⚠️ Error in fetchLatestBscCandidateAddresses:', err.message);
  }
  return [...addresses];
}

async function fetchBscPairsBatch(addresses) {
  const bestPairsByToken = new Map();
  try {
    if (!Array.isArray(addresses) || addresses.length === 0) return bestPairsByToken;

    const unique = [...new Set(addresses.map((a) => String(a).trim()).filter(Boolean))];

    for (let i = 0; i < unique.length; i += DEXSCREENER_BATCH_SIZE) {
      const chunk = unique.slice(i, i + DEXSCREENER_BATCH_SIZE);
      const data = await dexScreenerGet(`${DEXSCREENER_TOKENS_URL}/${chunk.join(',')}`);
      const pairs = data?.pairs;
      if (!Array.isArray(pairs)) continue;

      for (const pair of pairs) {
        if (String(pair?.chainId || '').toLowerCase() !== 'bsc') continue;
        const displayAddress = pair?.baseToken?.address;
        if (!displayAddress) continue;

        const tokenLower = displayAddress.toLowerCase();
        const liquidityUsd = Number(pair?.liquidity?.usd) || 0;
        const volumeH1 = Number(pair?.volume?.h1) || 0;
        const existing = bestPairsByToken.get(tokenLower);

        if (
          !existing ||
          liquidityUsd > existing.liquidityUsd ||
          (liquidityUsd === existing.liquidityUsd && volumeH1 > existing.volumeH1)
        ) {
          bestPairsByToken.set(tokenLower, {
            tokenLower,
            displayAddress,
            pairAddress: String(pair.pairAddress || '').toLowerCase(),
            dexId: String(pair.dexId || '').toLowerCase(),
            pairUrl: String(pair.url || '').toLowerCase(),
            name: pair?.baseToken?.name || 'Unknown Token',
            symbol: pair?.baseToken?.symbol || 'UNKNOWN',
            priceUsd: Number(pair.priceUsd) || 0,
            marketCapUsd: Number(pair.marketCap) || Number(pair.fdv) || 0,
            liquidityUsd,
            volumeH1,
            buysH1: Number(pair?.txns?.h1?.buys) || 0,
            sellsH1: Number(pair?.txns?.h1?.sells) || 0,
            pairCreatedAt: Number(pair.pairCreatedAt) || 0,
          });
        }
      }

      if (i + DEXSCREENER_BATCH_SIZE < unique.length) {
        await sleep(300);
      }
    }
  } catch (err) {
    console.error('⚠️ Error in fetchBscPairsBatch:', err.message);
  }
  return bestPairsByToken;
}

// ==========================================
// 4. GoPlus Security API Analysis (BSC Chain 56)
// ==========================================
async function analyzeTokenWithGoPlus(candidate) {
  try {
    const addrLower = candidate.tokenLower;
    const res = await axios.get(`${GOPLUS_BSC_URL}?contract_addresses=${addrLower}`, {
      headers: {
        'User-Agent': BROWSER_USER_AGENT,
        Accept: 'application/json',
      },
      timeout: 8000,
    });

    const sec = res?.data?.code === 1 ? res?.data?.result?.[addrLower] : null;
    if (!sec) {
      return { passed: false, reason: 'GoPlus security data unavailable' };
    }

    // 1. Immediate reject if honeypot === "1"
    if (sec.is_honeypot === '1') {
      return { passed: false, reason: 'Confirmed honeypot (is_honeypot=1)' };
    }

    // 2. Malicious owner / minting / trading pause checks
    if (sec.is_mintable === '1') {
      return { passed: false, reason: 'Mintable token detected (is_mintable=1)' };
    }
    if (sec.transfer_pausable === '1') {
      return { passed: false, reason: 'Trading can be paused (transfer_pausable=1)' };
    }
    if (sec.owner_change_balance === '1') {
      return { passed: false, reason: 'Owner can modify balances (owner_change_balance=1)' };
    }
    if (sec.can_take_back_ownership === '1') {
      return { passed: false, reason: 'Owner can reclaim ownership (can_take_back_ownership=1)' };
    }
    if (sec.cannot_sell_all === '1') {
      return { passed: false, reason: 'Cannot sell all tokens (cannot_sell_all=1)' };
    }

    // 3. Buy & Sell Tax checks (<= 5% when available)
    let buyTaxPercent = null;
    let sellTaxPercent = null;

    if (sec.buy_tax !== undefined && sec.buy_tax !== null && sec.buy_tax !== '') {
      const parsedBuy = Number(sec.buy_tax) * 100;
      if (Number.isFinite(parsedBuy)) {
        if (parsedBuy > MAX_TAX_PERCENT) {
          return {
            passed: false,
            reason: `Buy tax too high (${parsedBuy.toFixed(1)}% > ${MAX_TAX_PERCENT}%)`,
          };
        }
        buyTaxPercent = parsedBuy;
      }
    }

    if (sec.sell_tax !== undefined && sec.sell_tax !== null && sec.sell_tax !== '') {
      const parsedSell = Number(sec.sell_tax) * 100;
      if (Number.isFinite(parsedSell)) {
        if (parsedSell > MAX_TAX_PERCENT) {
          return {
            passed: false,
            reason: `Sell tax too high (${parsedSell.toFixed(1)}% > ${MAX_TAX_PERCENT}%)`,
          };
        }
        sellTaxPercent = parsedSell;
      }
    }

    // 4. Whale Concentration Check (Top 10 <= 24%, Top 1 <= 4% when holders list is available)
    let top10Percent = null;
    let top1Percent = null;

    if (Array.isArray(sec.holders) && sec.holders.length > 0) {
      const excludedAddresses = new Set([
        FOUR_MEME_MANAGER,
        ZERO_ADDRESS,
        DEAD_ADDRESS,
      ]);
      if (candidate.pairAddress) {
        excludedAddresses.add(candidate.pairAddress);
      }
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

      if (nonLpHolders.length > 0) {
        top1Percent = nonLpHolders[0];
        top10Percent = nonLpHolders.reduce((sum, p) => sum + p, 0);

        if (top10Percent > MAX_TOP10_PERCENT) {
          return {
            passed: false,
            reason: `Top 10 holders too concentrated (${top10Percent.toFixed(2)}% > ${MAX_TOP10_PERCENT}%)`,
          };
        }

        if (top1Percent > MAX_TOP1_PERCENT) {
          return {
            passed: false,
            reason: `Top 1 wallet exceeds limit (${top1Percent.toFixed(2)}% > ${MAX_TOP1_PERCENT}%)`,
          };
        }
      }
    }

    const honeypotStatus =
      sec.is_honeypot === '0' ? 'Safe ✅ (Not Honeypot)' : 'Pending ⏳ (Unverified)';

    return {
      passed: true,
      honeypotStatus,
      buyTaxPercent,
      sellTaxPercent,
      top10Percent,
      top1Percent,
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
      `😴 10-minute hard sleep activated. New BNB token discovery paused; DexScreener multiplier tracker remains active.`
    );

    sleepTimer = setTimeout(() => {
      try {
        isSleeping = false;
        sleepUntil = 0;
        sleepTimer = null;
        console.log('🔥 Bot woke up from 10-minute sleep! Resuming BSC Golden Filter scanning...');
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
    const displayCA = candidate.displayAddress;
    const dexLabel = candidate.isFourMeme ? 'Four.meme' : (candidate.dexId || 'PancakeSwap').toUpperCase();

    const top10Display =
      security.top10Percent !== null && Number.isFinite(security.top10Percent)
        ? `${security.top10Percent.toFixed(1)}%`
        : 'N/A';

    const buyTaxDisplay =
      security.buyTaxPercent !== null && Number.isFinite(security.buyTaxPercent)
        ? `${security.buyTaxPercent.toFixed(1)}%`
        : 'N/A';

    const sellTaxDisplay =
      security.sellTaxPercent !== null && Number.isFinite(security.sellTaxPercent)
        ? `${security.sellTaxPercent.toFixed(1)}%`
        : 'N/A';

    const message = [
      `🟡🚨 <b>NEW BNB ALPHA ALERT!</b> 🚨🟡`,
      `🏆 <b>${safeName} ($${safeSymbol})</b> — <i>${escapeHtml(dexLabel)}</i>`,
      ``,
      `💎 <b>MC:</b> <code>${formatUsd(candidate.marketCapUsd)}</code> | ⏱ <b>Age:</b> <code>${candidate.ageMinutes.toFixed(1)}m</code> | 🛡 <b>LP:</b> <code>${formatUsd(candidate.liquidityUsd)} 🔒</code>`,
      `💰 <b>Vol (1h):</b> <code>${formatUsd(candidate.volumeH1)}</code> | 📊 <b>Buys/Sells:</b> <code>${candidate.buysH1}/${candidate.sellsH1}</code>`,
      ``,
      `🔎 <b>Security:</b> <code>${security.honeypotStatus}</code>`,
      `👥 <b>Top 10:</b> <code>${top10Display}</code> | ⚖️ <b>Tax:</b> <code>${buyTaxDisplay}/${sellTaxDisplay}</code>`,
      ``,
      `📋 <b>CA:</b> <code>${displayCA}</code>`,
      ``,
      `🔗 <b>Quick Links:</b>`,
      `<a href="https://four.meme/token/${displayCA}">Four.meme</a> • ` +
        `<a href="https://dexscreener.com/bsc/${displayCA}">DexScreener</a> • ` +
        `<a href="https://gmgn.ai/bsc/token/${displayCA}">GMGN (BSC)</a>`,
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
      `✅ BSC GOLDEN ALERT SENT: $${candidate.symbol} (${displayCA}) | MC: ${formatUsd(candidate.marketCapUsd)} | Vol: ${formatUsd(candidate.volumeH1)} [msg_id: ${messageId}]`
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

async function sendMultiplierReply(tokenLower, tracker, multiplier, currentMC) {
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

    console.log(`🚀 BSC Multiplier alert sent: $${tracker.symbol} ${multiplier.toFixed(1)}x (${tracker.displayAddress})`);
    return true;
  } catch (err) {
    console.error(
      `❌ Failed to send multiplier reply for $${tracker.symbol} (${tokenLower}):`,
      err.response?.data?.description || err.message
    );
    return false;
  }
}

async function checkAllMultipliers() {
  if (isCheckingMultipliers) return;
  isCheckingMultipliers = true;

  try {
    const now = Date.now();
    const activeAddresses = [];

    for (const [tokenLower, tracker] of trackedTokens.entries()) {
      if (now - tracker.alertTime >= MULTIPLIER_TRACK_DURATION_MS) {
        trackedTokens.delete(tokenLower);
        console.log(`⏹️ Multiplier tracking ended (3h limit) for $${tracker.symbol} (${tracker.displayAddress})`);
      } else {
        activeAddresses.push(tracker.displayAddress);
      }
    }

    if (activeAddresses.length === 0) return;

    const pairsMap = await fetchBscPairsBatch(activeAddresses);
    if (pairsMap.size === 0) return;

    for (const [tokenLower, tracker] of trackedTokens.entries()) {
      if (!tracker || tracker.initialMC <= 0) continue;

      const pairInfo = pairsMap.get(tokenLower);
      if (!pairInfo) continue;

      let currentMC = pairInfo.marketCapUsd;
      if (currentMC <= 0 && pairInfo.priceUsd > 0 && tracker.initialPriceUsd > 0) {
        currentMC = tracker.initialMC * (pairInfo.priceUsd / tracker.initialPriceUsd);
      }
      if (currentMC <= 0) continue;

      let targetLevel = null;
      for (const level of MULTIPLIER_LEVELS) {
        if (level > tracker.lastMultiplier && currentMC >= tracker.initialMC * level) {
          targetLevel = level;
        }
      }

      if (targetLevel !== null) {
        const sent = await sendMultiplierReply(tokenLower, tracker, targetLevel, currentMC);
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
// 7. BSC Golden Filter Scanner (Every 45s)
// ==========================================
async function scanBscGoldenFilter() {
  if (isSleeping || isScanningDexScreener) return;
  isScanningDexScreener = true;

  try {
    const candidateAddresses = await fetchLatestBscCandidateAddresses();
    if (candidateAddresses.length === 0) return;

    const pairsMap = await fetchBscPairsBatch(candidateAddresses);
    if (pairsMap.size === 0) return;

    const now = Date.now();
    const goldenCandidates = [];

    for (const pair of pairsMap.values()) {
      if (alertedTokens.has(pair.tokenLower)) continue;

      const rejectedAt = rejectedTokensCache.get(pair.tokenLower);
      if (rejectedAt && now - rejectedAt < REJECT_COOLDOWN_MS) continue;

      if (!pair.pairCreatedAt || pair.marketCapUsd <= 0) continue;

      const ageMinutes = (now - pair.pairCreatedAt) / 60000;
      if (ageMinutes < GOLDEN_MIN_AGE_MINUTES || ageMinutes > GOLDEN_MAX_AGE_MINUTES) continue;

      if (pair.buysH1 < GOLDEN_MIN_H1_BUYS) continue;
      if (pair.buysH1 <= pair.sellsH1) continue;
      if (pair.volumeH1 <= GOLDEN_MIN_H1_VOLUME_USD) continue;

      const isFourMeme =
        pair.dexId.includes('four') || pair.pairUrl.includes('four.meme');
      const minLiquidity = isFourMeme ? GOLDEN_MIN_FOURMEME_LIQ_USD : GOLDEN_MIN_LIQUIDITY_USD;

      if (pair.liquidityUsd < minLiquidity) continue;

      goldenCandidates.push({
        ...pair,
        isFourMeme,
        ageMinutes,
      });
    }

    if (goldenCandidates.length === 0) {
      console.log(`🔎 Scanned ${pairsMap.size} BSC pairs on DexScreener: 0 matched Golden Filter (14-28m).`);
      return;
    }

    // Sort by highest 1h USD volume descending
    goldenCandidates.sort((a, b) => b.volumeH1 - a.volumeH1);
    console.log(
      `🎯 Golden Filter matched ${goldenCandidates.length} BSC token(s). Checking GoPlus security (highest 1h volume first)...`
    );

    for (const candidate of goldenCandidates) {
      if (isSleeping) break;

      const security = await analyzeTokenWithGoPlus(candidate);
      if (!security.passed) {
        console.log(
          `🚫 GoPlus rejected $${candidate.symbol} (${candidate.displayAddress}): ${security.reason}`
        );
        rejectedTokensCache.set(candidate.tokenLower, Date.now());
        await sleep(300);
        continue;
      }

      const messageId = await sendTelegramAlert(candidate, security);
      if (messageId) {
        alertedTokens.add(candidate.tokenLower);

        if (candidate.marketCapUsd > 0) {
          trackedTokens.set(candidate.tokenLower, {
            displayAddress: candidate.displayAddress,
            messageId,
            symbol: candidate.symbol || 'UNKNOWN',
            initialMC: candidate.marketCapUsd,
            initialPriceUsd: candidate.priceUsd,
            alertTime: Date.now(),
            lastMultiplier: 1,
          });
        }

        activateHardSleep();
        break;
      }
    }
  } catch (err) {
    console.error('⚠️ Error in scanBscGoldenFilter:', err.message);
  } finally {
    isScanningDexScreener = false;
  }
}

function startSchedulers() {
  setTimeout(() => {
    scanBscGoldenFilter();
  }, 2000);

  // Scan DexScreener every 45s
  setInterval(() => {
    scanBscGoldenFilter();
  }, DISCOVERY_INTERVAL_MS);

  // Stagger Multiplier Tracker by 22s, running every 45s
  setTimeout(() => {
    checkAllMultipliers();
    setInterval(() => {
      checkAllMultipliers();
    }, MULTIPLIER_CHECK_INTERVAL_MS);
  }, 22 * 1000);

  console.log('⏱️ Schedulers started: BSC Golden Filter (45s) & Multiplier Tracker (45s, staggered)');
}

// ==========================================
// 8. Memory Cleanup (Every 10 Minutes)
// ==========================================
function startMemoryCleanup() {
  setInterval(() => {
    try {
      const now = Date.now();
      let clearedRejects = 0;

      for (const [tokenLower, rejectedAt] of rejectedTokensCache.entries()) {
        if (now - rejectedAt > REJECT_COOLDOWN_MS) {
          rejectedTokensCache.delete(tokenLower);
          clearedRejects++;
        }
      }

      const statusLabel = isSleeping
        ? `Sleeping (${getSleepRemainingMinutes()}m left)`
        : 'Scanning Active';

      console.log(
        `🧹 Memory cleanup [${statusLabel}]: Cleared ${clearedRejects} rejected cache | Multipliers: ${trackedTokens.size} | Alerts Sent: ${alertedTokens.size}`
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
        strategy: 'Golden Filter (14m-28m | >=250 buys | >$35K vol)',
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
    console.log('🚀 Starting BSC Golden Filter Alpha Bot (14-28m | >=250 buys | >$35K vol | 10m sleep)...');
    startMemoryCleanup();
    startSchedulers();
  } catch (err) {
    console.error('❌ Startup error:', err.message);
  }
}

startBot();
