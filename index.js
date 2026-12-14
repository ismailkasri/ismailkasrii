const { ethers } = require('ethers');
const axios = require('axios');
const http = require('http');

// ==========================================
// 1. Configuration & Constants
// ==========================================
const TELEGRAM_BOT_TOKEN = process.env.TELEGRAM_BOT_TOKEN;
const TELEGRAM_CHAT_ID = process.env.TELEGRAM_CHAT_ID;
const BSC_WSS_URL = process.env.BSC_WSS_URL;

if (!TELEGRAM_BOT_TOKEN || !TELEGRAM_CHAT_ID || !BSC_WSS_URL) {
  console.error('❌ Error: Missing required environment variables: TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID, BSC_WSS_URL');
  process.exit(1);
}

const PORT = process.env.PORT || 10000;

// BSC Core Contract Addresses
const WBNB_ADDRESS = '0xbb4cdb9cbd36b01bd1cbaebf2de08d9173bc095c';
const FOUR_MEME_MANAGER = '0x5c952063c7fc8610ffdb798152d69f0b9550762b';
const PANCAKE_V2_FACTORY = '0xca143ce32fe78f1f7019d7d551a6402fc5350c73';
const PANCAKE_V3_FACTORY = '0x0bfbcf9fa4f9c56b0f40a671ad40e0805a091865';
const DEAD_ADDRESS = '0x000000000000000000000000000000000000dead';
const ZERO_ADDRESS = '0x0000000000000000000000000000000000000000';

// Event Interfaces & Topics
const FOUR_MEME_IFACE = new ethers.Interface([
  'event TokenCreate(address creator, address token, uint256 requestId, string name, string symbol, uint256 totalSupply, uint256 launchTime, uint256 launchFee)',
  'event TokenPurchase(address token, address account, uint256 price, uint256 amount, uint256 cost, uint256 fee, uint256 offers, uint256 funds)',
  'event TokenSale(address token, address account, uint256 price, uint256 amount, uint256 cost, uint256 fee, uint256 offers, uint256 funds)',
  'event LiquidityAdded(address base, uint256 offers, address quote, uint256 funds)',
]);

const PANCAKE_FACTORY_IFACE = new ethers.Interface([
  'event PairCreated(address indexed token0, address indexed token1, address pair, uint256 allPairsLength)',
  'event PoolCreated(address indexed token0, address indexed token1, uint24 indexed fee, int24 tickSpacing, address pool)',
]);

const PANCAKE_SWAP_IFACE = new ethers.Interface([
  'event Swap(address indexed sender, uint256 amount0In, uint256 amount1In, uint256 amount0Out, uint256 amount1Out, address indexed to)',
  'event Swap(address indexed sender, address indexed recipient, int256 amount0, int256 amount1, uint160 sqrtPriceX96, uint128 liquidity, int24 tick, uint128 protocolFeesToken0, uint128 protocolFeesToken1)',
]);

const TOKEN_CREATE_TOPIC = ethers.id('TokenCreate(address,address,uint256,string,string,uint256,uint256,uint256)');
const TOKEN_PURCHASE_TOPIC = ethers.id('TokenPurchase(address,address,uint256,uint256,uint256,uint256,uint256,uint256)');
const LIQUIDITY_ADDED_TOPIC = ethers.id('LiquidityAdded(address,uint256,address,uint256)');

const PAIR_CREATED_TOPIC = ethers.id('PairCreated(address,address,address,uint256)');
const POOL_CREATED_TOPIC = ethers.id('PoolCreated(address,address,uint24,int24,address)');

const PANCAKE_V2_SWAP_TOPIC = '0xd78ad95fa46c994b6551d0da85fc275fe613ce37657fb8d5e3d130840159d822';
const PANCAKE_V3_SWAP_TOPIC = '0x19b47279256b2a23a1665c810c8d55a1758940ee09377d4f8d26497a3577dc83';

// Static Log Filters
const FOUR_MEME_FILTER = {
  address: FOUR_MEME_MANAGER,
  topics: [[TOKEN_CREATE_TOPIC, TOKEN_PURCHASE_TOPIC, LIQUIDITY_ADDED_TOPIC]],
};

const PANCAKE_FACTORY_FILTER = {
  address: [PANCAKE_V2_FACTORY, PANCAKE_V3_FACTORY],
  topics: [[PAIR_CREATED_TOPIC, POOL_CREATED_TOPIC]],
};

// External Free APIs
const GOPLUS_BSC_URL = 'https://api.gopluslabs.io/api/v1/token_security/56';
const DEXSCREENER_TOKENS_URL = 'https://api.dexscreener.com/latest/dex/tokens';

// Top 1 of 5 Fast Batch & Safety Thresholds
const MOMENTUM_WINDOW_MS = 3 * 60 * 1000;          // 3-minute sliding window
const PREFILTER_MIN_BUY_TXS = 5;                   // >= 5 buys in 3m
const MIN_UNIQUE_BUYERS = 5;                       // >= 5 unique buyer wallets
const MAX_TAX_PERCENT = 5;                         // Buy/Sell tax <= 5% (when available)
const MAX_TOP10_PERCENT = 25;                      // Top 10 holders <= 25% (when available)
const MAX_TOKEN_AGE_MINUTES = 45;                  // Max token age to evaluate

// Batch & Sleep Timers
const MAX_BATCH_CHECKS = 5;                        // Inspect max 5 candidates per batch
const BATCH_MAX_DURATION_MS = 3 * 60 * 1000;       // Max 3 minutes per batch cycle
const HARD_PAUSE_DURATION_MS = 5 * 60 * 1000;      // 5 minutes hard sleep after winning alert
const BATCH_REST_DURATION_MS = 60 * 1000;          // 1 minute rest if 0 of 5 qualify

// Multiplier Tracker Settings (Free DexScreener API)
const MULTIPLIER_LEVELS = [1.5, 2, 3, 5, 8, 10, 15, 20, 50];
const MULTIPLIER_CHECK_INTERVAL_MS = 30 * 1000;    // Every 30 seconds
const MULTIPLIER_TRACK_DURATION_MS = 3 * 60 * 60 * 1000; // 3 hours
const DEXSCREENER_BATCH_SIZE = 30;

// Memory & Reconnect Settings
const RECONNECT_DELAY_MS = 5000;                   // Auto-reconnect every 5s
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000;
const POOL_PRUNE_INTERVAL_MS = 2 * 60 * 1000;
const MAX_TOKEN_RETENTION_MS = 60 * 60 * 1000;
const MAX_POOL_SUBSCRIPTIONS = 50;

// In-Memory State
const tokens = new Map();                 // tokenLower -> tokenState
const poolToToken = new Map();            // poolLower -> { tokenAddress, version, wbnbIsToken0 }
const poolSubscriptions = new Map();      // poolLower -> { filter, listener }
const alertedTokens = new Set();          // tokenLower
const trackedTokens = new Map();          // tokenLower -> { messageId, symbol, initialMC, initialPriceUsd, totalSupply, alertTime, lastMultiplier }

const batchCheckedTokens = new Set();     // tokenLower (max 5)
const batchQualifiedCandidates = [];      // Qualified candidates competing for Top 1 BNB volume

let batchStartedAt = 0;
let batchTimeoutTimer = null;
let batchDeadlineReached = false;
let isFinalizingBatch = false;

let isSleeping = false;
let sleepUntil = 0;
let sleepReason = 'none';                 // 'alert_pause_5m' | 'batch_rest_1m' | 'none'
let sleepTimer = null;

let isInspectingToken = false;
let isCheckingMultipliers = false;

// Ethers WebSocket Provider State
let provider = null;
let providerGeneration = 0;
let coreListenersAttached = false;
let reconnectTimer = null;
let pingInterval = null;

// BNB Price Cache
let cachedBnbPrice = { price: 0, updatedAt: 0 };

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

function getBatchRemainingMinutes() {
  if (isSleeping || batchStartedAt <= 0) return 0;
  const remaining = BATCH_MAX_DURATION_MS - (Date.now() - batchStartedAt);
  return Math.max(0, Number((remaining / 60000).toFixed(1)));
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

function toChecksumSafe(address) {
  try {
    return ethers.getAddress(address);
  } catch (_) {
    return address;
  }
}

// ==========================================
// 3. Free DexScreener API (Market Data & BNB Price)
// ==========================================
async function fetchDexScreenerTokenData(addresses) {
  const bestPairMap = new Map();
  try {
    if (!Array.isArray(addresses) || addresses.length === 0) return bestPairMap;

    const normalized = [...new Set(addresses.map((a) => String(a).toLowerCase()))];

    for (let i = 0; i < normalized.length; i += DEXSCREENER_BATCH_SIZE) {
      const chunk = normalized.slice(i, i + DEXSCREENER_BATCH_SIZE);
      try {
        const res = await axios.get(`${DEXSCREENER_TOKENS_URL}/${chunk.join(',')}`, {
          headers: { Accept: 'application/json' },
          timeout: 8000,
        });

        const pairs = res?.data?.pairs;
        if (!Array.isArray(pairs)) continue;

        for (const pair of pairs) {
          if (String(pair?.chainId || '').toLowerCase() !== 'bsc') continue;
          const baseAddr = String(pair?.baseToken?.address || '').toLowerCase();
          if (!baseAddr || !chunk.includes(baseAddr)) continue;

          const liqUsd = Number(pair?.liquidity?.usd) || 0;
          const existing = bestPairMap.get(baseAddr);

          if (!existing || liqUsd > existing.liquidityUsd) {
            bestPairMap.set(baseAddr, {
              priceUsd: Number(pair.priceUsd) || 0,
              marketCapUsd: Number(pair.marketCap) || Number(pair.fdv) || 0,
              liquidityUsd: liqUsd,
              name: pair?.baseToken?.name || null,
              symbol: pair?.baseToken?.symbol || null,
            });
          }
        }
      } catch (err) {
        console.error('⚠️ DexScreener batch fetch failed:', err.message);
      }
    }
  } catch (err) {
    console.error('⚠️ Error in fetchDexScreenerTokenData:', err.message);
  }
  return bestPairMap;
}

async function getBnbPriceUsd() {
  try {
    const now = Date.now();
    if (cachedBnbPrice.price > 0 && now - cachedBnbPrice.updatedAt < 60 * 1000) {
      return cachedBnbPrice.price;
    }

    // 1. Try DexScreener WBNB
    const dexMap = await fetchDexScreenerTokenData([WBNB_ADDRESS]);
    const wbnbData = dexMap.get(WBNB_ADDRESS);
    if (wbnbData?.priceUsd > 0) {
      cachedBnbPrice = { price: wbnbData.priceUsd, updatedAt: now };
      return wbnbData.priceUsd;
    }

    // 2. Fallback: Binance public ticker
    try {
      const resBinance = await axios.get('https://api.binance.com/api/v3/ticker/price?symbol=BNBUSDT', {
        timeout: 5000,
      });
      const p = Number(resBinance?.data?.price);
      if (p > 0) {
        cachedBnbPrice = { price: p, updatedAt: now };
        return p;
      }
    } catch (_) {}

    // 3. Fallback: CoinGecko
    try {
      const resCg = await axios.get(
        'https://api.coingecko.com/api/v3/simple/price?ids=binancecoin&vs_currencies=usd',
        { timeout: 5000 }
      );
      const p = Number(resCg?.data?.binancecoin?.usd);
      if (p > 0) {
        cachedBnbPrice = { price: p, updatedAt: now };
        return p;
      }
    } catch (_) {}

    return cachedBnbPrice.price || 0;
  } catch (err) {
    console.error('⚠️ Unexpected error in getBnbPriceUsd:', err.message);
    return cachedBnbPrice.price || 0;
  }
}

// ==========================================
// 4. GoPlus Security API (BSC Chain 56)
// ==========================================
async function analyzeTokenWithGoPlus(token) {
  try {
    const addrLower = token.address.toLowerCase();
    const res = await axios.get(GOPLUS_BSC_URL, {
      params: { contract_addresses: addrLower },
      timeout: 8000,
    });

    const sec = res?.data?.code === 1 ? res?.data?.result?.[addrLower] : null;

    // Allow brand-new unindexed tokens (is_honeypot is undefined)
    if (!sec) {
      return {
        passed: true,
        honeypotStatus: 'Pending ⏳ (Too New)',
        buyTaxPercent: null,
        sellTaxPercent: null,
        top10Percent: null,
      };
    }

    if ((!token.name || token.name === 'Unknown Token') && sec.token_name) {
      token.name = sec.token_name;
    }
    if ((!token.symbol || token.symbol === 'UNKNOWN') && sec.token_symbol) {
      token.symbol = sec.token_symbol;
    }
    if (Number(sec.total_supply) > 0) {
      token.totalSupply = Number(sec.total_supply);
    }

    // 1. Reject ONLY if confirmed honeypot === "1"
    if (sec.is_honeypot === '1') {
      return { passed: false, reason: 'Confirmed honeypot (is_honeypot=1)' };
    }

    const honeypotStatus =
      sec.is_honeypot === '0' ? 'Safe ✅ (Not Honeypot)' : 'Pending ⏳ (Too New)';

    // 2. Apply tax limit (<= 5%) ONLY when available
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

    // 3. Apply Top 10 Holders limit (<= 25%) ONLY when available
    let top10Percent = null;

    if (Array.isArray(sec.holders) && sec.holders.length > 0) {
      const excludedAddresses = new Set([
        FOUR_MEME_MANAGER,
        ZERO_ADDRESS,
        DEAD_ADDRESS,
      ]);
      if (token.poolAddress) {
        excludedAddresses.add(token.poolAddress.toLowerCase());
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

      top10Percent = nonLpHolders.reduce((sum, p) => sum + p, 0);
      if (top10Percent > MAX_TOP10_PERCENT) {
        return {
          passed: false,
          reason: `Top 10 holders too concentrated (${top10Percent.toFixed(2)}% > ${MAX_TOP10_PERCENT}%)`,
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
// 5. Chainstack Subscriptions, Batch Cycle & Sleep Control
// ==========================================
function attachCoreListeners() {
  try {
    if (!provider || coreListenersAttached || isSleeping) return;
    provider.on(FOUR_MEME_FILTER, handleFourMemeLog);
    provider.on(PANCAKE_FACTORY_FILTER, handlePancakeFactoryLog);
    coreListenersAttached = true;
  } catch (err) {
    console.error('⚠️ Error attaching core BSC listeners:', err.message);
  }
}

function detachCoreListeners() {
  try {
    if (!provider || !coreListenersAttached) return;
    provider.off(FOUR_MEME_FILTER, handleFourMemeLog);
    provider.off(PANCAKE_FACTORY_FILTER, handlePancakeFactoryLog);
    coreListenersAttached = false;
  } catch (err) {
    console.error('⚠️ Error detaching core BSC listeners:', err.message);
  }
}

function subscribePoolSwaps(poolAddress) {
  try {
    if (isSleeping || batchDeadlineReached || isFinalizingBatch || !provider) return;
    const poolLower = poolAddress.toLowerCase();
    if (poolSubscriptions.has(poolLower)) return;

    if (poolSubscriptions.size >= MAX_POOL_SUBSCRIPTIONS) {
      const oldestPool = poolSubscriptions.keys().next().value;
      unsubscribePoolSwaps(oldestPool);
    }

    const filter = {
      address: poolLower,
      topics: [[PANCAKE_V2_SWAP_TOPIC, PANCAKE_V3_SWAP_TOPIC]],
    };

    const listener = (log) => {
      handlePancakeSwapLog(log);
    };

    poolSubscriptions.set(poolLower, { filter, listener });
    provider.on(filter, listener);
  } catch (err) {
    console.error(`⚠️ Error subscribing pool ${poolAddress}:`, err.message);
  }
}

function unsubscribePoolSwaps(poolAddress) {
  try {
    if (!poolAddress) return;
    const poolLower = String(poolAddress).toLowerCase();
    const sub = poolSubscriptions.get(poolLower);
    if (!sub) return;

    poolSubscriptions.delete(poolLower);
    if (provider) {
      provider.off(sub.filter, sub.listener);
    }
  } catch (err) {
    console.error(`⚠️ Error unsubscribing pool ${poolAddress}:`, err.message);
  }
}

function unsubscribeAllPools() {
  try {
    for (const poolLower of [...poolSubscriptions.keys()]) {
      unsubscribePoolSwaps(poolLower);
    }
  } catch (err) {
    console.error('⚠️ Error in unsubscribeAllPools:', err.message);
  }
}

function startNewSearchCycle() {
  try {
    if (batchTimeoutTimer) {
      clearTimeout(batchTimeoutTimer);
      batchTimeoutTimer = null;
    }
    if (sleepTimer) {
      clearTimeout(sleepTimer);
      sleepTimer = null;
    }

    isSleeping = false;
    sleepUntil = 0;
    sleepReason = 'none';
    batchDeadlineReached = false;
    isFinalizingBatch = false;
    batchCheckedTokens.clear();
    batchQualifiedCandidates.length = 0;
    batchStartedAt = Date.now();

    attachCoreListeners();

    batchTimeoutTimer = setTimeout(() => {
      onBatchTimeout();
    }, BATCH_MAX_DURATION_MS);

    console.log(
      `🔥 Started new BSC Top-1-of-${MAX_BATCH_CHECKS} fast batch cycle (max ${BATCH_MAX_DURATION_MS / 60000}m duration).`
    );
  } catch (err) {
    console.error('⚠️ Error in startNewSearchCycle:', err.message);
  }
}

function onBatchTimeout() {
  try {
    batchTimeoutTimer = null;
    if (isSleeping || isFinalizingBatch) return;

    batchDeadlineReached = true;
    console.log(
      `⏰ 3-minute batch deadline reached (${batchCheckedTokens.size}/${MAX_BATCH_CHECKS} checked, ${batchQualifiedCandidates.length} qualified).`
    );

    if (!isInspectingToken) {
      finalizeBatch();
    }
  } catch (err) {
    console.error('⚠️ Error in onBatchTimeout:', err.message);
  }
}

function enterSleepMode(durationMs, reason) {
  try {
    if (batchTimeoutTimer) {
      clearTimeout(batchTimeoutTimer);
      batchTimeoutTimer = null;
    }

    isSleeping = true;
    sleepUntil = Date.now() + durationMs;
    sleepReason = reason;
    batchDeadlineReached = false;
    isFinalizingBatch = false;

    detachCoreListeners();
    unsubscribeAllPools();
    tokens.clear();
    poolToToken.clear();
    batchCheckedTokens.clear();
    batchQualifiedCandidates.length = 0;

    if (sleepTimer) {
      clearTimeout(sleepTimer);
    }

    const minutes = Math.round(durationMs / 60000);
    console.log(
      `😴 Sleep mode activated (${reason}) for ${minutes}m. Chainstack subscriptions paused; DexScreener multiplier tracker remains active.`
    );

    sleepTimer = setTimeout(() => {
      sleepTimer = null;
      startNewSearchCycle();
    }, durationMs);
  } catch (err) {
    console.error('⚠️ Error in enterSleepMode:', err.message);
  }
}

// ==========================================
// 6. Telegram Alerts & DexScreener 30s Multiplier Tracker
// ==========================================
async function sendTelegramAlert(data) {
  try {
    const {
      token,
      buyVolumeBnb,
      buyCount,
      uniqueBuyersCount,
      marketCapUsd,
      ageMinutes,
      security,
      batchCheckedCount,
      batchQualifiedCount,
    } = data;

    const checksumCA = toChecksumSafe(token.address);
    const safeName = escapeHtml(token.name || 'Unknown Token');
    const safeSymbol = escapeHtml(token.symbol || 'UNKNOWN');
    const stageBadge = escapeHtml(token.source || 'BSC Launch');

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
      `🏆 <b>${safeName} ($${safeSymbol})</b> — <i>Top 1 of ${batchCheckedCount} (${batchQualifiedCount} qualified)</i>`,
      `📌 <i>${stageBadge}</i>`,
      ``,
      `💰 <b>Buy Volume (Last 3m):</b> <code>${buyVolumeBnb.toFixed(3)} BNB</code>`,
      `📊 <b>Buy Txs:</b> <code>${buyCount}</code> | 👛 <b>Unique Buyers:</b> <code>${uniqueBuyersCount}</code>`,
      `💎 <b>Market Cap (MC):</b> <code>${formatUsd(marketCapUsd)}</code>`,
      `⏱ <b>Token Age:</b> <code>${ageMinutes.toFixed(1)} min</code>`,
      ``,
      `🛡 <b>GoPlus Security:</b> <code>${securityDisplay}</code>`,
      `👥 <b>Top 10 Holders:</b> <code>${top10Display}</code>`,
      `⚖️ <b>Taxes:</b> <code>Buy: ${buyTaxDisplay} | Sell: ${sellTaxDisplay}</code>`,
      ``,
      `📋 <b>Contract Address (CA):</b>`,
      `<code>${checksumCA}</code>`,
      ``,
      `🔗 <b>Quick Links:</b>`,
      `<a href="https://four.meme/token/${checksumCA}">Four.meme</a> • ` +
        `<a href="https://dexscreener.com/bsc/${checksumCA}">DexScreener</a> • ` +
        `<a href="https://gmgn.ai/bsc/token/${checksumCA}">GMGN</a>`,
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
    console.log(`✅ BSC Winner alert sent: $${token.symbol} (${checksumCA}) [msg_id: ${messageId}]`);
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

    const dexDataMap = await fetchDexScreenerTokenData(activeAddresses);
    if (dexDataMap.size === 0) return;

    for (const addr of activeAddresses) {
      const tracker = trackedTokens.get(addr);
      if (!tracker || tracker.initialMC <= 0) continue;

      const pairInfo = dexDataMap.get(addr);
      if (!pairInfo) continue;

      let currentMC = pairInfo.marketCapUsd;
      if (currentMC <= 0 && pairInfo.priceUsd > 0) {
        if (tracker.initialPriceUsd > 0) {
          currentMC = tracker.initialMC * (pairInfo.priceUsd / tracker.initialPriceUsd);
        } else {
          currentMC = pairInfo.priceUsd * (tracker.totalSupply || 1_000_000_000);
        }
      }

      if (currentMC <= 0) continue;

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

function startMultiplierTracker() {
  setInterval(() => {
    checkAllMultipliers();
  }, MULTIPLIER_CHECK_INTERVAL_MS);
  console.log('📈 Free DexScreener multiplier tracker started (30s interval, always active)');
}

// ==========================================
// 7. Top 1 of 5 Evaluation & Batch Finalization
// ==========================================
async function resolveInitialMarketMetrics(token) {
  try {
    const supply = token.totalSupply > 0 ? token.totalSupply : 1_000_000_000;

    // 1. Try DexScreener first
    const dexMap = await fetchDexScreenerTokenData([token.address]);
    const dexInfo = dexMap.get(token.address.toLowerCase());
    if (dexInfo) {
      if ((!token.name || token.name === 'Unknown Token') && dexInfo.name) {
        token.name = dexInfo.name;
      }
      if ((!token.symbol || token.symbol === 'UNKNOWN') && dexInfo.symbol) {
        token.symbol = dexInfo.symbol;
      }
      if (dexInfo.marketCapUsd > 0) {
        return { marketCapUsd: dexInfo.marketCapUsd, priceUsd: dexInfo.priceUsd };
      }
      if (dexInfo.priceUsd > 0) {
        return { marketCapUsd: dexInfo.priceUsd * supply, priceUsd: dexInfo.priceUsd };
      }
    }

    // 2. Fallback to on-chain swap BNB price * BNB/USD
    const bnbUsd = await getBnbPriceUsd();
    if (bnbUsd > 0 && token.priceInBnb > 0) {
      const priceUsd = token.priceInBnb * bnbUsd;
      return { marketCapUsd: priceUsd * supply, priceUsd };
    }

    return { marketCapUsd: 0, priceUsd: 0 };
  } catch (err) {
    return { marketCapUsd: 0, priceUsd: 0 };
  }
}

async function finalizeBatch() {
  if (isSleeping || isFinalizingBatch) return;
  isFinalizingBatch = true;

  try {
    if (batchTimeoutTimer) {
      clearTimeout(batchTimeoutTimer);
      batchTimeoutTimer = null;
    }

    detachCoreListeners();
    unsubscribeAllPools();

    const checkedCount = batchCheckedTokens.size;
    const qualifiedCount = batchQualifiedCandidates.length;

    if (qualifiedCount === 0) {
      console.log(
        `📉 Batch complete (${checkedCount}/${MAX_BATCH_CHECKS} inspected): 0 tokens passed GoPlus filters. Resting for 1 minute...`
      );
      enterSleepMode(BATCH_REST_DURATION_MS, 'batch_rest_1m');
      return;
    }

    batchQualifiedCandidates.sort((a, b) => b.buyVolumeBnb - a.buyVolumeBnb);
    const winner = batchQualifiedCandidates[0];
    const winnerToken = winner.token;

    console.log(
      `🏆 BSC Batch Winner: $${winnerToken.symbol} (${winnerToken.address}) with ${winner.buyVolumeBnb.toFixed(3)} BNB out of ${qualifiedCount} qualified (${checkedCount} inspected).`
    );

    const { marketCapUsd, priceUsd } = await resolveInitialMarketMetrics(winnerToken);
    const ageMinutes = (Date.now() - winnerToken.createdAt) / (60 * 1000);

    const messageId = await sendTelegramAlert({
      token: winnerToken,
      buyVolumeBnb: winner.buyVolumeBnb,
      buyCount: winner.buyCount,
      uniqueBuyersCount: winner.uniqueBuyersCount,
      marketCapUsd,
      ageMinutes,
      security: winner.security,
      batchCheckedCount: checkedCount,
      batchQualifiedCount: qualifiedCount,
    });

    if (messageId) {
      alertedTokens.add(winnerToken.address.toLowerCase());

      if (marketCapUsd > 0) {
        trackedTokens.set(winnerToken.address.toLowerCase(), {
          messageId,
          symbol: winnerToken.symbol || 'UNKNOWN',
          initialMC: marketCapUsd,
          initialPriceUsd: priceUsd,
          totalSupply: winnerToken.totalSupply || 1_000_000_000,
          alertTime: Date.now(),
          lastMultiplier: 1,
        });
      }

      // Hard Sleep for 5 minutes after sending winning alert
      enterSleepMode(HARD_PAUSE_DURATION_MS, 'alert_pause_5m');
    } else {
      enterSleepMode(BATCH_REST_DURATION_MS, 'telegram_error_rest_1m');
    }
  } catch (err) {
    console.error('⚠️ Error in finalizeBatch:', err.message);
    enterSleepMode(BATCH_REST_DURATION_MS, 'batch_error_rest_1m');
  } finally {
    isFinalizingBatch = false;
  }
}

function triggerNextWaitingCandidate() {
  try {
    if (isSleeping || batchDeadlineReached || isFinalizingBatch || isInspectingToken) return;
    if (batchCheckedTokens.size >= MAX_BATCH_CHECKS) return;

    const now = Date.now();
    for (const [addrLower, token] of tokens.entries()) {
      if (alertedTokens.has(addrLower) || batchCheckedTokens.has(addrLower)) continue;
      if ((now - token.createdAt) / 60000 >= MAX_TOKEN_AGE_MINUTES) continue;

      token.recentBuys = token.recentBuys.filter((b) => now - b.timestamp <= MOMENTUM_WINDOW_MS);
      const uniqueBuyers = new Set(token.recentBuys.map((b) => b.buyer).filter(Boolean));
      if (token.recentBuys.length >= PREFILTER_MIN_BUY_TXS && uniqueBuyers.size >= MIN_UNIQUE_BUYERS) {
        evaluateTokenCandidate(token);
        break;
      }
    }
  } catch (err) {
    console.error('⚠️ Error in triggerNextWaitingCandidate:', err.message);
  }
}

async function evaluateTokenCandidate(token) {
  const addrLower = token?.address?.toLowerCase();
  if (!addrLower) return;

  if (
    isSleeping ||
    batchDeadlineReached ||
    isFinalizingBatch ||
    isInspectingToken ||
    alertedTokens.has(addrLower) ||
    batchCheckedTokens.has(addrLower) ||
    batchCheckedTokens.size >= MAX_BATCH_CHECKS
  ) {
    return;
  }

  const now = Date.now();
  if ((now - token.createdAt) / 60000 >= MAX_TOKEN_AGE_MINUTES) {
    if (token.poolAddress) unsubscribePoolSwaps(token.poolAddress);
    return;
  }

  // Zero-RPC pre-filter: >= 5 buys from >= 5 unique wallets in last 3 minutes
  token.recentBuys = token.recentBuys.filter((b) => now - b.timestamp <= MOMENTUM_WINDOW_MS);
  if (token.recentBuys.length < PREFILTER_MIN_BUY_TXS) return;

  const uniqueBuyers = new Set(token.recentBuys.map((b) => b.buyer).filter(Boolean));
  if (uniqueBuyers.size < MIN_UNIQUE_BUYERS) return;

  isInspectingToken = true;
  batchCheckedTokens.add(addrLower);
  if (token.poolAddress) unsubscribePoolSwaps(token.poolAddress);

  const checkNumber = batchCheckedTokens.size;
  const buyVolumeBnb = token.recentBuys.reduce((sum, b) => sum + (b.bnbAmount || 0), 0);
  const buyCount = token.recentBuys.length;
  const uniqueBuyersCount = uniqueBuyers.size;

  try {
    console.log(
      `🔍 [Batch ${checkNumber}/${MAX_BATCH_CHECKS}] Checking ${token.symbol} (${addrLower}): ${buyCount} buys, ${uniqueBuyersCount} buyers, ${buyVolumeBnb.toFixed(3)} BNB...`
    );

    const security = await analyzeTokenWithGoPlus(token);
    if (!security.passed) {
      console.log(
        `🚫 [Batch ${checkNumber}/${MAX_BATCH_CHECKS}] GoPlus rejected ${token.symbol} (${addrLower}): ${security.reason}`
      );
      return;
    }

    batchQualifiedCandidates.push({
      token,
      buyVolumeBnb,
      buyCount,
      uniqueBuyersCount,
      security,
    });

    console.log(
      `✅ [Batch ${checkNumber}/${MAX_BATCH_CHECKS}] Qualified ${token.symbol} (${addrLower}): ${buyVolumeBnb.toFixed(3)} BNB | ${uniqueBuyersCount} buyers | ${security.honeypotStatus}`
    );
  } catch (err) {
    console.error(`⚠️ Error in evaluateTokenCandidate (${addrLower}):`, err.message);
  } finally {
    isInspectingToken = false;

    if (!isSleeping && !isFinalizingBatch) {
      if (batchDeadlineReached || batchCheckedTokens.size >= MAX_BATCH_CHECKS) {
        finalizeBatch();
      } else {
        setImmediate(() => triggerNextWaitingCandidate());
      }
    }
  }
}

// ==========================================
// 8. Real-Time Event Log Decoders (Zero getTransaction)
// ==========================================
function getOrCreateToken(address, defaults = {}) {
  const addrLower = address.toLowerCase();
  if (!tokens.has(addrLower)) {
    tokens.set(addrLower, {
      address: addrLower,
      name: defaults.name || 'Unknown Token',
      symbol: defaults.symbol || 'UNKNOWN',
      totalSupply: defaults.totalSupply || 1_000_000_000,
      decimals: 18,
      source: defaults.source || 'BSC',
      poolAddress: defaults.poolAddress || null,
      createdAt: Date.now(),
      priceInBnb: 0,
      recentBuys: [],
      seenLogs: new Set(),
    });
  }
  return tokens.get(addrLower);
}

function handleFourMemeLog(log) {
  try {
    if (isSleeping || batchDeadlineReached || isFinalizingBatch) return;
    const topic0 = log.topics?.[0]?.toLowerCase();
    if (!topic0) return;

    const parsed = FOUR_MEME_IFACE.parseLog({ topics: log.topics, data: log.data });
    if (!parsed) return;

    const now = Date.now();

    if (parsed.name === 'TokenCreate') {
      if (batchCheckedTokens.size >= MAX_BATCH_CHECKS) return;
      const tokenAddr = String(parsed.args.token).toLowerCase();
      if (alertedTokens.has(tokenAddr) || batchCheckedTokens.has(tokenAddr)) return;

      const totalSupplyHuman = Number(ethers.formatUnits(parsed.args.totalSupply, 18)) || 1_000_000_000;
      const token = getOrCreateToken(tokenAddr, {
        name: parsed.args.name,
        symbol: parsed.args.symbol,
        totalSupply: totalSupplyHuman,
        source: 'Four.meme',
      });
      token.name = parsed.args.name || token.name;
      token.symbol = parsed.args.symbol || token.symbol;
      token.totalSupply = totalSupplyHuman;
      return;
    }

    if (parsed.name === 'TokenPurchase') {
      const tokenAddr = String(parsed.args.token).toLowerCase();
      if (alertedTokens.has(tokenAddr) || batchCheckedTokens.has(tokenAddr)) return;

      const logKey = `${log.transactionHash}:${log.index}`;
      const token = getOrCreateToken(tokenAddr, { source: 'Four.meme' });
      if (token.seenLogs.has(logKey)) return;
      token.seenLogs.add(logKey);

      const buyer = String(parsed.args.account).toLowerCase();
      const costBnb = Number(ethers.formatEther(parsed.args.cost));
      const priceInBnb = Number(ethers.formatEther(parsed.args.price));

      if (priceInBnb > 0) {
        token.priceInBnb = priceInBnb;
      }

      if (costBnb > 0 && buyer !== ZERO_ADDRESS && buyer !== DEAD_ADDRESS) {
        token.recentBuys.push({
          buyer,
          bnbAmount: costBnb,
          timestamp: now,
        });
        token.recentBuys = token.recentBuys.filter((b) => now - b.timestamp <= MOMENTUM_WINDOW_MS);

        if (token.recentBuys.length >= PREFILTER_MIN_BUY_TXS) {
          evaluateTokenCandidate(token);
        }
      }
      return;
    }

    if (parsed.name === 'LiquidityAdded') {
      const tokenAddr = String(parsed.args.base).toLowerCase();
      if (tokens.has(tokenAddr)) {
        const token = tokens.get(tokenAddr);
        token.source = 'Four.meme -> PancakeSwap';
      }
    }
  } catch (err) {
    console.error('⚠️ Error in handleFourMemeLog:', err.message);
  }
}

function handlePancakeFactoryLog(log) {
  try {
    if (isSleeping || batchDeadlineReached || isFinalizingBatch || batchCheckedTokens.size >= MAX_BATCH_CHECKS) {
      return;
    }

    const parsed = PANCAKE_FACTORY_IFACE.parseLog({ topics: log.topics, data: log.data });
    if (!parsed) return;

    const token0 = String(parsed.args.token0).toLowerCase();
    const token1 = String(parsed.args.token1).toLowerCase();

    if (token0 !== WBNB_ADDRESS && token1 !== WBNB_ADDRESS) return;

    const wbnbIsToken0 = token0 === WBNB_ADDRESS;
    const tokenAddr = wbnbIsToken0 ? token1 : token0;
    if (alertedTokens.has(tokenAddr) || batchCheckedTokens.has(tokenAddr)) return;

    const isV2 = parsed.name === 'PairCreated';
    const poolAddr = String(isV2 ? parsed.args.pair : parsed.args.pool).toLowerCase();
    const version = isV2 ? 'V2' : 'V3';

    const token = getOrCreateToken(tokenAddr, {
      source: isV2 ? 'PancakeSwap V2' : 'PancakeSwap V3',
      poolAddress: poolAddr,
    });
    token.poolAddress = poolAddr;
    if (token.source === 'Four.meme') {
      token.source = `Four.meme -> PancakeSwap ${version}`;
    } else if (token.source === 'BSC') {
      token.source = `PancakeSwap ${version}`;
    }

    poolToToken.set(poolAddr, {
      tokenAddress: tokenAddr,
      version,
      wbnbIsToken0,
    });

    subscribePoolSwaps(poolAddr);
  } catch (err) {
    console.error('⚠️ Error in handlePancakeFactoryLog:', err.message);
  }
}

function handlePancakeSwapLog(log) {
  try {
    if (isSleeping || batchDeadlineReached || isFinalizingBatch) return;

    const poolAddr = String(log.address).toLowerCase();
    const poolInfo = poolToToken.get(poolAddr);
    if (!poolInfo) return;

    const { tokenAddress, version, wbnbIsToken0 } = poolInfo;
    if (alertedTokens.has(tokenAddress) || batchCheckedTokens.has(tokenAddress)) {
      unsubscribePoolSwaps(poolAddr);
      return;
    }

    const token = tokens.get(tokenAddress);
    if (!token) return;

    const logKey = `${log.transactionHash}:${log.index}`;
    if (token.seenLogs.has(logKey)) return;
    token.seenLogs.add(logKey);

    let bnbIn = 0;
    let tokensOut = 0;
    let buyer = null;

    if (version === 'V2' && log.topics?.[0]?.toLowerCase() === PANCAKE_V2_SWAP_TOPIC) {
      const parsed = PANCAKE_SWAP_IFACE.parseLog({
        topics: log.topics,
        data: log.data,
      });
      if (!parsed) return;

      const amount0In = parsed.args.amount0In;
      const amount1In = parsed.args.amount1In;
      const amount0Out = parsed.args.amount0Out;
      const amount1Out = parsed.args.amount1Out;
      buyer = String(parsed.args.to).toLowerCase();

      if (wbnbIsToken0 && amount0In > 0n && amount1Out > 0n) {
        bnbIn = Number(ethers.formatEther(amount0In));
        tokensOut = Number(ethers.formatUnits(amount1Out, token.decimals || 18));
      } else if (!wbnbIsToken0 && amount1In > 0n && amount0Out > 0n) {
        bnbIn = Number(ethers.formatEther(amount1In));
        tokensOut = Number(ethers.formatUnits(amount0Out, token.decimals || 18));
      }
    } else if (version === 'V3' && log.topics?.[0]?.toLowerCase() === PANCAKE_V3_SWAP_TOPIC) {
      const parsed = PANCAKE_SWAP_IFACE.parseLog({
        topics: log.topics,
        data: log.data,
      });
      if (!parsed) return;

      const amount0 = parsed.args.amount0;
      const amount1 = parsed.args.amount1;
      buyer = String(parsed.args.recipient).toLowerCase();

      if (wbnbIsToken0 && amount0 > 0n && amount1 < 0n) {
        bnbIn = Number(ethers.formatEther(amount0));
        tokensOut = Number(ethers.formatUnits(-amount1, token.decimals || 18));
      } else if (!wbnbIsToken0 && amount1 > 0n && amount0 < 0n) {
        bnbIn = Number(ethers.formatEther(amount1));
        tokensOut = Number(ethers.formatUnits(-amount0, token.decimals || 18));
      }
    }

    if (bnbIn <= 0 || !buyer || buyer === ZERO_ADDRESS || buyer === DEAD_ADDRESS || buyer === poolAddr) {
      return;
    }

    if (tokensOut > 0) {
      token.priceInBnb = bnbIn / tokensOut;
    }

    const now = Date.now();
    token.recentBuys.push({
      buyer,
      bnbAmount: bnbIn,
      timestamp: now,
    });
    token.recentBuys = token.recentBuys.filter((b) => now - b.timestamp <= MOMENTUM_WINDOW_MS);

    if (token.recentBuys.length >= PREFILTER_MIN_BUY_TXS) {
      evaluateTokenCandidate(token);
    }
  } catch (err) {
    console.error('⚠️ Error in handlePancakeSwapLog:', err.message);
  }
}

// ==========================================
// 9. Chainstack WebSocket Provider & Auto-Reconnect
// ==========================================
function cleanupProvider() {
  try {
    if (pingInterval) {
      clearInterval(pingInterval);
      pingInterval = null;
    }
    coreListenersAttached = false;
    poolSubscriptions.clear();
    if (provider) {
      try {
        provider.removeAllListeners();
        provider.destroy();
      } catch (_) {}
      provider = null;
    }
  } catch (err) {
    console.error('⚠️ Error cleaning up BSC provider:', err.message);
  }
}

function scheduleReconnect(generation) {
  try {
    if (generation !== providerGeneration) return;
    if (reconnectTimer) return;

    cleanupProvider();
    console.log(`🔄 Reconnecting to BSC Chainstack WebSocket in ${RECONNECT_DELAY_MS / 1000}s...`);
    reconnectTimer = setTimeout(() => {
      reconnectTimer = null;
      connectBscWebSocket();
    }, RECONNECT_DELAY_MS);
  } catch (err) {
    console.error('⚠️ Error in scheduleReconnect:', err.message);
  }
}

async function connectBscWebSocket() {
  const currentGen = ++providerGeneration;

  try {
    cleanupProvider();
    console.log('🔌 Connecting to BSC via Chainstack WebSocket...');

    provider = new ethers.WebSocketProvider(BSC_WSS_URL, 56, { staticNetwork: true });

    const rawWs = provider.websocket;
    if (rawWs && typeof rawWs.on === 'function') {
      rawWs.on('error', (err) => {
        console.error('❌ BSC WebSocket error:', err.message);
        scheduleReconnect(currentGen);
      });
      rawWs.on('close', (code) => {
        console.warn(`🔴 BSC WebSocket closed (Code: ${code})`);
        scheduleReconnect(currentGen);
      });
    }

    provider.on('error', (err) => {
      console.error('❌ Ethers WebSocketProvider error:', err.message);
      scheduleReconnect(currentGen);
    });

    await provider.ready;
    if (currentGen !== providerGeneration) return;

    console.log('🟢 Connected successfully to BSC Chainstack WebSocket');

    if (!isSleeping && !batchDeadlineReached && !isFinalizingBatch) {
      attachCoreListeners();

      if (batchCheckedTokens.size < MAX_BATCH_CHECKS) {
        const now = Date.now();
        for (const [poolAddr, info] of poolToToken.entries()) {
          const token = tokens.get(info.tokenAddress);
          if (
            token &&
            !alertedTokens.has(info.tokenAddress) &&
            !batchCheckedTokens.has(info.tokenAddress) &&
            (now - token.createdAt) / 60000 < MAX_TOKEN_AGE_MINUTES
          ) {
            subscribePoolSwaps(poolAddr);
          }
        }
      }
    }

    pingInterval = setInterval(() => {
      try {
        if (provider?.websocket && provider.websocket.readyState === 1) {
          if (typeof provider.websocket.ping === 'function') {
            provider.websocket.ping();
          }
        }
      } catch (_) {}
    }, 30000);
  } catch (err) {
    console.error('❌ Failed to connect to BSC Chainstack WebSocket:', err.message);
    scheduleReconnect(currentGen);
  }
}

// ==========================================
// 10. Memory Cleanup & Pool Pruning
// ==========================================
function startMemoryCleanup() {
  setInterval(() => {
    try {
      if (isSleeping) {
        if (poolSubscriptions.size > 0) unsubscribeAllPools();
        return;
      }

      const now = Date.now();
      for (const [poolAddr, info] of poolToToken.entries()) {
        const token = tokens.get(info.tokenAddress);
        if (
          !token ||
          alertedTokens.has(info.tokenAddress) ||
          batchCheckedTokens.has(info.tokenAddress) ||
          (now - token.createdAt) / 60000 >= MAX_TOKEN_AGE_MINUTES
        ) {
          unsubscribePoolSwaps(poolAddr);
          poolToToken.delete(poolAddr);
        }
      }
    } catch (err) {
      console.error('⚠️ Error pruning expired pools:', err.message);
    }
  }, POOL_PRUNE_INTERVAL_MS);

  setInterval(() => {
    try {
      const now = Date.now();
      let deletedCount = 0;

      for (const [addrLower, token] of tokens.entries()) {
        if (now - token.createdAt > MAX_TOKEN_RETENTION_MS) {
          if (token.poolAddress) {
            unsubscribePoolSwaps(token.poolAddress);
            poolToToken.delete(token.poolAddress);
          }
          tokens.delete(addrLower);
          deletedCount++;
        }
      }

      const statusLabel = isSleeping
        ? `Sleeping (${sleepReason}, ${getSleepRemainingMinutes()}m left)`
        : `Batch Hunting (Checked: ${batchCheckedTokens.size}/${MAX_BATCH_CHECKS}, Qualified: ${batchQualifiedCandidates.length}, ${getBatchRemainingMinutes()}m left)`;

      console.log(
        `🧹 Memory cleanup [${statusLabel}]: Removed ${deletedCount} expired | Discovered: ${tokens.size} | Pool Subs: ${poolSubscriptions.size} | Multiplier Tracked: ${trackedTokens.size} | Alerts Sent: ${alertedTokens.size}`
      );
    } catch (err) {
      console.error('⚠️ Error in memory cleanup:', err.message);
    }
  }, CLEANUP_INTERVAL_MS);
}

// ==========================================
// 11. Process Protection & Keep-Alive HTTP Server (Render)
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
        rpcMode: 'Chainstack WebSocket (Zero getTransaction)',
        isSleeping,
        sleepReason,
        sleepRemainingMinutes: getSleepRemainingMinutes(),
        batchChecksUsed: batchCheckedTokens.size,
        maxBatchChecks: MAX_BATCH_CHECKS,
        batchQualifiedCount: batchQualifiedCandidates.length,
        batchRemainingMinutes: getBatchRemainingMinutes(),
        discoveredTokens: tokens.size,
        activePoolSubscriptions: poolSubscriptions.size,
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
// 12. Start Bot
// ==========================================
async function startBot() {
  try {
    console.log('🚀 Starting BSC Chainstack WebSocket Sniper Bot (Top 1 of 5 | 5m sleep | DexScreener 30s)...');
    await getBnbPriceUsd();
    startMemoryCleanup();
    startMultiplierTracker();
    startNewSearchCycle();
    await connectBscWebSocket();
  } catch (err) {
    console.error('❌ Startup error:', err.message);
  }
}

startBot();
