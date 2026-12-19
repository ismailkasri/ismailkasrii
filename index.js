try {
  require('dotenv').config();
} catch (_) {}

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
  console.error(
    '❌ Error: Missing required environment variables: TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID, BSC_WSS_URL'
  );
  process.exit(1);
}

const PORT = process.env.PORT || 10000;
const DEXSCREENER_USER_AGENT = 'Mozilla/5.0 (BSC-Scanner-Bot)';

// Free APIs (BSC Network)
const DEXSCREENER_BOOSTS_URL = 'https://api.dexscreener.com/token-boosts/latest/v1';
const DEXSCREENER_PROFILES_URL = 'https://api.dexscreener.com/token-profiles/latest/v1';
const DEXSCREENER_SEARCH_WBNB_URL = 'https://api.dexscreener.com/latest/dex/search?q=WBNB';
const DEXSCREENER_TOKENS_URL = 'https://api.dexscreener.com/latest/dex/tokens';
const GOPLUS_BSC_URL = 'https://api.gopluslabs.io/api/v1/token_security/56';

// Minimal ERC20 ABI for Chainstack On-Chain Dev Balance Check
const ERC20_ABI = [
  'function balanceOf(address owner) view returns (uint256)',
  'function totalSupply() view returns (uint256)',
  'function decimals() view returns (uint8)',
];

// Special Addresses to Exclude
const WBNB_ADDRESS = '0xbb4cdb9cbd36b01bd1cbaebf2de08d9173bc095c';
const FOUR_MEME_MANAGER = '0x5c952063c7fc8610ffdb798152d69f0b9550762b';
const DEAD_ADDRESS = '0x000000000000000000000000000000000000dead';
const ZERO_ADDRESS = '0x0000000000000000000000000000000000000000';

// Golden Filter Thresholds (BSC 14m - 28m)
const DISCOVERY_INTERVAL_MS = 70 * 1000;          // 70s interval to prevent DexScreener 429
const GOLDEN_MIN_AGE_MINUTES = 14;                // Min age: 14 minutes
const GOLDEN_MAX_AGE_MINUTES = 28;                // Max age: 28 minutes
const GOLDEN_MIN_H1_BUYS = 150;                   // >= 150 buys in 1h
const GOLDEN_MIN_H1_VOLUME_USD = 35000;           // > $35,000 volume in 1h
const GOLDEN_MIN_LIQUIDITY_USD = 7000;            // >= $7,000 liquidity (PancakeSwap/DEX)
const GOLDEN_MIN_FOURMEME_LIQ_USD = 4000;         // >= $4,000 liquidity (Four.meme)

// GoPlus & Dev Security Thresholds
const MAX_TAX_PERCENT = 5;                        // Buy & Sell tax <= 5%
const MAX_TOP10_PERCENT = 27;                     // Top 10 holders <= 27%
const MAX_TOP1_PERCENT = 5;                       // Top 1 single holder <= 5%
const MAX_DEV_HOLDING_PERCENT = 5;                // Dev holding <= 5%

// DexScreener Anti-429 Guard
const DEX_MIN_CALL_SPACING_MS = 2000;
const DEX_429_COOLDOWN_MS = 90 * 1000;
const DEXSCREENER_MAX_BATCH = 30;                 // Max 30 addresses in 1 single HTTP request

// Sleep, Reconnect & Cache Settings
const HARD_PAUSE_DURATION_MS = 10 * 60 * 1000;    // 10-minute sleep after alert
const REJECT_COOLDOWN_MS = 15 * 60 * 1000;        // Avoid re-checking failed coins for 15m
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000;
const RECONNECT_DELAY_MS = 5000;
const LIVE_ACTIVITY_LOOKBACK_BLOCKS = 20;         // ~60s lookback on BSC (3s/block)

// Multiplier Tracker Settings (70s via DexScreener)
const MULTIPLIER_LEVELS = [1.5, 2, 3, 5, 8, 10, 15, 20, 50];
const MULTIPLIER_CHECK_INTERVAL_MS = 70 * 1000;
const MULTIPLIER_TRACK_DURATION_MS = 3 * 60 * 60 * 1000; // 3 hours

// In-Memory State
const alertedTokens = new Set();                  // tokenLower
const rejectedTokensCache = new Map();            // tokenLower -> rejectedAt
const trackedTokens = new Map();                  // tokenLower -> { displayAddress, messageId, symbol, initialMC, initialPriceUsd, alertTime, lastMultiplier }

let isSleeping = false;
let sleepUntil = 0;
let sleepTimer = null;

let isScanningDexScreener = false;
let isCheckingMultipliers = false;

// DexScreener Serialized Pacing & 429 Guard
let lastDexCallAt = 0;
let dexRateLimitUntil = 0;
let dexRequestLock = Promise.resolve();

// Chainstack WebSocket Provider State
let provider = null;
let isProviderReady = false;
let providerGeneration = 0;
let reconnectTimer = null;
let pingInterval = null;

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
// 3. Chainstack BSC WebSocket Provider & Auto-Reconnect
// ==========================================
function cleanupProvider() {
  try {
    isProviderReady = false;
    if (pingInterval) {
      clearInterval(pingInterval);
      pingInterval = null;
    }
    if (provider) {
      try {
        provider.removeAllListeners();
        provider.destroy();
      } catch (_) {}
      provider = null;
    }
  } catch (err) {
    console.error('⚠️ Error cleaning up Chainstack provider:', err.message);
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
      connectChainstackWss();
    }, RECONNECT_DELAY_MS);
  } catch (err) {
    console.error('⚠️ Error in scheduleReconnect:', err.message);
  }
}

async function connectChainstackWss() {
  const currentGen = ++providerGeneration;

  try {
    cleanupProvider();
    console.log('🔌 Connecting to BSC Chainstack WebSocket...');

    provider = new ethers.WebSocketProvider(BSC_WSS_URL, 56, { staticNetwork: true });

    const rawWs = provider.websocket;
    if (rawWs && typeof rawWs.on === 'function') {
      rawWs.on('error', (err) => {
        console.error('❌ Chainstack BSC WebSocket error:', err.message);
        scheduleReconnect(currentGen);
      });
      rawWs.on('close', (code) => {
        console.warn(`🔴 Chainstack BSC WebSocket closed (Code: ${code})`);
        scheduleReconnect(currentGen);
      });
    }

    provider.on('error', (err) => {
      console.error('❌ Ethers WebSocketProvider error:', err.message);
      scheduleReconnect(currentGen);
    });

    await provider.ready;
    if (currentGen !== providerGeneration) return;

    const latestBlock = await provider.getBlockNumber();
    isProviderReady = true;
    console.log(`🟢 Connected to BSC Chainstack WebSocket (Block: #${latestBlock})`);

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
// 4. DexScreener Discovery (Boosts + Profiles + Organic WBNB Search) & Single-Batch Fetch
// ==========================================
function dexScreenerGet(url) {
  const run = async () => {
    try {
      const now = Date.now();
      if (now < dexRateLimitUntil) {
        const waitSec = Math.ceil((dexRateLimitUntil - now) / 1000);
        console.log(`⏳ Skipping DexScreener call (429 cooldown: ${waitSec}s left)`);
        return null;
      }

      const elapsed = now - lastDexCallAt;
      if (elapsed < DEX_MIN_CALL_SPACING_MS) {
        await sleep(DEX_MIN_CALL_SPACING_MS - elapsed);
      }

      if (Date.now() < dexRateLimitUntil) {
        return null;
      }

      lastDexCallAt = Date.now();
      const response = await axios.get(url, {
        headers: {
          'User-Agent': DEXSCREENER_USER_AGENT,
          Accept: 'application/json',
        },
        timeout: 8000,
      });

      return response.data;
    } catch (err) {
      if (err.response?.status === 429) {
        dexRateLimitUntil = Date.now() + DEX_429_COOLDOWN_MS;
        console.warn(
          `⚠️ DexScreener 429 Too Many Requests. Cooling down for ${DEX_429_COOLDOWN_MS / 1000}s...`
        );
      } else {
        console.error('⚠️ DexScreener request failed:', err.message);
      }
      return null;
    }
  };

  const next = dexRequestLock.then(run, run);
  dexRequestLock = next.catch(() => null);
  return next;
}

function mergeBscPairsIntoMap(pairs, targetMap) {
  if (!Array.isArray(pairs)) return;

  for (const pair of pairs) {
    if (String(pair?.chainId || '').toLowerCase() !== 'bsc') continue;
    const displayAddress = pair?.baseToken?.address;
    if (!displayAddress) continue;

    const tokenLower = displayAddress.toLowerCase();
    if (tokenLower === WBNB_ADDRESS) continue;

    const liquidityUsd = Number(pair?.liquidity?.usd) || 0;
    const volumeH1 = Number(pair?.volume?.h1) || 0;
    const existing = targetMap.get(tokenLower);

    if (
      !existing ||
      liquidityUsd > existing.liquidityUsd ||
      (liquidityUsd === existing.liquidityUsd && volumeH1 > existing.volumeH1)
    ) {
      targetMap.set(tokenLower, {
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
}

// Single HTTP request for up to 30 BSC addresses (NO loop)
async function fetchBscPairsBatch(addresses) {
  const bestPairsByToken = new Map();
  try {
    if (!Array.isArray(addresses) || addresses.length === 0) return bestPairsByToken;

    const batch = [...new Set(addresses.map((a) => String(a).trim()).filter(Boolean))].slice(
      0,
      DEXSCREENER_MAX_BATCH
    );
    if (batch.length === 0) return bestPairsByToken;

    const data = await dexScreenerGet(`${DEXSCREENER_TOKENS_URL}/${batch.join(',')}`);
    mergeBscPairsIntoMap(data?.pairs, bestPairsByToken);
  } catch (err) {
    console.error('⚠️ Error in fetchBscPairsBatch:', err.message);
  }
  return bestPairsByToken;
}

async function discoverAndBatchBscPairs() {
  const allPairsMap = new Map();

  try {
    const boostsData = await dexScreenerGet(DEXSCREENER_BOOSTS_URL);
    const profilesData = await dexScreenerGet(DEXSCREENER_PROFILES_URL);
    const organicSearchData = await dexScreenerGet(DEXSCREENER_SEARCH_WBNB_URL);

    const now = Date.now();
    const isEligibleForBatch = (lowerAddr) => {
      if (!lowerAddr || lowerAddr === WBNB_ADDRESS || alertedTokens.has(lowerAddr)) return false;
      const rejectedAt = rejectedTokensCache.get(lowerAddr);
      if (rejectedAt && now - rejectedAt < REJECT_COOLDOWN_MS) return false;
      return true;
    };

    const priorityMap = new Map(); // tokenLower -> displayAddress (from Boosts & Profiles)
    const collectFromList = (list) => {
      if (!Array.isArray(list)) return;
      for (const item of list) {
        if (String(item?.chainId || '').toLowerCase() !== 'bsc' || !item?.tokenAddress) continue;
        const displayAddr = String(item.tokenAddress).trim();
        const lowerAddr = displayAddr.toLowerCase();
        if (isEligibleForBatch(lowerAddr) && !priorityMap.has(lowerAddr)) {
          priorityMap.set(lowerAddr, displayAddr);
        }
      }
    };

    collectFromList(boostsData);
    collectFromList(profilesData);

    // Extract organic BSC pairs from search?q=WBNB and merge directly
    const organicPairs = Array.isArray(organicSearchData?.pairs) ? organicSearchData.pairs : [];
    mergeBscPairsIntoMap(organicPairs, allPairsMap);

    const combinedBatchAddresses = [...priorityMap.values()];
    for (const pair of organicPairs) {
      if (String(pair?.chainId || '').toLowerCase() !== 'bsc') continue;
      const displayAddr = pair?.baseToken?.address;
      if (!displayAddr) continue;
      const lowerAddr = displayAddr.toLowerCase();
      if (isEligibleForBatch(lowerAddr) && !priorityMap.has(lowerAddr)) {
        priorityMap.set(lowerAddr, displayAddr);
        combinedBatchAddresses.push(displayAddr);
      }
    }

    // Fetch up to 30 unique addresses in 1 single HTTP request and merge freshest data
    if (combinedBatchAddresses.length > 0) {
      const batchPairs = await fetchBscPairsBatch(combinedBatchAddresses);
      for (const [tokenLower, pairObj] of batchPairs.entries()) {
        allPairsMap.set(tokenLower, pairObj);
      }
    }
  } catch (err) {
    console.error('⚠️ Error in discoverAndBatchBscPairs:', err.message);
  }

  return allPairsMap;
}

// ==========================================
// 5. GoPlus Security API Analysis (BSC Chain 56)
// ==========================================
async function analyzeTokenWithGoPlus(candidate) {
  try {
    const addrLower = candidate.tokenLower;
    const res = await axios.get(`${GOPLUS_BSC_URL}?contract_addresses=${addrLower}`, {
      headers: {
        'User-Agent': DEXSCREENER_USER_AGENT,
        Accept: 'application/json',
      },
      timeout: 8000,
    });

    const sec = res?.data?.code === 1 ? res?.data?.result?.[addrLower] : null;
    if (!sec) {
      return { passed: false, reason: 'GoPlus security data unavailable' };
    }

    if (sec.is_honeypot === '1') {
      return { passed: false, reason: 'Confirmed honeypot (is_honeypot=1)' };
    }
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
            reason: `Top 10 holders exceed limit (${top10Percent.toFixed(2)}% > ${MAX_TOP10_PERCENT}%)`,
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

    const creatorAddress =
      sec.creator_address && ethers.isAddress(sec.creator_address)
        ? sec.creator_address
        : sec.owner_address && ethers.isAddress(sec.owner_address)
        ? sec.owner_address
        : null;

    const honeypotStatus =
      sec.is_honeypot === '0' ? 'Safe ✅ (Not Honeypot)' : 'Pending ⏳ (Unverified)';

    return {
      passed: true,
      honeypotStatus,
      buyTaxPercent,
      sellTaxPercent,
      top10Percent,
      top1Percent,
      creatorAddress,
    };
  } catch (err) {
    return { passed: false, reason: `GoPlus request failed: ${err.message}` };
  }
}

// ==========================================
// 6. Chainstack Deep On-Chain Analysis (Dev <= 5% & Live Activity)
// ==========================================
async function analyzeOnChainWithChainstack(candidate, creatorAddress) {
  const result = {
    passed: true,
    devStatus: 'Unknown (N/A)',
    devHoldingPct: null,
    latestBlock: 0,
    recentTxCount: 0,
    liveActivityLabel: 'Verified ✅',
  };

  try {
    if (!provider || !isProviderReady) {
      console.warn('⚠️ Chainstack WSS provider not ready; skipping live on-chain confirmation.');
      result.liveActivityLabel = 'Provider Reconnecting';
      return result;
    }

    const latestBlock = await provider.getBlockNumber();
    result.latestBlock = latestBlock;

    const fromBlock = Math.max(0, latestBlock - LIVE_ACTIVITY_LOOKBACK_BLOCKS);
    const recentLogs = await provider.getLogs({
      address: candidate.displayAddress,
      fromBlock,
      toBlock: latestBlock,
    });

    result.recentTxCount = Array.isArray(recentLogs) ? recentLogs.length : 0;

    if (result.recentTxCount === 0) {
      return {
        ...result,
        passed: false,
        reason: `No live on-chain txs in last ${LIVE_ACTIVITY_LOOKBACK_BLOCKS} blocks (~1m)`,
      };
    }

    result.liveActivityLabel = `Block #${latestBlock} (${result.recentTxCount} live logs/1m) 🔥`;

    if (
      creatorAddress &&
      creatorAddress.toLowerCase() !== ZERO_ADDRESS &&
      creatorAddress.toLowerCase() !== DEAD_ADDRESS
    ) {
      const tokenContract = new ethers.Contract(candidate.displayAddress, ERC20_ABI, provider);
      const [balRaw, supplyRaw, decimalsRaw] = await Promise.all([
        tokenContract.balanceOf(creatorAddress),
        tokenContract.totalSupply(),
        tokenContract.decimals().catch(() => 18n),
      ]);

      const decimals = Number(decimalsRaw);
      const devBalance = Number(ethers.formatUnits(balRaw, decimals));
      const totalSupply = Number(ethers.formatUnits(supplyRaw, decimals));

      const devHoldingPct = totalSupply > 0 ? (devBalance / totalSupply) * 100 : 0;
      result.devHoldingPct = devHoldingPct;

      if (devHoldingPct > MAX_DEV_HOLDING_PERCENT) {
        return {
          ...result,
          passed: false,
          reason: `Dev holds too much (${devHoldingPct.toFixed(2)}% > ${MAX_DEV_HOLDING_PERCENT}%)`,
        };
      }

      if (devHoldingPct < 0.05) {
        result.devStatus = 'Sold ✅';
      } else {
        result.devStatus = `Holding ${devHoldingPct.toFixed(2)}% (<=${MAX_DEV_HOLDING_PERCENT}% ✅)`;
      }
    } else {
      result.devStatus = 'Renounced / N/A';
    }

    return result;
  } catch (err) {
    console.error(`⚠️ Chainstack on-chain analysis error (${candidate.displayAddress}):`, err.message);
    if (String(err.message || '').toLowerCase().includes('closed') || String(err.message || '').toLowerCase().includes('socket')) {
      scheduleReconnect(providerGeneration);
    }
    return {
      ...result,
      liveActivityLabel: 'RPC Check Skipped',
    };
  }
}

// ==========================================
// 7. Hard Sleep Control (10 Minutes After Alert)
// ==========================================
function activateHardSleep() {
  try {
    if (isSleeping) return;

    isSleeping = true;
    sleepUntil = Date.now() + HARD_PAUSE_DURATION_MS;

    if (sleepTimer) {
      clearTimeout(sleepTimer);
    }

    console.log(
      `😴 10-minute hard sleep activated. Discovery paused; DexScreener multiplier tracker remains active.`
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
// 8. Telegram Alerts & 70s Multiplier Tracker
// ==========================================
async function sendTelegramAlert(candidate, security, onChain) {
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
      `👨‍💻 <b>Dev Status:</b> <code>${escapeHtml(onChain.devStatus)}</code>`,
      `⚡ <b>On-Chain Activity:</b> <code>${escapeHtml(onChain.liveActivityLabel)}</code>`,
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
      `✅ BSC GOLDEN ALERT SENT: $${candidate.symbol} (${displayCA}) | MC: ${formatUsd(candidate.marketCapUsd)} | Dev: ${onChain.devStatus} [msg_id: ${messageId}]`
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
  // Never contact DexScreener when there are no tracked tokens
  if (trackedTokens.size === 0 || isCheckingMultipliers) return;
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

    if (trackedTokens.size === 0 || activeAddresses.length === 0) return;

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
// 9. Hybrid Golden Filter Scanner (Every 70s: Boosts + Profiles + Organic Search)
// ==========================================
async function scanBscGoldenFilter() {
  if (isSleeping || isScanningDexScreener) return;
  isScanningDexScreener = true;

  try {
    const pairsMap = await discoverAndBatchBscPairs();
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
      console.log(`🔎 Scanned ${pairsMap.size} BSC pairs (boosted + organic): 0 matched Golden Filter (14-28m).`);
      return;
    }

    goldenCandidates.sort((a, b) => b.volumeH1 - a.volumeH1);
    console.log(
      `🎯 Golden Filter matched ${goldenCandidates.length} BSC token(s). Running GoPlus + Chainstack On-Chain verification...`
    );

    for (const candidate of goldenCandidates) {
      if (isSleeping) break;

      // 1. GoPlus Security Check (Top 10 <= 27%, Top 1 <= 5%)
      const security = await analyzeTokenWithGoPlus(candidate);
      if (!security.passed) {
        console.log(
          `🚫 GoPlus rejected $${candidate.symbol} (${candidate.displayAddress}): ${security.reason}`
        );
        rejectedTokensCache.set(candidate.tokenLower, Date.now());
        await sleep(300);
        continue;
      }

      // 2. Chainstack Deep On-Chain Verification (Dev <= 5% + Live Block Activity)
      const onChain = await analyzeOnChainWithChainstack(candidate, security.creatorAddress);
      if (!onChain.passed) {
        console.log(
          `🚫 Chainstack rejected $${candidate.symbol} (${candidate.displayAddress}): ${onChain.reason}`
        );
        rejectedTokensCache.set(candidate.tokenLower, Date.now());
        continue;
      }

      // 3. Send Alert & Activate 10-Minute Cooldown
      const messageId = await sendTelegramAlert(candidate, security, onChain);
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
  }, 3000);

  // Run Golden Filter scan every 70 seconds
  setInterval(() => {
    scanBscGoldenFilter();
  }, DISCOVERY_INTERVAL_MS);

  // Stagger Multiplier Tracker by 35s and run every 70 seconds
  setTimeout(() => {
    checkAllMultipliers();
    setInterval(() => {
      checkAllMultipliers();
    }, MULTIPLIER_CHECK_INTERVAL_MS);
  }, 35 * 1000);

  console.log('⏱️ Schedulers started: BSC Hybrid Filter (70s) & Multiplier Tracker (70s, staggered by 35s)');
}

// ==========================================
// 10. Memory Cleanup (Every 10 Minutes)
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
        `🧹 Memory cleanup [${statusLabel} | WSS: ${isProviderReady ? 'Connected' : 'Reconnecting'}]: Cleared ${clearedRejects} rejected cache | Multipliers: ${trackedTokens.size} | Alerts Sent: ${alertedTokens.size}`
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
        mode: 'Hybrid (DexScreener Boosted+Organic + GoPlus + Chainstack WSS)',
        strategy: 'Golden Filter (14m-28m | >=150 buys | >$35K vol | >=$7K liq | Top10 <=27% | Dev <=5%)',
        pollingIntervalSeconds: DISCOVERY_INTERVAL_MS / 1000,
        chainstackConnected: isProviderReady,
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
// 12. Start Bot
// ==========================================
async function startBot() {
  try {
    console.log('🚀 Starting BSC Hybrid Alpha Bot (70s polling | Boosted+Organic | Top10 <=27% | Dev <=5% | 10m sleep)...');
    startMemoryCleanup();
    await connectChainstackWss();
    startSchedulers();
  } catch (err) {
    console.error('❌ Startup error:', err.message);
  }
}

startBot();
