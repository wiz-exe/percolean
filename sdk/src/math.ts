/**
 * What the pad computes (SPEC 6 and 7) and what a user wants to know about his money. Exact integers, the results of the programs.
 *
 * Money is in USDC base units (10^-6 dollars), coins in coin base units (10^-6 coins), sizes in size units (10^4 coin base units),
 * prices in USDC base units for one contract (10^10 coin base units).
 *
 * A function that a program could refuse returns `{ error }` instead: `if ("error" in quote) explain(quote.error)`.
 */
import type { PublicKey } from "@solana/web3.js";
import { type Addresses, NOBODY } from "./addresses.ts";
import {
  type Account,
  BPS,
  CONTRACT,
  type ErrorCode,
  OVERFLOW,
  Refusal,
  clearDeadLeg,
  contractsOf,
  isEmpty,
  isShort,
  isYoung,
  marginOf,
  marketOf,
  max,
  min,
  need,
  positionIn,
  refresh,
  resultOf,
  signed,
  trade,
  under,
  up,
  value,
  withDeposit,
  withPrice,
  withWithdrawal,
  withdrawable,
} from "./engine.ts";
import { ACTIVE, CURVE, type Coin, type Config, FLAT, LONG, type Market, POOL, type Portfolio, RESOLVED, SHORT } from "./layout.ts";

export { type Account, BPS, CONTRACT, type ErrorCode, contractsOf, isEmpty, isYoung, value };

export const SUPPLY = 10n ** 15n;
/** Coin base units in one size unit. */
export const SU = 10_000n;
export const MAX_PRICE = 10n ** 12n;
const SCALE = 10n ** 10n;
const U64 = 2n ** 64n;
/** `tend` moves no smaller amount. */
const LEAST = 50_000n;

/**
 * In bps of x: what a sale may add to the vault's risk for nothing, what losers may owe the vault before the price waits for them, the
 * longs that stop a rise, and the most for the bankruptcy buffer.
 */
const FREE = 10n;
const LATE = 15n;
const LARGEST = 1_200n;
const BUFFER = 30n;
/** What the bankruptcy buffer has at least. */
const LEAST_BUFFER = 1_000_000n;

/** The pad's errors that this file gives. */
const KEY = 1003;
const NOTHING = 1007;
const TIER = 1011;
const SMALL = 1020;
const SLIPPAGE = 1021;
const CASH = 1022;
const MARKET = 1032;
const OLD_PRICE = 1033;
const CHANGED = 1034;
const LIMIT = 1035;
/** What Core answers if money is to leave a portfolio with an old price in one of its markets. */
const STALE = 122;

export type Refused = { readonly error: ErrorCode };

export function attempt<T>(compute: () => T): T | Refused {
  try {
    return compute();
  } catch (problem) {
    if (problem instanceof Refusal) return { error: problem.code };
    throw problem;
  }
}

/** A result that must fit into 64 bits, as the programs demand it. */
function fits(n: bigint): bigint {
  need(n >= 0n && n < U64, OVERFLOW);
  return n;
}
const fl = (a: bigint, b: bigint, d: bigint) => fits((a * b) / d);
const cl = (a: bigint, b: bigint, d: bigint) => fits(up(a * b, d));

// a coin

/** Everything that a trade in one coin depends on. */
export type CoinState = {
  readonly coin: Coin;
  /** null: there is no such account. */
  readonly market: Market | null;
  /** The vault's portfolio in Core. */
  readonly maker: Portfolio | null;
  /** The balance of `usdc_vault`. */
  readonly cash: bigint;
  /** The slot for which to compute. `readCoin` sets it a little later than the slot that it read. */
  readonly slot: bigint;
};

export const price = (x: bigint, y: bigint) => min(MAX_PRICE, max(1n, (x * SCALE) / y));
export const priceOf = (coin: Coin) => price(coin.x, coin.y);
/** The price at which every coin of this configuration starts. */
export const startPrice = (config: Config) => price(config.x0, config.y0);
/** What all coins together are worth at this price. */
export const valueOfAll = (p: bigint) => (p * SUPPLY) / SCALE;
/** The highest leverage of a coin: 2, 3 or 5. */
export const leverageOf = (coin: Coin) => Math.round(Number(BPS) / Number(coin.im));

/** How much of the curve is sold, in bps. 10,000 in the pool. */
export function sold(coin: Coin): bigint {
  if (coin.status === POOL) return BPS;
  const start = (coin.x * coin.y) / coin.x0;
  return (under(start, coin.y) * BPS) / (start - coin.yEnd);
}

/** A new market of Core starts with its indexes here. */
const FIRST_INDEX = 2n ** 62n;

/** A coin right after its launch with this config, before the first trade. */
export function newCoin(
  at: Addresses,
  config: Config,
  tier: number,
  { mint = NOBODY, creator = NOBODY, slot = 0n, marketId = 1n } = {},
): CoinState {
  const p = at.of(mint);
  const row = config.tiers[tier];
  need(row !== undefined, TIER);
  const { x0, y0, lp, stock, newest: older, launches } = config;
  const { feeBps, feeVaultBps, feeCreatorBps, minFee, spreadBps, spreadCreatorBps, spreadProtocolBps } = config;
  const coin: Coin = {
    ...{ header: 0n, request: 0n, answerPrice: 0n, answerQuantity: 0n },
    ...{ status: CURVE, mint, creator, pendingCreator: NOBODY, coinVault: p.coinVault, usdcVault: p.usdcVault },
    ...{ market: p.market, maker: p.maker, older, x: x0, y: y0, x0, yEnd: y0 - config.sale, lp, stock },
    ...{ netLong: 0n, netShort: 0n, longs: 0n, shorts: 0n, creatorOwed: 0n, protocolOwed: 0n },
    ...{ marketId, seq: 0n, tier: BigInt(tier) },
    ...{ feeBps, feeVaultBps, feeCreatorBps, minFee, spreadBps, spreadCreatorBps, spreadProtocolBps },
    ...{ ...row, createdSlot: slot, number: launches + 1n, bump: 255n, handBump: 255n, mark: 0n },
  };
  const market: Market = {
    ...{ status: ACTIVE, maxFrontBps: 0, marketId, dex: at.dex, oracleAuth: p.coin, rewardRecipient: p.coin, rentTo: p.coin },
    ...{ crossMarginBufferAuth: NOBODY, bankruptcyBufferAuth: p.coin, minBankruptcyBufferBps: 0n },
    ...{ imBps: row.im, mmBps: row.mm, liqFeeBps: row.liq, tradeFeeBps: 0n, maxMoveBps: row.step, fundingCfg: 0n },
    ...{ maxOi: 10n ** 10n, minMm: 100_000n, maxStaleness: 1_512_000n, markPrice: 0n, lastOracleSlot: slot },
    ...{ premiumEwma: FIRST_INDEX, kLong: FIRST_INDEX, kShort: FIRST_INDEX, fundingOwed: FIRST_INDEX },
    ...{ premiumSlot: 0n, remLong: 0n, remShort: 0n },
    ...{ oiLong: 0n, oiShort: 0n, rawBasisLong: 0n, rawBasisShort: 0n, activeLegs: 0n, realizedPool: 0n, totalPosPnl: 0n },
    ...{ crossMarginBuffer: 0n, crossMarginLent: 0n, bankruptcyBuffer: 0n, rewardAccrued: 0n },
    ...{ resolvedNum: 0n, resolvedDen: 0n, windDownSlot: 0n },
  };
  const maker = { ...emptyPortfolio(at.dex, p.hand), matcherCtx: p.coin };
  return { coin, market, maker, cash: 0n, slot: slot + 2n };
}

/** All coins that are neither on the curve nor the vault's. */
const othersOf = (c: Coin) => SUPPLY - (c.y - c.yEnd) - c.lp - c.stock;

/** What everybody who holds coins would get if all of them sold now. */
export function claimOf(c: Coin): bigint {
  const others = othersOf(c);
  return fl(c.x, others, c.y + others);
}

/** The part of the claim that always stays in the vault. */
const keptOf = (c: Coin) => (claimOf(c) * 3n) / 4n;
/** What has to be in the vault: the fees that it owes, and the part that always stays, or with `back` the whole claim. */
const keepOf = (c: Coin, back: boolean) => c.creatorOwed + c.protocolOwed + (back ? claimOf(c) : keptOf(c));
const spareOf = (c: Coin, cash: bigint) => under(cash, keepOf(c, false));
const missingOf = (c: Coin, cash: bigint, back: boolean) => under(keepOf(c, back), cash);

/** What op 10 and op 11 would pay out now. */
export function claimable(state: CoinState): { creator: bigint; protocol: bigint } {
  const most = under(state.cash, keptOf(state.coin));
  return { creator: min(state.coin.creatorOwed, most), protocol: min(state.coin.protocolOwed, most) };
}

/** Op 10 or op 11. */
export function claim(state: CoinState, who: "creator" | "protocol"): CoinState | Refused {
  return attempt(() => {
    const amount = claimable(state)[who];
    need(amount > 0n, NOTHING);
    const { coin, cash } = state;
    const owed = who === "creator" ? { creatorOwed: coin.creatorOwed - amount } : { protocolOwed: coin.protocolOwed - amount };
    return { ...state, coin: { ...coin, ...owed }, cash: cash - amount };
  });
}

/** The vault sells coins on the curve, at most its stock. */
function sellCoins(c: Coin, asked: bigint): Coin {
  const n = min(asked, c.stock);
  return { ...c, x: c.x - fl(c.x, n, c.y + n), y: c.y + n, stock: c.stock - n };
}

/** The vault buys coins on the curve. */
function buyCoins(c: Coin, n: bigint): Coin {
  return { ...c, x: c.x + cl(c.x, n, c.y - n), y: c.y - n, stock: c.stock + n };
}

// spot

const feeOf = (c: Coin, amount: bigint) => max(fl(amount, c.feeBps, BPS), c.minFee);

function split(c: Coin, fee: bigint): Coin {
  const toVault = fl(fee, c.feeVaultBps, BPS);
  const toCreator = fl(fee, c.feeCreatorBps, BPS);
  return { ...c, creatorOwed: c.creatorOwed + toCreator, protocolOwed: c.protocolOwed + fee - toVault - toCreator };
}

/** How far the price of a trade is from the one of the curve before it, in bps. */
const impactOf = (before: bigint, paid: bigint) => ((paid > before ? paid - before : before - paid) * BPS) / before;

export type BuyQuote = {
  /** What goes into the curve. Less than asked for only in the last buy. */
  readonly used: bigint;
  readonly fee: bigint;
  /** used + fee: what leaves the wallet. */
  readonly pays: bigint;
  /** Coins that the user gets. */
  readonly out: bigint;
  /** This buy takes the last coins of the curve and opens the pool. */
  readonly last: boolean;
  readonly impactBps: bigint;
  readonly state: CoinState;
};

/** Op 6. `amount` goes into the curve, the fee comes on top. */
export function quoteBuy(state: CoinState, amount: bigint, least = 0n): BuyQuote | Refused {
  return attempt(() => {
    const c = state.coin;
    need(amount > 0n, SMALL);
    let used = amount;
    let out = fl(c.y, amount, fits(c.x + amount));
    const last = c.status !== POOL && out >= c.y - c.yEnd;
    if (last) {
      out = c.y - c.yEnd;
      used = cl(c.x, out, c.yEnd);
    }
    need(out > 0n, SMALL);
    need(out >= least, SLIPPAGE);
    const fee = feeOf(c, used);
    let coin: Coin = { ...split(c, fee), x: c.x + used, y: c.y - out, seq: c.seq + 1n };
    if (last) {
      const real = coin.x - coin.x0;
      const kept = min(coin.lp, fl(real, coin.y, coin.x));
      coin = { ...coin, stock: coin.stock + coin.lp - kept, x: real, y: kept, x0: 0n, yEnd: 0n, lp: 0n, status: POOL };
    }
    const impactBps = impactOf(priceOf(c), (used * SCALE) / out);
    return { used, fee, pays: used + fee, out, last, impactBps, state: { ...state, coin, cash: state.cash + used + fee } };
  });
}

/** The largest `amount` for a buy that costs at most `budget` with its fee. */
export function amountFor(coin: Coin, budget: bigint): bigint {
  let amount = min(under(budget, coin.minFee), (budget * BPS) / (BPS + coin.feeBps) + 1n);
  while (amount > 0n && amount + feeOf(coin, amount) > budget) amount -= 1n;
  return amount;
}

export type SellQuote = {
  /** What comes out of the curve. */
  readonly gross: bigint;
  readonly fee: bigint;
  /** What the sale pays on top of the fee, because it takes the curve below the price at which longs are paid. Mostly 0. */
  readonly extra: bigint;
  /** gross - fee - extra: what the user gets. */
  readonly paid: bigint;
  readonly impactBps: bigint;
  readonly state: CoinState;
};

const grossOf = (c: Coin, amount: bigint) => fl(c.x, amount, fits(c.y + amount));

/** What the open longs would cost the vault if they ended while the curve is at `p`: it holds their coins, and Core pays them. */
const exposure = (c: Coin, p: bigint) => value(c.netLong, under(c.mark, p));

/** The exposure that a sale adds, less the free part. */
function extraOf(c: Coin, amount: bigint): bigint {
  const after = price(c.x - grossOf(c, amount), c.y + amount);
  return under(exposure(c, after), max(exposure(c, priceOf(c)), fl(c.x, FREE, BPS)));
}

/** Op 7. Refused with 1022 while the vault has less money than it would pay: a `tend` with `back` in front of it helps. */
export function quoteSell(state: CoinState, amount: bigint, least = 0n): SellQuote | Refused {
  return attempt(() => {
    const c = state.coin;
    need(amount > 0n, SMALL);
    const gross = grossOf(c, amount);
    const fee = feeOf(c, gross);
    const extra = extraOf(c, amount);
    need(gross > fee + extra, SMALL);
    const paid = gross - fee - extra;
    need(paid >= least, SLIPPAGE);
    need(state.cash >= paid, CASH);
    const coin = { ...split(c, fee), x: c.x - gross, y: c.y + amount, seq: c.seq + 1n };
    const impactBps = impactOf(priceOf(c), (gross * SCALE) / amount);
    return { gross, fee, extra, paid, impactBps, state: { ...state, coin, cash: state.cash - paid } };
  });
}

// limits and margins

/** The contracts that a side may have: a share of the coins that the curve still has for buyers, now and after the sale. */
const limitOf = (c: Coin, bps: bigint) => fl(c.y - c.yEnd + c.lp, bps, 10n ** 8n);

/** The contracts of the larger side of the users. */
const largerSide = (c: Coin) => max(c.longs, c.shorts);

/** Core asks for no smaller initial margin. */
const LEAST_MARGIN = 100_000n;

/** The margin of `q` contracts for `rate` bps, with a little on top. */
const marginFor = (q: bigint, p: bigint, rate: bigint) => (q === 0n ? 0n : max(LEAST_MARGIN, cl(value(q, p), rate + 20n, BPS)));

/**
 * What the vault must have in Core at the price `p`. When the smaller side of the users closes, the vault's position grows up to the
 * larger side, and Core asks for the initial margin of that. If the smaller side is empty the maintenance margin is enough.
 */
const mustOf = (c: Coin, p: bigint) => marginFor(largerSide(c), p, c.longs === 0n || c.shorts === 0n ? c.mm : c.im);

// tend

/**
 * Why Core gets its old price again although the curve is somewhere else.
 * - "size": the longs of all users would be worth more than 12% of the curve's money. It goes on when some of them close.
 * - "losers": the vault has won, and nobody has collected it from the losers in Core. It goes on after Core's op 10 for them, or 12
 *   for a broke one.
 * - "money": the vault has too little for the margins that it needs after the move.
 */
export type Wait = "size" | "losers" | "money";

export type Tended = {
  readonly state: CoinState;
  /** null: no price, because of `back`, or because the market has one from this slot or is not active. */
  readonly price: { readonly next: bigint; readonly exact: bigint } | null;
  /** null: the price for Core follows the curve, or is there already. */
  readonly waits: Wait | null;
  /** Money into the market's bankruptcy buffer, into the vault's portfolio, back from both, and from the market's rewards. */
  readonly buffer: bigint;
  readonly margin: bigint;
  readonly back: bigint;
  readonly bufferBack: bigint;
  readonly reward: bigint;
};

/** The vault's position in Core. Its portfolio has no other market, so it stands in place 0. */
const vaultPlace = (maker: Portfolio | null) => maker?.positions.find((p) => p.place === 0);

/** The price that `tend` gives to Core at this slot if it need not wait: the one of the curve, as far as a step reaches. */
function nextPrice(c: Coin, m: Market, slot: bigint): bigint {
  const exact = priceOf(c);
  if (isEmpty(m)) return exact;
  const step = slot - m.lastOracleSlot === 1n && m.maxMoveBps > 1n ? m.maxMoveBps / 2n : m.maxMoveBps;
  const reach = fl(m.markPrice, step, BPS);
  return min(max(exact, under(m.markPrice, reach)), m.markPrice + reach);
}

/** How much money the bankruptcy buffer should have. A dollar is there before the first position opens. */
function bufferFor(c: Coin, m: Market, top: bigint): bigint {
  if (isEmpty(m)) return LEAST_BUFFER;
  const steps = cl(value(max(m.oiLong, m.oiShort), top), 3n * c.step, BPS);
  return max(LEAST_BUFFER, min(steps, fl(c.x, BUFFER, BPS)));
}

/** What comes back from the bankruptcy buffer. Core gives nothing while a side has units that are worth no contract. */
function bufferBackOf(c: Coin, m: Market, cash: bigint, back: boolean): bigint {
  if (isEmpty(m)) return min(m.bankruptcyBuffer, missingOf(c, cash, back));
  const isUncleared = (m.oiLong === 0n && m.rawBasisLong > 0n) || (m.oiShort === 0n && m.rawBasisShort > 0n);
  if (m.status !== ACTIVE || isUncleared) return 0n;
  const want = bufferFor(c, m, m.markPrice);
  return under(m.bankruptcyBuffer, want + want / 2n);
}

/** How much money the vault's portfolio should have. */
function targetOf(c: Coin, top: bigint): bigint {
  const size = value(max(largerSide(c), limitOf(c, max(c.maxLong, c.maxShort))), top);
  return cl(size + size / 4n, c.im, BPS) + 1_000_000n;
}

/** The money of the vault's portfolio less the loss that Core has not booked yet. */
function makerEquity(maker: Portfolio, m: Market | null): bigint {
  const place = vaultPlace(maker);
  const money = maker.capital + maker.totalLockedMm;
  if (!m || !place) return money;
  const index = place.side === LONG ? m.kLong : m.kShort;
  return under(money, under(cl(place.rawBasis, under(place.entryK, index), CONTRACT * BPS), place.posPnl));
}

/** Why the price has to wait instead of going to `next`. */
function waitFor(c: Coin, m: Market, maker: Portfolio, next: bigint): Wait | null {
  const mark = m.markPrice;
  if (next > mark && value(c.longs, next) > fl(c.x, LARGEST, BPS)) return "size";
  // what the vault has won and nobody has paid
  const waiting = min(vaultPlace(maker)?.posPnl ?? 0n, under(m.totalPosPnl, m.realizedPool));
  const wins = next < mark ? c.netLong > 0n : next > mark && c.netShort > 0n;
  if (wins && waiting > fl(c.x, LATE, BPS)) return "losers";
  const loss = value(c.netLong + c.netShort, c.netLong > 0n ? under(next, mark) : under(mark, next));
  const asks = loss + mustOf(c, next);
  return asks > mustOf(c, mark) && makerEquity(maker, m) < asks ? "money" : null;
}

/** Op 8. With `back` Core gets no price, and what the vault can miss there comes back until it could pay the whole claim. */
export function tend(before: CoinState, back = false): Tended | Refused {
  return attempt(() => tended(before, back));
}

function tended(before: CoinState, back: boolean): Tended {
  let { coin: c, market: m, maker, cash } = before;
  const { slot } = before;
  need(!c.market.equals(NOBODY) && !c.maker.equals(NOBODY), KEY);
  const live = m?.status === ACTIVE;
  const taken = m ? vaultPlace(maker) : undefined;
  const moved = { buffer: 0n, margin: 0n, back: 0n, bufferBack: 0n, reward: 0n };
  let given: Tended["price"] = null;
  let waits: Tended["waits"] = null;

  // 1 what Core has
  const held = m ? contractsOf(taken, m) : 0n;
  const netLong = taken?.side === SHORT ? held : 0n;
  const netShort = taken?.side === LONG ? held : 0n;
  if (c.netLong > netLong) c = sellCoins(c, (c.netLong - netLong) * SU);
  c = { ...c, netLong, netShort, longs: under(m?.oiLong ?? 0n, netShort), shorts: under(m?.oiShort ?? 0n, netLong) };

  if (m && live) {
    // 2 the next price
    const mark = m.markPrice;
    const moves = slot > m.lastOracleSlot && !back;
    let next = moves ? nextPrice(c, m, slot) : mark;
    const top = max(mark, next);

    // 3 money for the bankruptcy buffer
    const want = bufferFor(c, m, top);
    const lacks = m.bankruptcyBuffer < want && !(back && isEmpty(m));
    const buffer = lacks ? min(want + want / 2n - m.bankruptcyBuffer, spareOf(c, cash)) : 0n;
    if (buffer >= LEAST) {
      moved.buffer = buffer;
      cash -= buffer;
      m = { ...m, bankruptcyBuffer: m.bankruptcyBuffer + buffer };
    }

    // 4 money for the vault's portfolio
    if (maker && !back) {
      const target = targetOf(c, top);
      const missing = under(target, makerEquity(maker, m));
      const margin = missing > target / 16n ? min(missing, spareOf(c, cash)) : 0n;
      if (margin >= LEAST) {
        moved.margin = margin;
        cash -= margin;
        maker = withDeposit(maker, margin);
      }
    }

    if (moves) {
      // 5 does the price wait
      waits = maker && waitFor(c, m, maker, next);
      if (waits) next = mark;
      // 6
      m = withPrice(m, next, slot);
      c = { ...c, mark: next };
      given = { next, exact: priceOf(c) };
    }
  }

  // 7 the vault's result, and away with units that are worth no contract
  if (m && maker && taken) {
    const settled = refresh(maker, new Map([[m.marketId, m]]));
    maker = settled.portfolio;
    m = marketOf(settled.markets, m.marketId);
    const place = vaultPlace(maker);
    if (place && place.rawBasis > 0n && contractsOf(place, m) === 0n && m.status !== RESOLVED) {
      ({ portfolio: maker, market: m } = clearDeadLeg(maker, m));
    }
  }

  // 8 money back
  if (maker && moved.margin === 0n) {
    let amount = maker.capital;
    if (live || (m && vaultPlace(maker))) {
      const mark = m?.markPrice ?? 0n;
      const target = targetOf(c, mark);
      const equity = makerEquity(maker, m);
      const above = equity > target + target / 2n ? equity - target : 0n;
      const stays = max(maker.totalIm, marginFor(largerSide(c), mark, c.im));
      amount = min(max(missingOf(c, cash, back), above), maker.capital, under(equity, stays));
      if (amount < LEAST) amount = 0n;
    }
    if (amount > 0n) {
      need(!live || !vaultPlace(maker) || isYoung(m!, slot), STALE);
      moved.back = amount;
      cash += amount;
      maker = withWithdrawal(maker, amount);
    }
  }

  // 9 the two pots
  if (m) {
    const isOver = m.status === RESOLVED;
    const amount = isOver ? m.bankruptcyBuffer : bufferBackOf(c, m, cash, back);
    if (isOver || amount >= LEAST) moved.bufferBack = amount;
    moved.reward = m.rewardAccrued;
    cash += moved.bufferBack + moved.reward;
    m = { ...m, bankruptcyBuffer: m.bankruptcyBuffer - moved.bufferBack, rewardAccrued: 0n };
  }
  return { state: { coin: c, market: m, maker, cash, slot }, price: given, waits, ...moved };
}

/**
 * The coin after the vault's money has come back out of Core as far as it can, and the `back` of each `tend` that does it. Core pays
 * nothing out of a market with an old price, so that needs a new one first.
 */
export function bringBack(state: CoinState): { readonly state: CoinState; readonly tends: readonly boolean[] } | Refused {
  return attempt(() => {
    const { market, slot } = state;
    const isOld = market !== null && market.status === ACTIVE && !isYoung(market, slot);
    const fresh = isOld ? tended(state, false).state : state;
    return { state: tended(fresh, true).state, tends: isOld ? [false, true] : [true] };
  });
}

// trades with the vault

/** What stops the vault: its limit for the open longs or shorts of all users, its own money in Core, or the coins. */
export type Limit = "side" | "money" | "coins";
export type Room = { readonly quantity: bigint; readonly limit: Limit };

/** What the vault can still give to longs (`buys`) or shorts, right after a `tend`. */
function roomAfterTend({ coin: c, market: m, maker }: CoinState, buys: boolean): Room {
  if (!m || !maker || m.markPrice === 0n) return { quantity: 0n, limit: "money" };
  const money = maker.capital + maker.totalLockedMm;
  const means = money < LEAST_MARGIN ? 0n : fl(min(fl(money, BPS, c.im + 20n), 10n ** 13n), CONTRACT, m.markPrice);
  // what is not enough for the other side, which is there already, is not enough for anything
  const carry = means < (buys ? c.shorts : c.longs) ? 0n : means;
  const rooms: Room[] = buys
    ? [
        { quantity: under(limitOf(c, c.maxLong), c.longs), limit: "side" },
        { quantity: under(carry, c.longs), limit: "money" },
        { quantity: under(c.y - c.yEnd, 1n) / SU, limit: "coins" },
      ]
    : [
        { quantity: under(limitOf(c, c.maxShort), c.shorts), limit: "side" },
        { quantity: under(carry, c.shorts), limit: "money" },
        { quantity: under(under(c.stock, c.longs * SU) / 20_000n + c.shorts / 2n, c.shorts), limit: "coins" },
      ];
  return rooms.reduce((least, room) => (room.quantity < least.quantity ? room : least));
}

/** What the vault can still give to longs (`buys`) or shorts now. */
export function room(state: CoinState, buys: boolean): Room | Refused {
  return attempt(() => roomAfterTend(tended(state, false).state, buys));
}

type Fill = { quantity: bigint; price: bigint; fair: bigint; limit: Limit | null; coin: Coin };

/** Op 2, the matcher. `fair` is the price without the spread: the mark or the average of the curve, what is worse for the user. */
function matched(state: CoinState, m: Market, buys: boolean, asked: bigint, reduce: boolean): Fill {
  const c = state.coin;
  const mark = m.markPrice;
  need(m.status === ACTIVE && isYoung(m, state.slot), OLD_PRICE);
  // the side counts too: units that are worth no contract are a position until a `tend` has taken them away
  const place = vaultPlace(state.maker);
  const held = signed(place, m);
  need(held === c.netShort - c.netLong && (held !== 0n || !place || place.side === FLAT), CHANGED);
  const most = roomAfterTend(state, buys);
  const quantity = reduce ? asked : min(asked, most.quantity);
  need(quantity > 0n, LIMIT);
  const limit = quantity < asked ? most.limit : null;
  const n = min(fits(quantity * SU), buys ? under(c.y - c.yEnd, 1n) : c.stock);
  let coin = buys ? buyCoins(c, n) : sellCoins(c, n);
  const average = buys ? cl(c.x, SCALE, c.y - n) : fl(c.x, SCALE, c.y + n);
  const fair = buys ? max(mark, average) : min(mark, average);
  const p = buys ? cl(fair, BPS + c.spreadBps, BPS) : fl(fair, BPS - c.spreadBps, BPS);
  need(p > 0n, LIMIT);
  need(p <= MAX_PRICE, "InvalidAccountData"); // what Core answers
  if (buys) {
    const closes = min(quantity, c.netShort);
    const users = reduce ? { shorts: under(c.shorts, quantity) } : { longs: c.longs + quantity };
    coin = { ...coin, ...users, netShort: c.netShort - closes, netLong: c.netLong + quantity - closes };
  } else {
    const closes = min(quantity, c.netLong);
    const users = reduce ? { longs: under(c.longs, quantity) } : { shorts: c.shorts + quantity };
    coin = { ...coin, ...users, netLong: c.netLong - closes, netShort: c.netShort + quantity - closes };
  }
  const earned = fl(quantity, p > fair ? p - fair : fair - p, CONTRACT);
  coin = {
    ...coin,
    creatorOwed: coin.creatorOwed + fl(earned, c.spreadCreatorBps, BPS),
    protocolOwed: coin.protocolOwed + fl(earned, c.spreadProtocolBps, BPS),
    seq: c.seq + 1n,
    header: 1_413_829_197n,
    request: c.request + 1n,
    answerPrice: p,
    answerQuantity: quantity,
  };
  return { quantity, price: p, fair, limit, coin };
}

export type Trade = {
  /** A long, or the close of a short. */
  readonly buys: boolean;
  /** Size units. */
  readonly quantity: bigint;
  /** Only closes, and is never cut by a limit of the vault. */
  readonly reduce?: boolean;
  /** The worst price. */
  readonly limit?: bigint;
  /** Money that goes from the wallet into the portfolio in the same transaction. */
  readonly deposit?: bigint;
};

export type TradeQuote = {
  /** What is filled. Less than asked for if `limit` is not null. */
  readonly quantity: bigint;
  readonly limit: Limit | null;
  readonly price: bigint;
  /** What the spread costs the user. */
  readonly spread: bigint;
  /**
   * How far the price is from the one of the curve. Large after a sudden fall or rise: the vault trades at Core's price if that is
   * worse for the user, and Core's price follows the curve in steps. Then the position begins with a loss.
   */
  readonly impactBps: bigint;
  /** The coin and the user's portfolio after the trade. */
  readonly state: CoinState;
  readonly account: Account;
};

/** The state in which op 23 meets a coin and a portfolio: after the deposit, a `tend`, and a refresh if there are others. */
function readied(before: CoinState, user: Account, deposit: bigint): { state: CoinState; account: Account } {
  const state = tended(before, false).state;
  need(state.market !== null && state.maker !== null, MARKET);
  const id = state.market.marketId;
  const portfolio = deposit > 0n ? withDeposit(user.portfolio, deposit) : user.portfolio;
  const account = { portfolio, markets: new Map(user.markets).set(id, state.market) };
  if (portfolio.positions.every((p) => p.marketId === id)) return { state, account };
  const fresh = refresh(account.portfolio, account.markets);
  return { state: { ...state, market: marketOf(fresh.markets, id) }, account: fresh };
}

function filled(state: CoinState, user: Account, t: Trade): TradeQuote {
  const { market, maker, slot } = state;
  need(market !== null && maker !== null, MARKET);
  const { buys, quantity, reduce = false, limit = buys ? MAX_PRICE : 1n } = t;
  const sides = { taker: user.portfolio, maker, markets: user.markets, market: state.coin.market, marketId: market.marketId, slot };
  const done = trade(sides, { buys, reduce, limit }, () => matched(state, market, buys, quantity, reduce));
  const f = done.filled;
  return {
    quantity: f.quantity,
    limit: f.limit,
    price: f.price,
    spread: value(f.quantity, f.price > f.fair ? f.price - f.fair : f.fair - f.price),
    impactBps: impactOf(priceOf(state.coin), f.price),
    state: { ...state, coin: f.coin, market: marketOf(done.markets, market.marketId), maker: done.maker },
    account: { portfolio: done.taker, markets: done.markets },
  };
}

/** Core's op 23 alone, on a state that a `tend` has prepared. */
export function quoteFill(state: CoinState, user: Account, t: Trade): TradeQuote | Refused {
  return attempt(() => filled(state, user, t));
}

/** A trade as `actions.trade` sends it: deposit, tend, refresh if the user has other positions, op 23. */
export function quoteTrade(state: CoinState, user: Account, t: Trade): TradeQuote | Refused {
  return attempt(() => {
    const ready = readied(state, user, t.deposit ?? 0n);
    return filled(ready.state, ready.account, t);
  });
}

/** The largest n from 0 to `most` for which `works`, if it works for all smaller ones. */
function largest(most: bigint, works: (n: bigint) => boolean): bigint {
  let [good, bad] = [0n, most + 1n];
  while (bad - good > 1n) {
    const middle = (good + bad) / 2n;
    if (works(middle)) good = middle;
    else bad = middle;
  }
  return good;
}

/** `"margin"`: Core refuses a larger one, for want of money or because its price is too far from the mark (130). */
export type Largest = { readonly quantity: bigint; readonly limit: Limit | "margin" };

/** The largest long (`buys`) or short that this user can open with this deposit. */
export function largestTrade(state: CoinState, user: Account, buys: boolean, deposit = 0n): Largest | Refused {
  return attempt(() => {
    const ready = readied(state, user, deposit);
    const most = roomAfterTend(ready.state, buys);
    const works = (quantity: bigint) => !("error" in attempt(() => filled(ready.state, ready.account, { buys, quantity })));
    const quantity = largest(most.quantity, works);
    return quantity === most.quantity ? most : { quantity, limit: "margin" };
  });
}

/**
 * The most coins that the vault can pay for in one sale, if need be with its money brought back before. It is less than what people
 * hold only if nearly all of them sell while longs and shorts are open.
 */
export function largestSale(state: CoinState): bigint {
  const brought = bringBack(state);
  return max(largestNow(state), "error" in brought ? 0n : largestNow(brought.state));
}

/**
 * A larger sale does not always pay more, because `extra` grows with it. So this goes down from everything that people hold, and never
 * past an amount that works: a smaller sale has no higher costs and brings no more than a larger one.
 */
function largestNow({ coin: c, cash }: CoinState): bigint {
  let amount = othersOf(c);
  while (amount > 0n) {
    const gross = grossOf(c, amount);
    const fee = feeOf(c, gross);
    const extra = extraOf(c, amount);
    if (gross <= fee + extra) amount = largest(amount - 1n, (n) => extraOf(c, n) < gross - fee);
    else if (gross - fee - extra > cash) amount = largest(amount - 1n, (n) => grossOf(c, n) <= cash + fee + extra);
    else break;
  }
  return amount;
}

/** The least deposit with which Core lets this trade through. */
export function depositFor(state: CoinState, user: Account, t: Trade): bigint | Refused {
  return attempt(() => {
    const works = (deposit: bigint) => !("error" in quoteTrade(state, user, { ...t, deposit }));
    const most = 2n * value(t.quantity, MAX_PRICE);
    const enough = quoteTrade(state, user, { ...t, deposit: most });
    if ("error" in enough) throw new Refusal(enough.error);
    return works(0n) ? 0n : most - largest(most, (less) => works(most - less));
  });
}

/** The portfolio of a user who has none yet. */
export function emptyPortfolio(dex: PublicKey, owner: PublicKey): Portfolio {
  const nothing = { capital: 0n, totalLockedMm: 0n, totalMm: 0n, totalIm: 0n, positions: [] };
  return { bankrupt: 0, dex, owner, matcherCtx: NOBODY, ...nothing };
}

/** Size units that this much money is worth. */
export const sizeOf = (money: bigint, p: bigint) => (p === 0n ? 0n : (money * CONTRACT) / p);

/** The worst price that a user accepts, for Core's `limit`. */
export function worstPrice(p: bigint, buys: boolean, slippageBps: bigint): bigint {
  return buys ? min(MAX_PRICE, up(p * (BPS + slippageBps), BPS)) : max(1n, (p * under(BPS, slippageBps)) / BPS);
}

// the money of a user

/** All money, and all gains and losses at the prices of Core. Below 0 if the portfolio is broke. */
export function equityOf({ portfolio, markets }: Account): bigint {
  const results = portfolio.positions.map((p) => p.posPnl + resultOf(p, marketOf(markets, p.marketId)));
  return results.reduce((a, b) => a + b, portfolio.capital + portfolio.totalLockedMm);
}

export type Margins = { readonly initial: bigint; readonly maintenance: bigint };

/** What Core asks for all positions together at its prices: to open more, and to keep them. */
export function marginsOf({ portfolio, markets }: Account): Margins {
  let [initial, maintenance] = [0n, 0n];
  for (const p of portfolio.positions) {
    const m = marketOf(markets, p.marketId);
    initial += marginOf(p, m, m.imBps);
    maintenance += marginOf(p, m, m.mmBps);
  }
  return { initial, maintenance };
}

/** What can be withdrawn after a refresh. Refused if a position is broke. */
export function withdrawableOf({ portfolio, markets }: Account): bigint | Refused {
  return attempt(() => withdrawable(refresh(portfolio, markets).portfolio));
}

/** The position in a market: size units above 0 for a long, below 0 for a short. */
export function sizeIn({ portfolio, markets }: Account, marketId: bigint): bigint {
  const p = positionIn(portfolio, marketId);
  return p ? signed(p, marketOf(markets, marketId)) : 0n;
}

/** Whether anybody may take over the position in this market. True as well if it is broke. */
export function isTakeable(account: Account, marketId: bigint): boolean {
  const fresh = attempt(() => refresh(account.portfolio, account.markets));
  if ("error" in fresh) return true;
  const p = positionIn(fresh.portfolio, marketId);
  const active = fresh.portfolio.positions.filter((q) => marketOf(fresh.markets, q.marketId).status === ACTIVE);
  const gains = active.reduce((all, q) => all + q.posPnl, 0n);
  return p !== undefined && p.side !== FLAT && isShort(fresh.portfolio, p, gains);
}

/** The first price of Core at which the position can be taken over, while other prices stand still. null: never. */
export function liquidationPrice({ portfolio, markets }: Account, marketId: bigint): bigint | null {
  const p = positionIn(portfolio, marketId);
  if (!p || p.side === FLAT) return null;
  const m = marketOf(markets, marketId);
  const dies = (at: bigint) => {
    const moved = new Map(markets).set(marketId, withPrice(m, at, m.lastOracleSlot));
    return isTakeable({ portfolio, markets: moved }, marketId);
  };
  if (dies(m.markPrice)) return m.markPrice;
  if (p.side === LONG) return dies(1n) ? 1n + largest(m.markPrice - 2n, (above) => dies(1n + above)) : null;
  return dies(MAX_PRICE) ? MAX_PRICE - largest(MAX_PRICE - m.markPrice - 1n, (below) => dies(MAX_PRICE - below)) : null;
}

/** What a position has gained since `entry`, below 0 for a loss. `size` as from `sizeIn`. */
export const gainOf = (size: bigint, entry: bigint, p: bigint) => (size * (p - entry)) / CONTRACT;
