/**
 * What Percolator Core computes (revision 180dce3e), in exact integers: a portfolio after a refresh, a trade, a takeover, and the
 * end of a market.
 *
 * Every function takes records and returns new ones, or throws the `Refusal` that the program would answer with. Our markets have
 * no trading fee, no funding and lend no cross-margin buffer, so these parts of Core are not here.
 */
import { ACTIVE, FLAT, LONG, type Market, type Portfolio, type Position, RESOLVED, SHORT, WIND_DOWN } from "./layout.ts";

/** The number of a program's own error, or the name of one that Solana has built in. */
export type ErrorCode = number | string;

export class Refusal extends Error {
  readonly code: ErrorCode;
  constructor(code: ErrorCode) {
    super(`refused with ${code}`);
    this.code = code;
  }
}

export function need(ok: boolean, code: ErrorCode): asserts ok {
  if (!ok) throw new Refusal(code);
}

/** The errors of Core that this file gives. */
const STATUS = 101;
const PARAMS = 103;
const ORACLE_STALE = 106;
const MARGIN = 107;
const FUNDS = 108;
const OTHER_MARKET = 110;
const OI_LIMIT = 114;
const HEALTHY = 116;
const HAS_CONTRACTS = 118;
const NOT_EMPTY = 119;
const SIDE = 121;
const STALE_LEG = 122;
const NO_LEG = 125;
const BAND = 130;
const STALE_ACCOUNT = "InvalidAccountData";
export const OVERFLOW = "ArithmeticOverflow";

export const BPS = 10_000n;
/** Size units in one contract. */
export const CONTRACT = 1_000_000n;
/** Units of an index for one contract and one unit of money. */
const INDEX = CONTRACT * 10_000n;
const MAX_UNITS = 10n ** 16n;
const MAX_NOTIONAL = 10n ** 17n;
const PLACES = 8;

export const min = (a: bigint, ...rest: bigint[]) => rest.reduce((x, y) => (y < x ? y : x), a);
export const max = (a: bigint, ...rest: bigint[]) => rest.reduce((x, y) => (y > x ? y : x), a);
/** a -. b of SPEC: a - b, and 0 instead of less. */
export const under = (a: bigint, b: bigint) => (a > b ? a - b : 0n);
/** a / b rounded up, for a not below 0. */
export const up = (a: bigint, b: bigint) => (a + b - 1n) / b;
const floor = (a: bigint, b: bigint) => (a < 0n ? -up(-a, b) : a / b);
const sum = (list: readonly bigint[]) => list.reduce((a, b) => a + b, 0n);

/** The markets of a portfolio, by their number. */
export type Markets = ReadonlyMap<bigint, Market>;

export function marketOf(markets: Markets, marketId: bigint): Market {
  const m = markets.get(marketId);
  if (!m) throw new Error(`market ${marketId} was not read`);
  return m;
}

const withMarket = (markets: Markets, m: Market): Markets => new Map(markets).set(m.marketId, m);

// positions

/** One side of a market. After a closing it can have more units than contracts: then it is cut. */
type Half = { readonly contracts: bigint; readonly units: bigint; readonly index: bigint };

export function half(m: Market, side: number): Half {
  return side === LONG
    ? { contracts: m.oiLong, units: m.rawBasisLong, index: m.kLong }
    : { contracts: m.oiShort, units: m.rawBasisShort, index: m.kShort };
}

const isCut = (h: Half) => h.units > h.contracts;
const isOpen = (p: Position | undefined): p is Position => p !== undefined && p.side !== FLAT;
export const isYoung = (m: Market, slot: bigint) => m.markPrice !== 0n && slot <= m.lastOracleSlot + m.maxStaleness;
export const positionIn = (p: Portfolio, marketId: bigint) => p.positions.find((q) => q.marketId === marketId);

/** What size units are worth, rounded up. */
export const value = (contracts: bigint, mark: bigint) => up(contracts * mark, CONTRACT);

/** What can be closed of a position. */
export function contractsOf(p: Position | undefined, m: Market): bigint {
  if (!isOpen(p)) return 0n;
  const h = half(m, p.side);
  return isCut(h) ? (p.rawBasis * h.contracts) / h.units : p.rawBasis;
}

/** The same, above 0 for a long and below 0 for a short. */
export const signed = (p: Position | undefined, m: Market) => (p?.side === SHORT ? -contractsOf(p, m) : contractsOf(p, m));

/** Contracts rounded up, as margins count them. */
function heldUp(p: Position, m: Market): bigint {
  const h = half(m, p.side);
  return isCut(h) ? up(p.rawBasis * h.contracts, h.units) : p.rawBasis;
}

/** The margin of a position at the market's price. `bps`: the market's mmBps or imBps. */
export function marginOf(p: Position, m: Market, bps: bigint): bigint {
  if (!isOpen(p)) return 0n;
  const held = heldUp(p, m);
  const cushion = isCut(half(m, p.side)) ? up(held, 2n * CONTRACT) : 0n;
  return max(up(value(held, m.markPrice) * bps, BPS) + cushion, m.minMm);
}

/** What the price did to a position since it was settled last. */
export function resultOf(p: Position, m: Market): bigint {
  return isOpen(p) ? floor(p.rawBasis * (half(m, p.side).index - p.entryK), INDEX) : 0n;
}

// settling

/** The result since the last settling. A loss uses up the unpaid gain, then the lock. The rest of it is a debt. */
function book(p: Position, m: Market): { p: Position; m: Market; debt: bigint } {
  const total = p.posPnl + resultOf(p, m);
  const gain = max(total, 0n);
  const loss = max(-total, 0n);
  const paid = min(loss, p.lockedMm);
  return {
    p: { ...p, entryK: p.side === FLAT ? p.entryK : half(m, p.side).index, posPnl: gain, lockedMm: p.lockedMm - paid },
    m: { ...m, totalPosPnl: m.totalPosPnl - p.posPnl + gain, realizedPool: m.realizedPool + paid },
    debt: loss - paid,
  };
}

/** What a refresh pays of a booked gain. */
function payable(m: Market, gain: bigint): bigint {
  if (m.status !== ACTIVE) return 0n;
  return m.totalPosPnl <= m.realizedPool ? gain : under(m.realizedPool, m.totalPosPnl - gain);
}

/** What an unpaid gain counts for the initial margin. */
function credit(m: Market, gain: bigint): bigint {
  if (m.status !== ACTIVE || m.totalPosPnl === 0n) return 0n;
  return (gain * min(m.realizedPool, m.totalPosPnl)) / m.totalPosPnl;
}

/** The portfolio with this free money and these positions. A place with nothing in it is free again. */
function stored(folio: Portfolio, capital: bigint, all: readonly Position[], bankrupt = folio.bankrupt): Portfolio {
  const positions = all.filter((p) => p.rawBasis || p.posPnl || p.lockedMm).sort((a, b) => a.place - b.place);
  return {
    ...folio,
    bankrupt,
    capital,
    positions,
    totalLockedMm: sum(positions.map((p) => p.lockedMm)),
    totalMm: sum(positions.map((p) => p.cachedMm)),
    totalIm: sum(positions.map((p) => p.cachedIm)),
  };
}

type Settled = { free: bigint; markets: Markets; positions: { p: Position; debt: bigint }[] };

/** Every position against its own lock, older markets first. `free` is all money that is not locked afterwards. */
function settle(folio: Portfolio, markets: Markets): Settled {
  let free = folio.capital;
  const positions: Settled["positions"] = [];
  for (const place of [...folio.positions].sort((a, b) => (a.marketId < b.marketId ? -1 : 1))) {
    const { p, m, debt } = book(place, marketOf(markets, place.marketId));
    const cachedMm = marginOf(p, m, m.mmBps);
    const paid = payable(m, p.posPnl);
    free += under(p.lockedMm, cachedMm) + paid;
    markets = withMarket(markets, { ...m, totalPosPnl: m.totalPosPnl - paid, realizedPool: m.realizedPool - paid });
    const lockedMm = min(p.lockedMm, cachedMm);
    positions.push({ p: { ...p, posPnl: p.posPnl - paid, lockedMm, cachedMm, cachedIm: marginOf(p, m, m.imBps) }, debt });
  }
  return { free, markets, positions };
}

function collect(markets: Markets, marketId: bigint, money: bigint): Markets {
  const m = marketOf(markets, marketId);
  return withMarket(markets, { ...m, realizedPool: m.realizedPool + money });
}

export type Account = { readonly portfolio: Portfolio; readonly markets: Markets };

/** Op 10. Refused with 107 if a position is broke. */
export function refresh(folio: Portfolio, before: Markets): Account {
  const { free, markets: settled, positions } = settle(folio, before);
  let markets = settled;
  let spare = free - sum(positions.map((x) => x.debt));
  need(spare >= 0n, MARGIN);
  const filled = positions.map(({ p, debt }) => {
    markets = collect(markets, p.marketId, debt);
    const more = min(spare, p.cachedMm - p.lockedMm);
    spare -= more;
    return { ...p, lockedMm: p.lockedMm + more };
  });
  return { portfolio: stored(folio, spare, filled), markets };
}

/** Whether the lock of a position is less than the fee of a takeover and than one step of the price. */
function isThin(p: Position, m: Market, slot: bigint): boolean {
  if (!isOpen(p) || p.posPnl > 0n || m.status !== ACTIVE || !isYoung(m, slot)) return false;
  return p.lockedMm === 0n || p.lockedMm < (((heldUp(p, m) * m.markPrice) / CONTRACT) * min(m.liqFeeBps, m.maxMoveBps)) / BPS;
}

/** Closes a position without a trade. The buffer pays its debt, the other side loses as many contracts. Null: it stays. */
function closed(p: Position, m: Market, debt: bigint, slot: bigint): Market | null {
  need(m.status === WIND_DOWN || isYoung(m, slot), ORACLE_STALE);
  const buffer = m.bankruptcyBuffer + p.lockedMm;
  const fromBuffer = min(debt, buffer);
  const active = m.status === ACTIVE && buffer > fromBuffer;
  if (debt === 0n && !active) return null;
  const other = half(m, p.side === LONG ? SHORT : LONG);
  const own = half(m, p.side);
  const units = own.units - p.rawBasis;
  let left = own.contracts - contractsOf(p, m);
  if (active && left * 1000n < max(units, other.units)) left = 0n;
  const others = active ? left : other.contracts;
  const sides =
    p.side === LONG
      ? { oiLong: left, rawBasisLong: units, oiShort: others }
      : { oiShort: left, rawBasisShort: units, oiLong: others };
  return {
    ...m,
    bankruptcyBuffer: buffer - fromBuffer,
    realizedPool: m.realizedPool + fromBuffer,
    activeLegs: m.activeLegs - 1n,
    status: active ? ACTIVE : WIND_DOWN,
    windDownSlot: active || m.status !== ACTIVE ? m.windDownSlot : slot,
    ...sides,
  };
}

/** Op 12: a refresh that closes what is broke. Refused with 116 while money is left. */
export function liquidate(folio: Portfolio, before: Markets, slot: bigint): Account {
  const { free, markets: settled, positions } = settle(folio, before);
  need(free <= sum(positions.map((x) => x.debt)), HEALTHY);
  let markets = settled;
  let money = free;
  const kept: Position[] = [];
  for (const { p, debt } of positions) {
    const paid = min(money, debt);
    money -= paid;
    markets = collect(markets, p.marketId, paid);
    const m = marketOf(markets, p.marketId);
    const after = debt > paid || isThin(p, m, slot) ? closed(p, m, debt - paid, slot) : null;
    if (after) markets = withMarket(markets, after);
    else kept.push(p);
  }
  return { portfolio: stored(folio, 0n, kept, kept.length < positions.length ? 1 : folio.bankrupt), markets };
}

/** Whether a refresh would change this position, as the trades and takeovers of Core ask it. */
function isFresh(folio: Portfolio, p: Position, m: Market): boolean {
  return (
    (!isOpen(p) || p.entryK === half(m, p.side).index) &&
    p.cachedMm === marginOf(p, m, m.mmBps) &&
    p.cachedIm === marginOf(p, m, m.imBps) &&
    (p.lockedMm === p.cachedMm || (p.lockedMm < p.cachedMm && folio.capital === 0n))
  );
}

/** Whether a trade in `marketId` needs a refresh of the taker first: Core wants him up to date in all other markets. */
export function needsRefresh(folio: Portfolio, markets: Markets, marketId: bigint): boolean {
  return folio.positions.some((p) => p.marketId !== marketId && !isFresh(folio, p, marketOf(markets, p.marketId)));
}

// trades

/** What a fill does to the free money of one trader. `opens`: he needs the initial margin. */
type Tally = { debt: bigint; freed: bigint; gets: bigint; pays: bigint; opens: boolean };

/** One trader with `had` units, worth `held` contracts, takes contracts off a side, the other one adds some. */
function moved(h: Half, had: bigint, held: bigint, removes: bigint, adds: bigint): { half: Half; taken: bigint; added: bigint } {
  const even = h.units === h.contracts;
  need(even || (adds === 0n && removes === held) || h.contracts > 0n, OVERFLOW);
  const added = adds === 0n || even ? adds : (adds * h.units) / h.contracts;
  const taken = removes === held ? had : up(removes * h.units, h.contracts);
  const units = h.units - taken + added;
  need(units <= MAX_UNITS, OI_LIMIT);
  return { half: { contracts: h.contracts - removes + adds, units, index: h.index }, taken, added };
}

type Filled = { market: Market; buyer: Position; seller: Position; buyerTally: Tally; sellerTally: Tally };

/** `a` buys `size` from `b`. First both close, then one hands his position to the other, then both open. */
function fill(m: Market, a: Position, b: Position, size: bigint, price: bigint): Filled {
  const before = [a, b];
  const locks = [a.lockedMm, b.lockedMm] as const;
  const short = a.side === SHORT ? contractsOf(a, m) : 0n;
  const long = b.side === LONG ? contractsOf(b, m) : 0n;
  const closes = min(size, short, long);
  const over = min(size - closes, max(short, long) - closes);
  const opens = size - closes - over;
  const [toBuyer, toSeller] = closes < long ? [over, 0n] : [0n, over];
  const gap = price > m.markPrice ? price - m.markPrice : m.markPrice - price;
  const near = gap <= (m.markPrice * (m.imBps - m.mmBps)) / BPS;
  need(closes === size || near, BAND);
  need(opens === 0n || m.status === ACTIVE, STATUS);

  // both losses are booked, then both gains are paid, or none
  const bookedA = book(a, m);
  const bookedB = book(b, { ...bookedA.m, realizedPool: bookedA.m.realizedPool + bookedA.debt });
  [a, b, m] = [bookedA.p, bookedB.p, { ...bookedB.m, realizedPool: bookedB.m.realizedPool + bookedB.debt }];
  let [moneyA, moneyB] = [a.lockedMm, b.lockedMm];
  if (m.status === ACTIVE && m.totalPosPnl <= m.realizedPool) {
    const paid = a.posPnl + b.posPnl;
    moneyA += a.posPnl;
    moneyB += b.posPnl;
    m = { ...m, totalPosPnl: m.totalPosPnl - paid, realizedPool: m.realizedPool - paid };
    a = { ...a, posPnl: 0n };
    b = { ...b, posPnl: 0n };
  }

  const longs = moved(half(m, LONG), b.side === LONG ? b.rawBasis : 0n, long, closes + toBuyer, opens + toBuyer);
  const shorts = moved(half(m, SHORT), a.side === SHORT ? a.rawBasis : 0n, short, closes + toSeller, opens + toSeller);
  const largest = max(longs.half.contracts, shorts.half.contracts);
  need(opens === 0n || (largest <= m.maxOi && value(largest, m.markPrice) <= MAX_NOTIONAL), OI_LIMIT);
  const unitsOf = (p: Position) => (p.side === LONG ? p.rawBasis : -p.rawBasis);
  const unitsA = unitsOf(a) + longs.added + shorts.taken;
  const unitsB = unitsOf(b) - longs.taken - shorts.added;
  const legs = [unitsA, unitsB].filter((units) => units !== 0n).length - before.filter(isOpen).length;
  const market: Market = {
    ...m,
    oiLong: longs.half.contracts,
    rawBasisLong: longs.half.units,
    oiShort: shorts.half.contracts,
    rawBasisShort: shorts.half.units,
    activeLegs: m.activeLegs + BigInt(legs),
  };

  const placed = (p: Position, units: bigint, lock: bigint, money: bigint) => {
    const side = units > 0n ? LONG : units < 0n ? SHORT : FLAT;
    const rawBasis = units < 0n ? -units : units;
    const next: Position = { ...p, side, rawBasis, entryK: side === FLAT ? 0n : half(market, side).index };
    const cachedMm = marginOf(next, market, market.mmBps);
    const lockedMm = min(lock, money, cachedMm);
    return { p: { ...next, cachedMm, cachedIm: marginOf(next, market, market.imBps), lockedMm }, freed: money - lockedMm };
  };
  const buyer = placed(a, unitsA, locks[0], moneyA);
  const seller = placed(b, unitsB, locks[1], moneyB);
  const difference = up(size * gap, CONTRACT);
  const [aPays, bPays] = price >= market.markPrice ? [difference, 0n] : [0n, difference];
  const tally = (debt: bigint, freed: bigint, gets: bigint, pays: bigint, more: bigint): Tally => {
    return { debt, freed, gets, pays, opens: more > 0n || (!near && pays > gets) };
  };
  return {
    market,
    buyer: buyer.p,
    seller: seller.p,
    buyerTally: tally(bookedA.debt, buyer.freed, bPays, aPays, opens + toBuyer),
    sellerTally: tally(bookedB.debt, seller.freed, aPays, bPays, opens + toSeller),
  };
}

/** The portfolio after its part of a fill. The lock of the traded position is filled from the free money. */
function afterFill(folio: Portfolio, p: Position, t: Tally): Portfolio {
  need(folio.capital >= t.debt, MARGIN);
  const free = folio.capital - t.debt + t.freed + t.gets;
  need(free >= t.pays, FUNDS);
  const more = min(p.cachedMm - p.lockedMm, free - t.pays);
  const others = folio.positions.filter((q) => q.place !== p.place);
  return stored(folio, free - t.pays - more, [...others, { ...p, lockedMm: p.lockedMm + more }]);
}

/** The position in this market, or a new one in the first free place. */
function seatIn(folio: Portfolio, m: Market, market: Position["market"]): Position {
  const held = positionIn(folio, m.marketId);
  if (held) return held;
  const place = Array.from({ length: PLACES }, (_, n) => n).find((n) => folio.positions.every((p) => p.place !== n));
  need(place !== undefined, "InvalidArgument");
  const nothing = { rawBasis: 0n, entryK: 0n, posPnl: 0n, cachedMm: 0n, cachedIm: 0n, lockedMm: 0n };
  return { place, side: FLAT, marketId: m.marketId, market, ...nothing };
}

function checkMargin(folio: Portfolio, t: Tally, credits: bigint, old: boolean): void {
  if (t.opens || t.gets < t.pays) {
    need(!old, ORACLE_STALE);
    need(folio.totalLockedMm === folio.totalMm, MARGIN);
  }
  need(!t.opens || under(folio.totalIm, folio.capital + folio.totalLockedMm) <= credits, MARGIN);
}

export type Sides = {
  readonly taker: Portfolio;
  readonly maker: Portfolio;
  readonly markets: Markets;
  readonly marketId: bigint;
  /** The address of the market, for a first position. */
  readonly market: Position["market"];
  readonly slot: bigint;
};

/** Op 23 with one order. `matcher` answers what is filled, and at which price. */
export function trade<T extends { quantity: bigint; price: bigint }>(
  t: Sides,
  order: { buys: boolean; reduce: boolean; limit: bigint },
  matcher: () => T,
): { taker: Portfolio; maker: Portfolio; markets: Markets; filled: T } {
  const m = marketOf(t.markets, t.marketId);
  for (const p of t.maker.positions) need(isFresh(t.maker, p, marketOf(t.markets, p.marketId)), STALE_ACCOUNT);
  need(!needsRefresh(t.taker, t.markets, t.marketId), STALE_ACCOUNT);
  const filled = matcher();
  need(order.buys ? filled.price <= order.limit : filled.price >= order.limit, "InvalidArgument");
  const others = t.taker.positions.filter((p) => p.marketId !== t.marketId);
  const old = others.some((p) => {
    const other = marketOf(t.markets, p.marketId);
    return isOpen(p) && other.status === ACTIVE && !isYoung(other, t.slot);
  });
  const mine = seatIn(t.taker, m, t.market);
  const vaults = seatIn(t.maker, m, t.market);
  const against = mine.side === (order.buys ? SHORT : LONG) ? contractsOf(mine, m) : 0n;
  need(!order.reduce || filled.quantity <= against, "InvalidArgument");
  const [buyer, seller] = order.buys ? [mine, vaults] : [vaults, mine];
  const done = fill(m, buyer, seller, filled.quantity, filled.price);
  const [p, pTally, q, qTally] = order.buys
    ? [done.buyer, done.buyerTally, done.seller, done.sellerTally]
    : [done.seller, done.sellerTally, done.buyer, done.buyerTally];
  const markets = withMarket(t.markets, done.market);
  const taker = afterFill(t.taker, p, pTally);
  const maker = afterFill(t.maker, q, qTally);
  const credits = sum(others.map((x) => credit(marketOf(markets, x.marketId), x.posPnl)));
  checkMargin(taker, pTally, credits + credit(done.market, p.posPnl), old);
  checkMargin(maker, qTally, credit(done.market, q.posPnl), false);
  return { taker, maker, markets, filled };
}

// takeovers

/** The smallest piece of a short position that op 15 takes, and the piece that fills its lock again. */
function takeable(p: Position, m: Market): { smallest: bigint; needed: bigint } {
  const rounding = 6n + (isCut(half(m, p.side)) ? 2n * (m.markPrice / CONTRACT) : 0n);
  const part = (money: bigint, bps: bigint) => up(up(money * BPS, bps) * CONTRACT, m.markPrice);
  const net = m.mmBps - m.liqFeeBps;
  const held = contractsOf(p, m);
  const smallest = max(1n, part(m.minMm, m.mmBps), part(rounding, net));
  const enough = max(smallest, part(rounding + p.cachedMm - p.lockedMm, net));
  return { smallest, needed: held - enough <= smallest ? held : enough };
}

/** Whether anybody may take over this position of a refreshed portfolio. `gains`: its unpaid gains in active markets. */
export function isShort(folio: Portfolio, p: Position, gains: bigint): boolean {
  if (p.lockedMm >= p.cachedMm) return false;
  if (folio.capital + folio.totalLockedMm + gains < folio.totalMm) return true;
  return folio.capital + p.lockedMm + p.posPnl < (p.cachedMm * 3n) / 5n;
}

export type TakenOver = {
  readonly loser: Portfolio;
  readonly taker: Portfolio;
  readonly markets: Markets;
  readonly quantity: bigint;
};

/** Op 15 for `asked` contracts, or for as many as are needed. Both portfolios must be refreshed. */
export function takeover(
  loser: Portfolio,
  taker: Portfolio,
  markets: Markets,
  { marketId, asked, slot }: { marketId: bigint; asked: bigint; slot: bigint },
): TakenOver {
  let gains = 0n;
  let credits = 0n;
  for (const id of new Set([...loser.positions, ...taker.positions].map((p) => p.marketId))) {
    const m = marketOf(markets, id);
    const [x, y] = [positionIn(loser, id), positionIn(taker, id)];
    for (const [folio, p] of [[taker, y], [loser, x]] as const) need(!p || isFresh(folio, p, m), STALE_ACCOUNT);
    for (const p of [x, y]) need(!p || payable(m, p.posPnl) === 0n, STALE_ACCOUNT);
    need(m.status !== ACTIVE || isYoung(m, slot) || !isOpen(y), ORACLE_STALE);
    if (x && m.status === ACTIVE && isYoung(m, slot)) gains += x.posPnl;
    if (y && id !== marketId) credits += credit(m, y.posPnl);
  }
  const m = marketOf(markets, marketId);
  const x = positionIn(loser, marketId);
  need(m.status === ACTIVE, STALE_ACCOUNT);
  need(isYoung(m, slot), ORACLE_STALE);
  need(isOpen(x) && isShort(loser, x, gains), HEALTHY);
  const y = seatIn(taker, m, x.market);
  const held = contractsOf(x, m);
  need(held > 0n && (!isOpen(y) || y.side === x.side), PARAMS);
  const { smallest, needed } = takeable(x, m);
  const quantity = min(asked, needed);
  need(quantity === needed || (smallest <= quantity && smallest <= (held - quantity) / 2n), PARAMS);
  const own = half(m, x.side);
  const units = quantity === held ? x.rawBasis : up(quantity * own.units, own.contracts);
  const fee = min((((quantity * m.markPrice) / CONTRACT) * m.liqFeeBps) / BPS, (x.lockedMm * units) / x.rawBasis);
  const paying = { ...x, lockedMm: x.lockedMm - fee };
  const done = x.side === LONG ? fill(m, y, paying, quantity, m.markPrice) : fill(m, paying, y, quantity, m.markPrice);
  const [p, pTally, q, qTally] =
    x.side === LONG
      ? [done.seller, done.sellerTally, done.buyer, done.buyerTally]
      : [done.buyer, done.buyerTally, done.seller, done.sellerTally];
  const left = afterFill(loser, p, pTally);
  const after = afterFill(taker, q, { ...qTally, gets: qTally.gets + fee });
  need(after.totalLockedMm === after.totalMm, MARGIN);
  need(under(after.totalIm, after.capital + after.totalLockedMm) <= credits + credit(done.market, q.posPnl), MARGIN);
  return { loser: left, taker: after, markets: withMarket(markets, done.market), quantity };
}

// prices, money

/** Nobody holds a contract or a unit. Then a market takes any price. */
export const isEmpty = (m: Market) => !(m.oiLong || m.oiShort || m.rawBasisLong || m.rawBasisShort);

/** Op 4: the market after a new price. */
export function withPrice(m: Market, price: bigint, slot: bigint): Market {
  const gain = (price - m.markPrice) * 10_000n;
  const index = (h: Half, rest: bigint, step: bigint): [bigint, bigint] => {
    const units = max(1n, h.units);
    const shared = isCut(h) ? h.contracts : units;
    const total = units * h.index + min(rest, units - 1n) + step * shared;
    return [total / units, total % units];
  };
  const [kLong, remLong] = index(half(m, LONG), m.remLong, gain);
  const [kShort, remShort] = index(half(m, SHORT), m.remShort, -gain);
  return { ...m, markPrice: price, lastOracleSlot: slot, kLong, remLong, kShort, remShort };
}

/** Op 6. */
export function withDeposit(folio: Portfolio, amount: bigint): Portfolio {
  need(amount > 0n, PARAMS);
  return { ...folio, capital: folio.capital + amount, bankrupt: 0 };
}

/** What op 7 pays out at most, once the portfolio is refreshed. */
export const withdrawable = (folio: Portfolio) => max(0n, min(folio.capital, folio.capital + folio.totalLockedMm - folio.totalIm));

/** Op 7, for a portfolio that is refreshed. */
export function withWithdrawal(folio: Portfolio, amount: bigint): Portfolio {
  need(amount > 0n, PARAMS);
  need(folio.positions.every((p) => p.lockedMm >= p.cachedMm), MARGIN);
  need(amount <= folio.capital, FUNDS);
  need(folio.capital + folio.totalLockedMm - amount >= folio.totalIm, MARGIN);
  return { ...folio, capital: folio.capital - amount, bankrupt: 0 };
}

/** Op 13: a settled position in a market that ends, or one without a contract. */
export function clearDeadLeg(folio: Portfolio, m: Market): { portfolio: Portfolio; market: Market } {
  need(m.status !== RESOLVED, STATUS);
  const p = positionIn(folio, m.marketId);
  need(p !== undefined, NO_LEG);
  need(isOpen(p), SIDE);
  const own = half(m, p.side);
  const held = contractsOf(p, m);
  need(p.entryK === own.index, STALE_LEG);
  need(m.status === WIND_DOWN || held === 0n, HAS_CONTRACTS);
  const flat: Position = { ...p, side: FLAT, rawBasis: 0n, cachedMm: 0n, cachedIm: 0n, lockedMm: 0n };
  const others = folio.positions.filter((q) => q.place !== p.place);
  const [contracts, units] = [own.contracts - held, own.units - p.rawBasis];
  const side = p.side === LONG ? { oiLong: contracts, rawBasisLong: units } : { oiShort: contracts, rawBasisShort: units };
  const portfolio = stored(folio, folio.capital + p.lockedMm, [...others, flat]);
  return { portfolio, market: { ...m, ...side, activeLegs: m.activeLegs - 1n } };
}

// the end of a market

/** Once no gain is owed any more, what is left becomes a reward. The bankruptcy buffer has a key, so it stays for `tend`. */
function handedOn(m: Market): Market {
  if (m.totalPosPnl > 0n) return m;
  const rewardAccrued = m.rewardAccrued + m.realizedPool + m.crossMarginBuffer;
  return { ...m, realizedPool: 0n, crossMarginBuffer: 0n, rewardAccrued };
}

/** Op 16: a market in wind-down without positions. From now on it is known which share of every gain can be paid. */
export function resolveMarket(m: Market, slot: bigint): Market {
  need(m.status === WIND_DOWN, STATUS);
  need(isEmpty(m) && m.activeLegs === 0n, NOT_EMPTY);
  need(slot > m.windDownSlot, STATUS);
  const resolvedNum = min(m.realizedPool, m.totalPosPnl);
  return handedOn({ ...m, status: RESOLVED, resolvedNum, resolvedDen: m.totalPosPnl });
}

/** Op 17: pays the share of the gain that waits in this place. */
export function claimResolved(folio: Portfolio, m: Market, place: number): { portfolio: Portfolio; market: Market } {
  need(m.status === RESOLVED, STATUS);
  const p = folio.positions.find((q) => q.place === place);
  need(p !== undefined, NOT_EMPTY);
  need(p.marketId === m.marketId, OTHER_MARKET);
  const pays = (p.posPnl * m.resolvedNum) / m.resolvedDen;
  const others = folio.positions.filter((q) => q.place !== place);
  const market = handedOn({ ...m, realizedPool: m.realizedPool - pays, totalPosPnl: m.totalPosPnl - p.posPnl });
  return { portfolio: stored(folio, folio.capital + pays, others), market };
}
