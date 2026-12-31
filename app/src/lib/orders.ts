import {
  type Account,
  actions,
  type Addresses,
  amountFor,
  attempt,
  type CoinState,
  CONTRACT,
  depositFor,
  type Desk,
  emptyPortfolio,
  type ErrorCode,
  explain,
  gainOf,
  largestSale,
  largestTrade,
  type Limit,
  liquidationPrice,
  NOBODY,
  priceOf,
  quoteBuy,
  quoteSell,
  quoteTrade,
  type Refused,
  room,
  sizeIn,
  sizeOf,
  SU,
  tend,
  value,
  withdrawableOf,
} from "percolean-sdk";
import type { Order, Quote } from "../components/TradePanel.tsx";
import type { CoinName, PositionRow, ReceiptLine, SideRoom } from "../components/types.ts";
import { change, compactCoins, compactDollars, dollars, exact, percent, valueOf } from "./format.ts";

/// What an order would do, in the numbers of the programs, and what has to be sent for it. No component computes money itself.

/// Everything that an order depends on, read at one moment. Without a wallet nothing is in it but the coin.
export interface Table {
  symbol: string;
  state: CoinState;
  /// The user's portfolio with all its markets.
  account: Account;
  /// USDC and coins in the wallet.
  usdc: bigint;
  coins: bigint;
}

const NO_ACCOUNT: Account = { portfolio: emptyPortfolio(NOBODY, NOBODY), markets: new Map() };

export const tableOf = (symbol: string, state: CoinState, desk?: Desk): Table => ({
  symbol,
  state,
  account: desk?.trader.account ?? NO_ACCOUNT,
  usdc: desk?.trader.usdc ?? 0n,
  coins: desk?.coins ?? 0n,
});

/// What has to be sent for an order.
export type Plan =
  | { kind: "buy" | "sell"; amount: bigint; slippageBps: bigint }
  | { kind: "trade"; buys: boolean; quantity: bigint; deposit: bigint; slippageBps: bigint };

export function actionOf(at: Addresses, desk: Desk, plan: Plan): actions.Action | Refused {
  if (plan.kind === "trade") return actions.trade(at, desk, plan);
  return plan.kind === "buy" ? actions.buy(at, desk, plan) : actions.sell(at, desk, plan);
}

export interface Answer extends Quote {
  /// Missing if the order cannot be sent.
  plan?: Plan;
}

const impact = (bps: bigint) => percent(Number(bps) / 10_000, false);
const coinsOf = (size: bigint) => size * SU;

export function answer(desk: Table, order: Order): Answer {
  if (order.action === "buy") return buy(desk, order);
  if (order.action === "sell") return sell(desk, order);
  return open(desk, order);
}

const refused = (order: Order, error: ErrorCode): Answer => ({ order, lines: [], blocked: "Not possible now", note: explain(error) });

// spot

function buy({ state, symbol, usdc }: Table, order: Order): Answer {
  const amount = amountFor(state.coin, order.amount);
  const q = quoteBuy(state, amount);
  if ("error" in q) return amount < 100n ? { order, lines: [], blocked: "Amount too small" } : refused(order, q.error);
  return {
    order,
    lines: [
      { name: "You get", value: `${compactCoins(q.out)} ${symbol}`, title: exact(q.out) },
      { name: "Price impact", value: impact(q.impactBps), tone: q.impactBps > 1_000n ? "warn" : undefined },
      { name: "Fee", value: dollars(q.fee) },
    ],
    note: q.last ? `These are the last coins of the curve, for ${dollars(q.pays)}. After them the coin trades in its pool.` : undefined,
    blocked: order.amount > usdc ? "Not enough USDC" : undefined,
    plan: { kind: "buy", amount, slippageBps: BigInt(order.slippage) },
  };
}

function sell(desk: Table, order: Order): Answer {
  const { state, coins, symbol } = desk;
  let q = quoteSell(state, order.amount);
  if ("error" in q) {
    // The vault's money may be out as collateral. A tend in front of the sale brings it back.
    const back = tend(state, true);
    if (!("error" in back)) q = quoteSell(back.state, order.amount);
  }
  if ("error" in q) {
    if (q.error === 1020) return { order, lines: [], blocked: "Amount too small" };
    if (q.error !== 1022) return refused(order, q.error);
    // Part of the money of the curve backs open longs and shorts.
    const most = largestSale(state);
    if (most === 0n || most >= order.amount) return { order, lines: [], blocked: "Too much for now", note: "The money of the curve backs longs and shorts. Wait until some of them close." };
    const less = sell(desk, { ...order, amount: most });
    return { ...less, note: `Only ${compactCoins(most)} ${symbol} can be sold right now, because longs and shorts are open. This sells that much.` };
  }
  return {
    order,
    lines: [
      { name: "You get", value: dollars(q.paid) },
      { name: "Price impact", value: impact(q.impactBps), tone: q.impactBps > 1_000n ? "warn" : undefined },
      { name: "Fee", value: dollars(q.fee) },
    ],
    blocked: order.amount > coins ? "Not enough coins" : undefined,
    plan: { kind: "sell", amount: order.amount, slippageBps: BigInt(order.slippage) },
  };
}

// longs and shorts

/// Money in the trading balance that no position needs.
export function freeOf(account: Account): bigint {
  const free = withdrawableOf(account);
  return typeof free === "bigint" ? free : 0n;
}

function open(desk: Table, order: Order): Answer {
  const { state, account, usdc } = desk;
  const buys = order.action === "long";
  const many = buys ? "longs" : "shorts";
  const market = state.market;
  if (!market || !state.maker || market.status !== 0) return { order, lines: [], blocked: "Closed for longs and shorts" };
  const held = sizeIn(account, market.marketId);
  if (held !== 0n && held > 0n !== buys) return { order, lines: [], blocked: `Close your ${held > 0n ? "long" : "short"} first` };

  const tended = tend(state);
  if ("error" in tended) return refused(order, tended.error);
  const mark = tended.state.market?.markPrice ?? 0n;
  const most = room(state, buys);
  if ("error" in most) return refused(order, most.error);
  if (most.quantity === 0n) return { order, lines: [], blocked: `No ${many} fit right now`, note: whyFull(most.limit, many) };

  // The size that this margin carries: what the leverage says, or less if Core asks for more after the spread.
  const carried = largestTrade(state, NO_ACCOUNT, buys, (order.amount * 100n) / SPARE);
  if ("error" in carried) return refused(order, carried.error);
  const asked = sizeOf(order.amount * BigInt(order.leverage), mark);
  const quantity = min(asked, carried.quantity);
  if (quantity === 0n) {
    // Money may not be what is missing: right after a jump Core refuses every price of the curve.
    const rich = quoteTrade(state, NO_ACCOUNT, { buys, quantity: max(min(asked, most.quantity), 1n), deposit: PLENTY });
    return "error" in rich ? refused(order, rich.error) : { order, lines: [], blocked: "Amount too small" };
  }
  // More money helps unless the vault has given all it can, or Core refuses the price of a larger one.
  const all = largestTrade(state, NO_ACCOUNT, buys, PLENTY);
  const cut = asked > quantity && !("error" in all) && quantity === all.quantity;
  const margin = cut ? min(order.amount, marginFor(state, buys, quantity, order.leverage, mark)) : order.amount;

  // Free money of the account goes first. What else is open there can ask for more.
  const least = depositFor(state, account, { buys, quantity });
  if (typeof least !== "bigint") return refused(order, least.error);
  const deposit = max(margin - freeOf(account), (least * SPARE) / 100n, 0n);
  const q = quoteTrade(state, account, { buys, quantity, deposit });
  if ("error" in q) return refused(order, q.error);

  const at = liquidationPrice(q.account, market.marketId);
  const cost = value(quantity, q.price > mark ? q.price - mark : mark - q.price);
  const lines: ReceiptLine[] = [
    { name: "Size", value: dollars(value(quantity, mark)), title: `${exact(coinsOf(quantity))} ${desk.symbol}` },
    { name: "Entry", value: compactDollars(valueOf(q.price)) },
    { name: "Liquidation", value: far(mark, at), tone: at === null ? undefined : "warn" },
    { name: "Cost to open", value: dollars(cost), title: `The spread of ${impact(state.coin.spreadBps)} and the price impact` },
  ];
  if (deposit > 0n && deposit < margin) lines.push({ name: "From your wallet", value: dollars(deposit) });
  return {
    order: { ...order, amount: margin },
    lines,
    note: cut ? `Only ${dollars(value(quantity, mark))} of ${many} fit right now. This opens that much with ${dollars(margin)} of margin.` : undefined,
    blocked: deposit > usdc ? "Not enough USDC" : undefined,
    plan: { kind: "trade", buys, quantity, deposit, slippageBps: BigInt(order.slippage) },
  };
}

/// Percent of the margin that Core asks for: a price can move on the way.
const SPARE = 101n;
/// More than any position needs.
const PLENTY = 1n << 50n;

/// The margin for a position of this size and leverage, for somebody who has nothing else.
function marginFor(state: CoinState, buys: boolean, quantity: bigint, leverage: number, mark: bigint): bigint {
  const least = depositFor(state, NO_ACCOUNT, { buys, quantity });
  const share = value(quantity, mark) / BigInt(leverage) + 1n;
  return typeof least === "bigint" ? max(share, (least * SPARE) / 100n + 1n) : share;
}

function whyFull(limit: Limit, many: string): string {
  if (limit === "side") return `All ${many} together are at the limit of this coin. It grows with the money on the curve.`;
  if (limit === "money") return "The vault that takes the other side has no free money yet. The next buys bring some.";
  return "The vault that takes the other side has no more coins for this.";
}

/// A price of liquidation as people read it: `$11.2K (-26%)`.
export const far = (mark: bigint, at: bigint | null): string =>
  at === null ? "None" : `${compactDollars(valueOf(at))} (${percent(change(mark, at))})`;

/// The part of a position that `share` percent of it are, in size units. Undefined for all of it.
export function partOf(size: bigint, share: number): bigint | undefined {
  const all = size > 0n ? size : -size;
  return share >= 100 ? undefined : max(1n, (all * BigInt(share)) / 100n);
}

/// The most that an order can take. For a long and a short this is the margin for all that still fits.
export function mostFor({ state, account, usdc, coins }: Table, action: Order["action"], leverage: number): bigint {
  if (action === "buy") return usdc;
  if (action === "sell") return coins;
  const money = usdc + freeOf(account);
  const most = largestTrade(state, NO_ACCOUNT, action === "long", PLENTY);
  const tended = tend(state);
  if ("error" in most || "error" in tended) return money;
  return min(money, marginFor(state, action === "long", most.quantity, leverage, tended.state.market?.markPrice ?? 0n));
}

// what the pages show

/// Open longs and shorts of all users, and what still fits, in USDC at the price of the curve.
export function sidesOf(state: CoinState): { longs: SideRoom; shorts: SideRoom } {
  const price = priceOf(state.coin);
  const side = (buys: boolean): SideRoom => {
    const r = state.market && state.maker ? room(state, buys) : { quantity: 0n };
    const open = buys ? state.coin.longs : state.coin.shorts;
    return { open: money(open, price), room: "error" in r ? 0n : money(r.quantity, price) };
  };
  return { longs: side(true), shorts: side(false) };
}
const money = (size: bigint, price: bigint) => (size * price) / CONTRACT;

/// The user's position in one market. `entry` is the price of Core at which it was opened, if known.
export function positionRow(name: CoinName, account: Account, marketId: bigint, entry?: bigint): PositionRow | undefined {
  const size = sizeIn(account, marketId);
  const market = account.markets.get(marketId);
  if (size === 0n || !market) return undefined;
  const all = size > 0n ? size : -size;
  const at = attempt(() => liquidationPrice(account, marketId));
  return {
    ...name,
    side: size > 0n ? "long" : "short",
    size: value(all, market.markPrice),
    coins: coinsOf(all),
    now: valueOf(market.markPrice),
    entry: entry === undefined ? undefined : valueOf(entry),
    gain: entry === undefined ? undefined : gainOf(size, entry, market.markPrice),
    liquidation: typeof at === "bigint" ? valueOf(at) : undefined,
  };
}

const min = (a: bigint, b: bigint) => (a < b ? a : b);
const max = (...all: bigint[]) => all.reduce((a, b) => (a > b ? a : b));
