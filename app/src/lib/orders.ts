import {
  type Account,
  actions,
  ACTIVE,
  type Addresses,
  amountFor,
  attempt,
  BPS,
  bringBack,
  type Coin,
  type CoinState,
  type Config,
  CONTRACT,
  depositFor,
  type Desk,
  emptyPortfolio,
  type ErrorCode,
  exitPrice,
  explain,
  gainOf,
  largestSale,
  largestTrade,
  type Limit,
  liquidationPrice,
  NOBODY,
  price,
  priceOf,
  quoteBuy,
  quoteSell,
  quoteTrade,
  type raydium,
  type Refused,
  room,
  sizeIn,
  sizeOf,
  SU,
  tend,
  value,
  venues,
  type Wait,
  withdrawableOf,
} from "percolean-sdk";
import type { Order, Quote } from "../components/TradePanel.tsx";
import { type CoinName, EARLY, type PositionRow, type ReceiptLine, type SideRoom } from "../components/types.ts";
import { change, compactCoins, exact, percent, sol, valueOf } from "./format.ts";

/// What an order would do, in the numbers of the programs, and what has to be sent for it. No component computes money itself.

type Pool = raydium.RaydiumPool | null;

/// Everything that an order depends on, read at one moment. Without a wallet nothing is in it but the coin.
export interface Table {
  symbol: string;
  state: CoinState;
  /// The coin's pool on Raydium for each side, or null if there is none or the user cannot trade there.
  raydium: { buy: Pool; sell: Pool };
  /// The user's portfolio with all its markets.
  account: Account;
  /// SOL and coins in the wallet.
  lamports: bigint;
  coins: bigint;
}

const NO_ACCOUNT: Account = { portfolio: emptyPortfolio(NOBODY, NOBODY), markets: new Map() };

export const tableOf = (symbol: string, state: CoinState, raydium: Pool, desk?: Desk): Table => ({
  symbol,
  state,
  raydium: desk ? { buy: venues.poolFor(desk, true), sell: venues.poolFor(desk, false) } : { buy: raydium, sell: raydium },
  account: desk?.trader.account ?? NO_ACCOUNT,
  lamports: desk?.trader.lamports ?? 0n,
  coins: desk?.coins ?? 0n,
});

/// What has to be sent for an order. The `budget` of a buy has its fee in it, and the `last` one ends the sale.
export type Plan =
  | { kind: "buy"; budget: bigint; slippageBps: bigint; last: boolean }
  | { kind: "sell"; amount: bigint; slippageBps: bigint }
  | { kind: "trade"; buys: boolean; quantity: bigint; deposit: bigint; slippageBps: bigint };

/// `move`: with it the last buy takes the coin to Raydium in the same transaction, so nobody can trade between the two.
export function actionOf(at: Addresses, desk: Desk, plan: Plan, move?: Config): actions.Action | Refused {
  if (plan.kind === "trade") return actions.trade(at, desk, plan);
  return plan.kind === "buy" ? venues.bestBuy(at, desk, { ...plan, move }) : venues.bestSell(at, desk, plan);
}

export interface Answer extends Quote {
  /// Missing if the order cannot be sent.
  plan?: Plan;
}

const impact = (bps: bigint) => percent(Number(bps) / 10_000, false);
/// How much worse than the price that the page shows a trade is, without its fee. On Raydium the price can be another one.
const worse = (by: bigint, shown: bigint): ReceiptLine => {
  const bps = (max(by, 0n) * BPS) / shown;
  return { name: "Price impact", value: impact(bps), tone: bps > 1_000n ? "warn" : undefined };
};
const coinsOf = (size: bigint) => size * SU;

export function answer(desk: Table, order: Order): Answer {
  if (order.action === "buy") return buy(desk, order);
  if (order.action === "sell") return sell(desk, order);
  return open(desk, order);
}

const refused = (order: Order, error: ErrorCode): Answer => ({ order, lines: [], blocked: "Not possible now", note: explain(error) });

/// What no size changes. The price for longs and shorts can be too far from the coin's (1036, 130) until it has followed, if it does.
function notYet(order: Order, error: ErrorCode, waits: Wait | null): Answer {
  if (error !== 1036 && error !== 130) return refused(order, error);
  const answer = refused(order, 1036);
  return waits ? { ...answer, note: `Nobody can open a ${order.action} until the price for longs and shorts goes on.` } : answer;
}

// spot

const SMALL = 1020;
const TOO_SMALL = { lines: [], blocked: "Amount too small" };

/// Where a spot trade goes. Nobody has to choose while there is one place only.
function routeOf(pool: Pool, venue: venues.Venue): string | undefined {
  if (!pool) return undefined;
  return venue === "raydium" ? "Goes to Raydium, the better price right now." : "Goes to the coin's own pool, the better price right now.";
}

function buy(desk: Table, order: Order): Answer {
  const { state, symbol } = desk;
  const pool = desk.raydium.buy;
  const q = venues.buyAt(state, pool, order.amount);
  if ("error" in q) {
    if (q.error !== SMALL) return refused(order, q.error);
    if (order.amount < WORTH) return { order, ...TOO_SMALL };
    // all its coins would stay with the vault
    return { order, lines: [toVault("All of it", true, true)], ...lighter(state, order.amount), blocked: "Too much at once" };
  }
  const shown = priceOf(state.coin);
  const lines = [
    { name: "You get", value: `${compactCoins(q.out)} ${symbol}`, title: exact(q.out) },
    worse(price(q.pays - q.fee, q.out + q.kept) - shown, shown),
    { name: "Fee", value: sol(q.fee) },
  ];
  const isMuch = q.kept * 100n >= q.out + q.kept;
  if (q.kept > 0n) lines.push(toVault(`${compactCoins(q.kept)} ${symbol}`, isMuch, true));
  const { offer, note } = q.kept > 0n ? lighter(state, order.amount) : {};
  const notes = [
    q.last ? `These are the last coins of the curve, for ${sol(q.pays)}. With them the coin moves to Raydium.` : "",
    (isMuch && note) || "",
  ];
  return {
    order,
    lines,
    route: routeOf(pool, q.venue),
    note: notes.filter(Boolean).join(" ") || undefined,
    offer,
    pays: q.last && q.pays < order.amount ? q.pays : undefined,
    blocked: q.pays > desk.lamports ? "Not enough SOL" : undefined,
    plan: { kind: "buy", budget: order.amount, slippageBps: BigInt(order.slippage), last: q.last },
  };
}

function sell(desk: Table, order: Order): Answer {
  const { state, coins, symbol } = desk;
  const pool = desk.raydium.sell;
  const q = venues.sellAt(state, pool, order.amount);
  // a visitor without coins gets the same answer as a holder
  const limit = coins > 0n ? min(coins, order.amount) : order.amount;
  const from = readyFor(state, order.amount);
  if ("error" in q) {
    // The fee takes all of a sale that is too small, and what goes to the vault all of one that is too large.
    if (q.error === SMALL && isSmall(from, order.amount)) return { order, ...TOO_SMALL };
    if (q.error === SMALL) {
      return { order, lines: [toVault("All of it", true, false)], ...cheaper(from, limit), blocked: "Too much at once" };
    }
    if (q.error !== 1022) return refused(order, q.error);
    // Part of the money of the curve backs open longs and shorts.
    const most = largestSale(state);
    if (most === 0n || most >= order.amount) {
      const note = "The money of the curve backs longs and shorts. Wait until some of them close.";
      return { order, lines: [], blocked: "Too much for now", note };
    }
    const note = `Only ${compactCoins(most)} ${symbol} can be sold right now, because longs and shorts are open. This sells that much.`;
    return { ...sell(desk, { ...order, amount: most }), note };
  }
  const gross = q.paid + q.fee + q.extra;
  const shown = priceOf(state.coin);
  const lines = [
    { name: "You get", value: sol(q.paid) },
    worse(shown - price(gross, order.amount), shown),
    { name: "Fee", value: sol(q.fee) },
  ];
  const isMuch = q.extra * 100n >= gross;
  if (q.extra > 0n) lines.push(toVault(sol(q.extra), isMuch, false));
  const { offer, note } = q.extra > 0n ? cheaper(from, limit) : {};
  return {
    order,
    lines,
    route: routeOf(pool, q.venue),
    note: isMuch ? note : undefined,
    offer,
    blocked: order.amount > coins ? "Not enough coins" : undefined,
    plan: { kind: "sell", amount: order.amount, slippageBps: BigInt(order.slippage) },
  };
}

/// The coin as its own pool meets this sale. The vault's money may be out as collateral, and then the sale brings it back first.
function readyFor(state: CoinState, amount: bigint): CoinState {
  const back = "error" in quoteSell(state, amount) ? bringBack(state) : undefined;
  return back && !("error" in back) ? back.state : state;
}

/// What a sale pays to the vault, or the coins that a buy leaves there.
const toVault = (value: string, isMuch: boolean, buys: boolean): ReceiptLine => ({
  name: buys ? "Left with the vault" : "Paid to the vault",
  value,
  title: `${buys ? "Shorts" : "Longs"} are open, and a large ${buys ? "buy" : "sale"} in one go makes them a risk for the vault.`,
  tone: isMuch ? "warn" : undefined,
});

/// Whether the fee alone takes all of a sale. While nobody is long the vault asks for nothing.
const isSmall = (state: CoinState, amount: bigint) =>
  "error" in quoteSell({ ...state, cash: PLENTY, coin: { ...state.coin, netLong: 0n } }, amount);

/// No smaller trade is worth an offer.
const WORTH = 5_000_000n;
/// Offers are whole coins, or whole thousandths of a SOL.
const COIN = 1_000_000n;
const MILLI = 1_000_000n;

/// The largest amount up to `limit` that gives the vault nothing, if all smaller ones do that as well.
function largestFree(limit: bigint, unit: bigint, isFree: (amount: bigint) => boolean): bigint {
  let [good, bad] = [0n, limit / unit + 1n];
  while (bad - good > 1n) {
    const middle = (good + bad) / 2n;
    if (isFree(middle * unit)) good = middle;
    else bad = middle;
  }
  return good * unit;
}

/// How a sale pays less to the vault: the largest one up to `limit` that pays nothing. While Core's price is still on its way down, nearly
/// every sale pays, and only waiting helps.
function cheaper(state: CoinState, limit: bigint): Pick<Answer, "offer" | "note"> {
  const amount = largestFree(limit, COIN, (amount) => {
    const q = quoteSell(state, amount);
    return "error" in q ? isSmall(state, amount) : q.extra === 0n;
  });
  const q = quoteSell(state, amount);
  if (!("error" in q) && q.paid >= WORTH) return { offer: { label: `Sell ${compactCoins(amount)} without it`, amount } };
  if (state.coin.mark <= exitPrice(state.coin)) return {};
  return { note: "Less of it goes to the vault once the price for longs and shorts has come down." };
}

/// The same for a buy of up to `limit` lamports, which leaves fewer coins with the vault.
function lighter(state: CoinState, limit: bigint): Pick<Answer, "offer" | "note"> {
  const amount = largestFree(limit, MILLI, (amount) => {
    const q = quoteBuy(state, amountFor(state.coin, amount));
    return "error" in q ? amount < WORTH : q.kept === 0n;
  });
  if (amount >= WORTH) return { offer: { label: `Buy for ${sol(amount)} without it`, amount } };
  if (state.coin.mark >= exitPrice(state.coin)) return {};
  return { note: "Less of it stays with the vault once the price for longs and shorts has come up." };
}

// longs and shorts

/// Money in the trading balance that no position needs.
export function freeOf(account: Account): bigint {
  const free = withdrawableOf(account);
  return typeof free === "bigint" ? free : 0n;
}

function open(desk: Table, order: Order): Answer {
  const { state, account, lamports } = desk;
  const buys = order.action === "long";
  const many = buys ? "longs" : "shorts";
  const market = state.market;
  if (!market || !state.maker || market.status !== ACTIVE) return { order, lines: [], blocked: "Closed for longs and shorts" };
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
  if ("error" in carried) return notYet(order, carried.error, tended.waits);
  const asked = sizeOf(order.amount * BigInt(order.leverage), mark);
  const quantity = min(asked, carried.quantity);
  if (quantity === 0n) {
    // Money may not be what is missing: right after a jump Core refuses every price of the curve.
    const least = quoteTrade(state, NO_ACCOUNT, { buys, quantity: 1n, deposit: PLENTY });
    return "error" in least ? notYet(order, least.error, tended.waits) : { order, ...TOO_SMALL };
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
  const size = buys ? quantity : -quantity;
  const worth = worthOf(q.state.coin, mark, size);
  const cost = value(quantity, buys ? q.price - worth : worth - q.price);
  const spread = impact(state.coin.spreadBps);
  const costs = `The spread of ${spread}, the price impact, and how far the price for longs and shorts is from the coin's`;
  const lines: ReceiptLine[] = [
    { name: "Size", value: sol(value(quantity, mark)), title: `${exact(coinsOf(quantity))} ${desk.symbol}` },
    { name: "Entry", value: sol(valueOf(q.price)) },
    { name: "Liquidation", value: far(mark, at), title: EARLY, tone: at === null ? undefined : "warn" },
    { name: "Cost to open", value: sol(cost), title: costs },
  ];
  const others = deposit - margin;
  const isMore = others >= CRUMB;
  if (deposit !== order.amount) lines.push({ name: "From your wallet", value: sol(deposit), tone: isMore ? "warn" : undefined });
  const notes = [
    isMore ? `Your ${held === 0n ? "other" : "open"} positions need ${sol(others)} of it.` : "",
    cut ? `Only ${sol(value(quantity, mark))} of ${many} fit right now. This opens that much with ${sol(margin)} of margin.` : "",
  ];
  return {
    order: { ...order, amount: margin },
    lines,
    note: notes.filter(Boolean).join(" ") || undefined,
    blocked: deposit > lamports ? "Not enough SOL" : undefined,
    plan: { kind: "trade", buys, quantity, deposit, slippageBps: BigInt(order.slippage) },
  };
}

/// What a position is worth, as a price: Core's, or the exit price, where that one goes, or what a close gets on the curve. The worst of
/// the three, because a gain over it does not last. But no close gets a worse price than the last one of Core's band.
function worthOf(coin: Coin, mark: bigint, size: bigint): bigint {
  const exit = exitPrice(coin);
  const band = (exit * (coin.im - coin.mm)) / BPS;
  const average = exitPrice({ ...coin, netLong: max(size, 0n), netShort: max(-size, 0n) });
  return size > 0n ? min(mark, exit, max(average, exit - band)) : max(mark, exit, min(average, exit + band));
}

/// Percent of the margin that Core asks for: a price can move on the way.
const SPARE = 101n;
/// Nobody has to know of less.
const CRUMB = 100_000n;
/// More than any order needs.
const PLENTY = 1n << 50n;

/// The margin for a position of this size and leverage, for somebody who has nothing else.
function marginFor(state: CoinState, buys: boolean, quantity: bigint, leverage: number, mark: bigint): bigint {
  const least = depositFor(state, NO_ACCOUNT, { buys, quantity });
  const share = value(quantity, mark) / BigInt(leverage) + 1n;
  return typeof least === "bigint" ? max(share, (least * SPARE) / 100n + 1n) : share;
}

function whyFull(limit: Limit, many: string): string {
  if (limit === "side") return `All ${many} together are at the limit of this coin. Room comes back when somebody closes.`;
  if (limit === "other") {
    const [one, others] = many === "longs" ? ["long", "shorts"] : ["short", "longs"];
    return `So many ${others} are open that a new ${one} could not be closed again. Room comes back when some of them close.`;
  }
  if (limit === "money") return "The vault that takes the other side has no free money yet. The next buys bring some.";
  return "The vault that takes the other side has no more coins for this.";
}

/// A price of liquidation as people read it: `20.5 SOL (-26%)`.
export const far = (mark: bigint, at: bigint | null): string =>
  at === null ? "None" : `${sol(valueOf(at))} (${percent(change(mark, at))})`;

/// The part of a position that `share` percent of it are, in size units. Undefined for all of it.
export function partOf(size: bigint, share: number): bigint | undefined {
  const all = size > 0n ? size : -size;
  return share >= 100 ? undefined : max(1n, (all * BigInt(share)) / 100n);
}

/// What the largest order leaves in the wallet, for the fees of the network and the rent of new accounts.
const NETWORK = 10_000_000n;
export const spendable = (lamports: bigint): bigint => max(lamports - NETWORK, 0n);

/// The most that an order can take. For a long and a short this is the margin for all that still fits.
export function mostFor({ state, account, lamports, coins }: Table, action: Order["action"], leverage: number): bigint {
  if (action === "buy") return spendable(lamports);
  if (action === "sell") return coins;
  const money = spendable(lamports) + freeOf(account);
  const most = largestTrade(state, NO_ACCOUNT, action === "long", PLENTY);
  const tended = tend(state);
  if ("error" in most || most.quantity === 0n || "error" in tended) return money;
  return min(money, marginFor(state, action === "long", most.quantity, leverage, tended.state.market?.markPrice ?? 0n));
}

// what the pages show

/// What the creator of a coin can take out now, with what waits for him on Raydium.
export function feesOf(at: Addresses, { state, trader, raydium }: Pick<Desk, "state" | "trader" | "raydium">): bigint {
  const claim = actions.claimCreator(at, state, trader, raydium);
  return "error" in claim ? 0n : claim.amount;
}

/// Open longs and shorts of all users, and what still fits, in SOL at the price for longs and shorts, or the coin's before there is one.
export function sidesOf(state: CoinState): { longs: SideRoom; shorts: SideRoom } {
  const tended = tend(state);
  const { mark } = "error" in tended ? state.coin : tended.state.coin;
  const price = mark === 0n ? priceOf(state.coin) : mark;
  const side = (buys: boolean): SideRoom => {
    const r = state.market && state.maker ? room(state, buys) : { quantity: 0n };
    const open = buys ? state.coin.longs : state.coin.shorts;
    return { open: money(open, price), room: "error" in r ? 0n : money(r.quantity, price) };
  };
  return { longs: side(true), shorts: side(false) };
}
const money = (size: bigint, price: bigint) => (size * price) / CONTRACT;

const WAITS: Record<Wait, string> = {
  size: ", because the open longs are large for this coin. It goes on when some of them close.",
  losers: " until the losses so far are collected.",
  money: " until the vault has the margin for the next step.",
};

/// Whether `price` is more than so many percent away from `mark`.
const isApart = (mark: bigint, price: bigint, percents = 1n) => max(mark - price, price - mark) * 100n > mark * percents;

/// Why Core's price stands still on its way, or that it is not where the coin trades, here or on Raydium. Undefined if nobody would notice.
export function apartOf(state: CoinState, raydium: Pool = null): string | undefined {
  const tended = tend(state);
  if ("error" in tended || tended.state.market?.status !== ACTIVE) return undefined;
  const { coin } = tended.state;
  const { mark } = coin;
  if (mark === 0n) return undefined;
  const now = sol(valueOf(mark));
  const curve = priceOf(state.coin);
  const notes: string[] = [];
  if (tended.waits && isApart(mark, exitPrice(coin))) notes.push(`The price for longs and shorts waits at ${now}${WAITS[tended.waits]}`);
  else if (isApart(mark, curve)) notes.push(`Longs and shorts are at ${now} now, the coin at ${sol(valueOf(curve))}.`);
  // The fees of the two pools leave 2% between their prices. Whoever takes more than that moves the price for longs and shorts as well.
  const there = raydium?.isOpen ? price(raydium.sol, raydium.coins) : curve;
  if (isApart(curve, there, 3n)) {
    notes.push(`On Raydium the coin is at ${sol(valueOf(there))}. Trades between the two pools bring the prices together.`);
  }
  return notes.join(" ") || undefined;
}

const ENDED =
  "The market for longs and shorts has ended. This closes by itself at the last price. A gain is paid as far as the losses cover it.";

/// The user's position in one coin. `entry` is the price of Core at which it was opened, if known.
export function positionRow(
  name: CoinName,
  account: Account,
  state: CoinState,
  entry?: bigint,
  raydium: Pool = null,
): PositionRow | undefined {
  const { marketId } = state.coin;
  const size = sizeIn(account, marketId);
  const market = account.markets.get(marketId);
  if (size === 0n || !market) return undefined;
  const all = size > 0n ? size : -size;
  const at = attempt(() => liquidationPrice(account, marketId));
  // a market that has ended pays its last price, wherever the curve goes
  const worth = market.status === ACTIVE ? worthOf(state.coin, market.markPrice, size) : market.markPrice;
  return {
    ...name,
    side: size > 0n ? "long" : "short",
    size: value(all, market.markPrice),
    coins: coinsOf(all),
    now: valueOf(market.markPrice),
    entry: entry === undefined ? undefined : valueOf(entry),
    gain: entry === undefined ? undefined : gainOf(size, entry, worth),
    liquidation: typeof at === "bigint" ? valueOf(at) : undefined,
    apart: market.status === ACTIVE ? apartOf(state, raydium) : ENDED,
  };
}

const min = (...all: bigint[]) => all.reduce((a, b) => (a < b ? a : b));
const max = (...all: bigint[]) => all.reduce((a, b) => (a > b ? a : b));
