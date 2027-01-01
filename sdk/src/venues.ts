/**
 * Where a spot trade is made (SPEC 4.1). A coin that has moved has two pools: its own one, in which the curve goes on, and the one on
 * Raydium. A trade goes to the one that gives more, and only to that one. Before the move there is only the curve.
 *
 * All functions are pure, as in `actions.ts`.
 */
import {
  type Action,
  FOREIGN,
  NOT_ENOUGH,
  type SpotOrder,
  afford,
  buy,
  isForeign,
  less,
  rentOf,
  sell,
  spendable,
} from "./actions.ts";
import { type Addresses, SOL_MINT } from "./addresses.ts";
import { need } from "./engine.ts";
import { type Config, TOKEN_ACCOUNT_SIZE } from "./layout.ts";
import { BPS, type CoinState, type Refused, amountFor, attempt, quoteBuy, quoteSale } from "./math.ts";
import { type RaydiumPool, quoteIn, quoteOut, swap } from "./raydium.ts";
import type { Desk } from "./read.ts";
import { closeTokens, createTokens, unwrap, wrap } from "./tokens.ts";

export type Venue = "curve" | "raydium";

// quotes, also for somebody without a wallet

export type BuyAt = {
  readonly venue: Venue;
  /** All that leaves the wallet, with the fee. */
  readonly pays: bigint;
  readonly out: bigint;
  /** See `BuyQuote`. */
  readonly kept: bigint;
  readonly fee: bigint;
  readonly impactBps: bigint;
  /** This buy takes the last coins of the curve. */
  readonly last: boolean;
};

export type SellAt = {
  readonly venue: Venue;
  readonly paid: bigint;
  readonly fee: bigint;
  /** See `SellQuote`. */
  readonly extra: bigint;
  readonly impactBps: bigint;
};

function buyOnCurve(state: CoinState, budget: bigint): BuyAt | Refused {
  const quote = quoteBuy(state, amountFor(state.coin, budget));
  if ("error" in quote) return quote;
  const { pays, out, kept, fee, impactBps, last } = quote;
  return { venue: "curve", pays, out, kept, fee, impactBps, last };
}

function buyOnRaydium(pool: RaydiumPool, budget: bigint): BuyAt | Refused {
  const quote = quoteIn(pool, budget);
  return "error" in quote ? quote : { venue: "raydium", pays: budget, ...quote, kept: 0n, last: false };
}

function sellOnCurve(state: CoinState, coins: bigint): SellAt | Refused {
  const sale = quoteSale(state, coins);
  if ("error" in sale) return sale;
  const { paid, fee, extra, impactBps } = sale.quote;
  return { venue: "curve", paid, fee, extra, impactBps };
}

function sellOnRaydium(pool: RaydiumPool, coins: bigint): SellAt | Refused {
  const quote = quoteOut(pool, coins);
  if ("error" in quote) return quote;
  const { out: paid, fee, impactBps } = quote;
  return { venue: "raydium", paid, fee, extra: 0n, impactBps };
}

/** Where `budget` buys more coins. It is all that may leave the wallet, with the fee. */
export function buyAt(state: CoinState, pool: RaydiumPool | null, budget: bigint): BuyAt | Refused {
  const own = buyOnCurve(state, budget);
  const there = pool ? buyOnRaydium(pool, budget) : own;
  if ("error" in there) return own;
  return "error" in own || there.out > own.out ? there : own;
}

/** Where `coins` bring more. */
export function sellAt(state: CoinState, pool: RaydiumPool | null, coins: bigint): SellAt | Refused {
  const own = sellOnCurve(state, coins);
  const there = pool ? sellOnRaydium(pool, coins) : own;
  if ("error" in there) return own;
  return "error" in own || there.paid > own.paid ? there : own;
}

// trades

/** What the network takes for a signature, in lamports. */
const SIGNATURE = 5_000n;
/** What a sale leaves for the network: a simulation asks for the priority fee of all the units that a transaction may have. */
const FOR_FEES = 100_000n;

/** `move`: as in `actions.buy`, for the buy that ends the sale. */
export type BuyOrder = { readonly budget: bigint; readonly slippageBps: bigint; readonly move?: Config };
/** `least` must come out, or nothing happens. */
type Trade = Action & { readonly least: bigint };
type Buy = Trade & { readonly moves: boolean };

/**
 * The pool on Raydium for a trade of this user. A swap goes through his token account for SOL. null: that belongs to somebody else by now,
 * or he sells and has too little SOL to make one. Then only the coin's own pool is left.
 */
export function poolFor(desk: Desk, buys: boolean): RaydiumPool | null {
  const { wrapped, lamports } = desk.trader;
  const canSell = wrapped !== null || lamports >= rentOf(TOKEN_ACCOUNT_SIZE) + FOR_FEES;
  return !isForeign(desk, SOL_MINT) && (buys || canSell) ? desk.raydium : null;
}

function buying(at: Addresses, desk: Desk, { venue, out }: BuyAt, { budget, slippageBps, move }: BuyOrder): Buy | Refused {
  const { state, trader, raydium: pool } = desk;
  if (venue === "curve" || !pool) return buy(at, desk, { amount: amountFor(state.coin, budget), slippageBps, move });
  return attempt(() => {
    const { user, wrapped } = trader;
    const { mint } = pool;
    need(!isForeign(desk, mint), FOREIGN);
    afford(trader, budget, [desk.coins, wrapped].flatMap((held) => (held === null ? [TOKEN_ACCOUNT_SIZE] : [])));
    const least = less(out, slippageBps);
    const instructions = desk.coins === null ? [createTokens(at, { owner: user, mint })] : [];
    instructions.push(...wrap(at, { user, wrapped, amount: budget }));
    instructions.push(swap(at, { pool, user, buys: true, amount: budget, least }));
    instructions.push(...unwrap(at, { user, wrapped, amount: 0n }));
    return { instructions, least, moves: false };
  });
}

function selling(at: Addresses, desk: Desk, { venue, paid }: SellAt, order: SpotOrder): Trade | Refused {
  const { trader, raydium: pool } = desk;
  if (venue === "curve" || !pool) return sell(at, desk, order);
  return attempt(() => {
    const { user, wrapped } = trader;
    const { amount, slippageBps } = order;
    need((desk.coins ?? 0n) >= amount, NOT_ENOUGH);
    const least = less(paid, slippageBps);
    const instructions = wrap(at, { user, wrapped, amount: 0n });
    instructions.push(swap(at, { pool, user, buys: false, amount, least }));
    instructions.push(...unwrap(at, { user, wrapped, amount: null }));
    return { instructions, least };
  });
}

/** A buy for at most `budget`, with the fee, where it brings more coins. */
export function bestBuy(at: Addresses, desk: Desk, order: BuyOrder): (Buy & BuyAt) | Refused {
  const quote = buyAt(desk.state, poolFor(desk, true), order.budget);
  if ("error" in quote) return quote;
  const trade = buying(at, desk, quote, order);
  if ("error" in trade) return trade;
  const { instructions, least, moves } = trade;
  return { ...quote, instructions, least, moves };
}

/** A sale of `amount` coins, where it pays more. */
export function bestSell(at: Addresses, desk: Desk, order: SpotOrder): (Trade & SellAt) | Refused {
  const quote = sellAt(desk.state, poolFor(desk, false), order.amount);
  if ("error" in quote) return quote;
  const trade = selling(at, desk, quote, order);
  return "error" in trade ? trade : { ...quote, instructions: trade.instructions, least: trade.least };
}

// both at once

/** Where between 0 and `most` the gain is largest. It rises up to there and falls behind it, in one step if a pool refuses more. */
function peak(most: bigint, gainOf: (budget: bigint) => bigint): bigint {
  let [low, high] = [0n, most];
  while (high - low > 2n) {
    const third = (high - low) / 3n;
    if (gainOf(low + third) < gainOf(high - third)) low += third;
    else high -= third;
  }
  return gainOf(high) < gainOf(low) ? low : high;
}

/**
 * Buys in the cheaper pool and sells the same coins in the other one, as many as bring the most, in one transaction. `costs`: what the
 * network takes for it, more than the signature if there is a priority fee. `gain` is what is left after that and all other fees. null:
 * nothing is. If the prices have moved by then, the last sale may bring less, and everything fails if that is less than it has cost.
 */
export function level(at: Addresses, desk: Desk, costs = SIGNATURE): (Action & { readonly gain: bigint }) | null {
  const { state, trader } = desk;
  const pool = poolFor(desk, true);
  if (!pool) return null;
  const { coin } = state;
  const isCheap = coin.x * pool.coins < pool.sol * coin.y;
  const trip = (budget: bigint) => {
    const bought = isCheap ? buyOnCurve(state, budget) : buyOnRaydium(pool, budget);
    if ("error" in bought) return bought;
    const sold = isCheap ? sellOnRaydium(pool, bought.out) : sellOnCurve(state, bought.out);
    return "error" in sold ? sold : { bought, sold, gain: sold.paid - bought.pays };
  };
  const gainOf = (budget: bigint) => {
    const result = trip(budget);
    return "error" in result ? -budget : result.gain;
  };
  // the curve takes a least fee from everything below this, and if so little does not pay, more does not either
  const small = (coin.minFee * BPS) / coin.feeBps;
  if (gainOf(small) <= 0n) return null;
  const budget = peak(spendable(trader, [TOKEN_ACCOUNT_SIZE, TOKEN_ACCOUNT_SIZE]), gainOf);
  const best = trip(budget);
  if ("error" in best || best.gain <= costs) return null;

  const { bought, sold } = best;
  const gain = best.gain - costs;
  const first = buying(at, desk, bought, { budget, slippageBps: 0n });
  const then = { ...desk, coins: (desk.coins ?? 0n) + bought.out };
  const second = selling(at, then, sold, { amount: bought.out, slippageBps: (gain * BPS) / sold.paid });
  if ("error" in first || "error" in second) return null;
  const instructions = [...first.instructions, ...second.instructions];
  if (desk.coins === null) instructions.push(closeTokens(at, { owner: trader.user, mint: coin.mint }));
  return { instructions, gain };
}
