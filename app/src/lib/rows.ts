import {
  ACTIVE,
  type Coin,
  type CoinState,
  type Config,
  CURVE,
  isTrade,
  leverageOf,
  NOBODY,
  priceOf,
  type Seen,
  sold,
  startPrice,
  SU,
  SUPPLY,
  type Traded,
} from "percolean-sdk";
import type { CoinName, CoinRow, PricePoint, ReceiptLine, Stage, TradeRow } from "../components/types.ts";
import type { Fill } from "./entry.ts";
import { change, compactCoins, exact, percent, sol, valueOf } from "./format.ts";
import { sidesOf } from "./orders.ts";

/// From what the SDK reads to what the components show.

function stageOf({ status, pool, aside }: Coin): Stage {
  if (status === CURVE) return "curve";
  if (!pool.equals(NOBODY)) return "raydium";
  return aside > 0n ? "waiting" : "pool";
}

export function rowOf(state: CoinState, name: CoinName, config: Config, launched?: number): CoinRow {
  const { coin, market, maker } = state;
  const stage = stageOf(coin);
  return {
    ...name,
    ...sidesOf(state),
    value: valueOf(priceOf(coin)),
    change: change(startPrice(config), priceOf(coin)),
    stage,
    sold: Number(sold(coin)) / 10_000,
    // what the vault sells for shorts can take it a little below the start
    raised: coin.x > coin.x0 ? coin.x - coin.x0 : 0n,
    goal: stage === "curve" ? (coin.x * coin.y) / coin.yEnd - coin.x0 : 0n,
    closed: !maker || market?.status !== ACTIVE,
    leverage: leverageOf(coin),
    launched,
  };
}

/// For drawings. Everything else counts in lamports.
export const inSol = (lamports: bigint): number => Number(lamports) / 1e9;

/// Anybody can write a transaction that names a coin. If something in it cannot be shown, that is left out, and not the whole page.
function each<E, T>(events: readonly E[], show: (e: E) => T | undefined): T[] {
  return events.flatMap((e) => {
    try {
      const one = show(e);
      return one === undefined ? [] : [one];
    } catch {
      return [];
    }
  });
}

/// The trades out of a coin's history (oldest first), newest first.
export function tradesOf(events: readonly Seen[]): TradeRow[] {
  return each(events.filter(isTrade), (e) => ({
    id: `${e.signature}:${e.index}`,
    signature: e.signature,
    kind: e.kind,
    money: e.money,
    coins: e.coins,
    value: valueOf(e.price),
    who: e.who.toBase58(),
    time: e.time ?? undefined,
  })).reverse();
}

/// What all coins were worth after each event, for the chart. Oldest first, as the events are.
export function pointsOf(events: readonly Seen[]): PricePoint[] {
  let last: number | undefined;
  return each(events, (e) => {
    if (!("after" in e) || e.after === 0n) return undefined;
    // A node does not know the time of a very new block yet. It is later than the block before it.
    const time = e.time ?? last;
    if (time === undefined) return undefined;
    const point = { time, value: inSol(valueOf(e.after)), volume: isTrade(e) ? inSol(e.money) : 0 };
    last = time;
    return point;
  });
}

/// The longs and shorts of a user in one coin as fills, newest first. `events` as they are read, oldest first.
export function fillsOf(events: readonly Seen<Traded>[], coin: string): Fill[] {
  const isUp = (e: Traded) => e.kind === "long" || e.kind === "close short";
  const fillOf = (e: Traded) => ({ size: (isUp(e) ? 1n : -1n) * (e.coins / SU), price: e.price });
  return each(events, (e) => (e.coin.toBase58() === coin ? fillOf(e) : undefined)).reverse();
}

/// What every coin has in common.
export function termsOf(config: Config): ReceiptLine[] {
  const share = (coins: bigint) => percent(Number((coins * 10_000n) / SUPPLY) / 10_000, false);
  const bps = (n: bigint) => percent(Number(n) / 10_000, false);
  return [
    { name: "Coins", value: exact(SUPPLY) },
    { name: "Sold on the curve", value: share(config.sale), title: compactCoins(config.sale) },
    { name: "Sold out at", value: sol((config.x0 * config.sale) / (config.y0 - config.sale)) },
    { name: "Pool on Raydium", value: share(config.out), title: compactCoins(config.out) },
    { name: "Its own pool", value: share(config.lp), title: compactCoins(config.lp) },
    { name: "Backs longs and shorts", value: share(config.stock), title: compactCoins(config.stock) },
    { name: "Fee of a trade", value: bps(config.feeBps) },
    {
      name: "Yours of it",
      value: bps((config.feeBps * config.feeCreatorBps) / 10_000n),
      title: "A little less of what is traded on Raydium, which keeps a part of its fees.",
    },
  ];
}
