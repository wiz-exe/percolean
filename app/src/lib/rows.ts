import {
  ACTIVE,
  type CoinState,
  type Config,
  isTrade,
  leverageOf,
  priceOf,
  type Seen,
  sold,
  startPrice,
  SU,
  SUPPLY,
  type Traded,
} from "percolean-sdk";
import type { CoinName, CoinRow, PricePoint, ReceiptLine, TradeRow } from "../components/types.ts";
import type { Fill } from "./entry.ts";
import { change, compactCoins, exact, percent, valueOf } from "./format.ts";
import { sidesOf } from "./orders.ts";

/// From what the SDK reads to what the components show.

export function rowOf(state: CoinState, name: CoinName, config: Config, launched?: number): CoinRow {
  const { coin, market, maker } = state;
  return {
    ...name,
    ...sidesOf(state),
    value: valueOf(priceOf(coin)),
    change: change(startPrice(config), priceOf(coin)),
    sold: Number(sold(coin)) / 10_000,
    closed: !maker || market?.status !== ACTIVE,
    leverage: leverageOf(coin),
    launched,
  };
}

const inDollars = (n: bigint): number => Number(n) / 1e6;

/// The trades out of a coin's history (oldest first), newest first.
export function tradesOf(events: readonly Seen[]): TradeRow[] {
  return events
    .filter(isTrade)
    .map((e) => ({
      id: `${e.signature}:${e.index}`,
      signature: e.signature,
      kind: e.kind,
      dollars: e.money,
      coins: e.coins,
      value: valueOf(e.price),
      who: e.who.toBase58(),
      time: e.time ?? 0,
    }))
    .reverse();
}

/// What all coins were worth after each event, for the chart. Oldest first, as the events are.
export function pointsOf(events: readonly Seen[]): PricePoint[] {
  const points: PricePoint[] = [];
  for (const e of events) {
    if (!("after" in e) || e.after === 0n) continue;
    // A node does not know the time of a very new block yet. It is later than the block before it.
    const time = e.time ?? points.at(-1)?.time;
    if (time === undefined) continue;
    points.push({ time, value: inDollars(valueOf(e.after)), volume: isTrade(e) ? inDollars(e.money) : 0 });
  }
  return points;
}

/// The longs and shorts of a user in one coin as fills, newest first. `events` as they are read, oldest first.
export function fillsOf(events: readonly Seen<Traded>[], coin: string): Fill[] {
  return events
    .filter((e) => e.coin.toBase58() === coin)
    .map((e) => ({ size: (e.kind === "long" || e.kind === "close short" ? 1n : -1n) * (e.coins / SU), price: e.price }))
    .reverse();
}

/// What every coin has in common.
export function termsOf(config: Config): ReceiptLine[] {
  const share = (coins: bigint) => percent(Number((coins * 10_000n) / SUPPLY) / 10_000, false);
  const bps = (n: bigint) => percent(Number(n) / 10_000, false);
  return [
    { name: "Coins", value: exact(SUPPLY) },
    { name: "Sold on the curve", value: share(config.sale), title: compactCoins(config.sale) },
    { name: "Pool afterwards", value: share(config.lp), title: compactCoins(config.lp) },
    { name: "Backs longs and shorts", value: share(config.stock), title: compactCoins(config.stock) },
    { name: "Fee of a trade", value: bps(config.feeBps) },
    { name: "Yours of it", value: bps((config.feeBps * config.feeCreatorBps) / 10_000n) },
  ];
}
