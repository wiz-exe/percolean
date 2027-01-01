/// What the pages show. The containers fill these from the chain with the SDK; the components only draw them. Money is in lamports, coins
/// in base units of 10^-6. "Value" is what all coins are worth at a price, which is the price that people talk about.

export interface CoinName {
  mint: string;
  name: string;
  symbol: string;
  picture?: string;
}

/// One side of a coin's perp market, in SOL at the price for longs and shorts.
export interface SideRoom {
  open: bigint;
  /// What can still be opened now.
  room: bigint;
}

/// How far a side is filled: 1 when nothing more can be opened.
export function filled({ open, room }: SideRoom): number {
  const all = open + room;
  return all <= 0n ? 0 : Number((open * 1_000n) / all) / 1_000;
}

/// Where a coin trades: on its curve, sold out with a part that waits for the move to Raydium, on Raydium as well, or in its own pool only.
export type Stage = "curve" | "waiting" | "raydium" | "pool";

export interface CoinRow extends CoinName {
  value: bigint;
  /// Since the launch: 0.13 for +13%.
  change: number;
  stage: Stage;
  /// How much of the curve is sold, from 0 to 1.
  sold: number;
  /// SOL on the curve, and how much there is when it is sold out.
  raised: bigint;
  goal: bigint;
  longs: SideRoom;
  shorts: SideRoom;
  /// The market for longs and shorts has ended.
  closed?: boolean;
  /// 2, 3 or 5.
  leverage: number;
  /// Unix seconds, if known.
  launched?: number;
}

export type TradeKind = "buy" | "sell" | "long" | "short" | "close long" | "close short";

export interface TradeRow {
  /// Signature and place in the transaction, for the list's key.
  id: string;
  signature: string;
  kind: TradeKind;
  money: bigint;
  coins: bigint;
  /// Value of all coins at the trade's price.
  value: bigint;
  who: string;
  /// Unix seconds. Missing if the node did not know it.
  time?: number;
}

/// A price after a trade: the points from which candles are made.
export interface PricePoint {
  time: number;
  /// Value of all coins in SOL.
  value: number;
  /// SOL traded.
  volume: number;
}

export interface Candle {
  /// Start of the interval, unix seconds.
  time: number;
  open: number;
  high: number;
  low: number;
  close: number;
  volume: number;
}

export const INTERVALS = { "1m": 60, "5m": 300, "1h": 3_600, "1d": 86_400 } as const;
export type Interval = keyof typeof INTERVALS;

export interface PositionRow extends CoinName {
  side: "long" | "short";
  /// What it is worth at the price for longs and shorts.
  size: bigint;
  coins: bigint;
  /// Value of all coins at the average entry; unknown if the history is not complete.
  entry?: bigint;
  /// Value of all coins at the price for longs and shorts.
  now: bigint;
  /// Undefined if no price of this coin alone would do it.
  liquidation?: bigint;
  /// Since the entry, in SOL.
  gain?: bigint;
  /// That the price for longs and shorts is not the coin's, and why it stands still if it does.
  apart?: string;
}

/// Belongs to every price of liquidation: a position that goes broke takes as much of the other side with it.
export const EARLY = "If the other side goes broke, a position can be closed early, at the price for longs and shorts.";

/// A line in the receipt of a panel.
export interface ReceiptLine {
  name: string;
  value: string;
  title?: string;
  tone?: "up" | "down" | "warn";
}

/// What a panel says about the amount that is typed in.
export interface Receipt {
  lines: ReceiptLine[];
  /// Where the trade goes, if there is more than one place.
  route?: string;
  /// One sentence under the lines, such as "Only 0.2 SOL of longs fit right now."
  note?: string;
  /// Another amount that serves the user better. A button under the note puts it into the field.
  offer?: { label: string; amount: bigint };
  /// What the last coins of the curve cost, if more was typed in for them.
  pays?: bigint;
  /// Why this cannot be sent. It stands on the button.
  blocked?: string;
}

/// Where a transaction is.
export type Sending =
  | { step: "idle" | "storing" | "checking" | "wallet" | "sending" | "confirming" }
  | { step: "done"; label: string; signature: string }
  | { step: "failed"; message: string; signature?: string; details?: string };

export const IDLE: Sending = { step: "idle" };
export const isBusy = (s: Sending): boolean => s.step !== "idle" && s.step !== "done" && s.step !== "failed";
