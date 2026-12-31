/// What the pages show. The containers fill these from the chain with the SDK; the components only draw them. Amounts are USDC
/// or coin base units (10^-6). "Value" is what all coins are worth at a price, which is the price that people talk about.

export interface CoinName {
  mint: string;
  name: string;
  symbol: string;
  picture?: string;
}

/// One side of a coin's perp market, in USDC at the current price.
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

export interface CoinRow extends CoinName {
  value: bigint;
  /// Since the launch: 0.13 for +13%.
  change: number;
  /// How much of the curve is sold, from 0 to 1.
  sold: number;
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
  dollars: bigint;
  coins: bigint;
  /// Value of all coins at the trade's price.
  value: bigint;
  who: string;
  /// Unix seconds.
  time: number;
}

/// A price after a trade: the points from which candles are made.
export interface PricePoint {
  time: number;
  value: number;
  /// Dollars traded.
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
  /// USDC at the current price.
  size: bigint;
  coins: bigint;
  /// Value of all coins at the average entry; unknown if the history is not complete.
  entry?: bigint;
  now: bigint;
  /// Undefined if no price of this coin alone would do it.
  liquidation?: bigint;
  /// Since the entry, in USDC.
  gain?: bigint;
}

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
  /// One sentence under the lines, such as "Only $42 of longs fit right now."
  note?: string;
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
