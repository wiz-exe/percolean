/// Numbers as text (docs/SITE.md, "Numbers"). Money is SOL in lamports of 10^-9 SOL, coins are base units of 10^-6 coins, and a price is
/// lamports for one contract of 10,000 coins, so `price * 100,000` lamports for all coins. Every amount stays a bigint until here.

const SOL = 1_000_000_000n;
const UNIT = 1_000_000n;
/// Lamports that all coins are worth at a price of 1.
const VALUE_PER_PRICE = 100_000n;

export const valueOf = (price: bigint): bigint => price * VALUE_PER_PRICE;

const abs = (n: bigint): bigint => (n < 0n ? -n : n);

function grouped(whole: bigint): string {
  return whole.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ",");
}

const STEPS: [bigint, string][] = [
  [1_000_000_000n, "B"],
  [1_000_000n, "M"],
  [1_000n, "K"],
];

/// Three digits and a letter, towards zero: `33.8K`, `1.20M`, `950`. For amounts in units of 10^-6.
function short(n: bigint): string {
  const whole = abs(n) / UNIT;
  for (const [size, letter] of STEPS) {
    if (whole < size) continue;
    const hundredths = (abs(n) * 100n) / (size * UNIT);
    const digits = hundredths >= 10_000n ? 0 : hundredths >= 1_000n ? 1 : 2;
    const cut = digits === 0 ? hundredths / 100n : digits === 1 ? hundredths / 10n : hundredths;
    const text = cut.toString().padStart(digits + 1, "0");
    return `${digits ? `${text.slice(0, -digits)}.${text.slice(-digits)}` : text}${letter}`;
  }
  return grouped(whole);
}

/// An amount of SOL without its name, in three digits and towards zero: `0.0412`, `12.4`. Whole numbers up to a million keep all digits:
/// `1,240`. Nobody needs more than six decimals.
export function figure(n: bigint): string {
  const sign = n < 0n ? "-" : "";
  const whole = abs(n) / SOL;
  if (whole >= UNIT) return sign + short(abs(n) / 1_000n);
  if (n !== 0n && abs(n) < 1_000n) return `${sign}<0.000001`;
  const rest = (abs(n) % SOL).toString().padStart(9, "0");
  const first = whole > 0n ? 3 - whole.toString().length : rest.search(/[1-9]/) + 3;
  const decimals = rest.slice(0, Math.min(Math.max(first, 0), 6)).replace(/0+$/, "");
  return `${sign}${grouped(whole)}${decimals && `.${decimals}`}`;
}

/// `0.0412 SOL`
export const sol = (n: bigint): string => `${figure(n)} SOL`;

/// A gain or a loss, always with its sign: `+0.0412 SOL`.
export const signedSol = (n: bigint): string => (n > 0n ? "+" : "") + sol(n);

/// Every digit, without commas, as somebody would type it.
function plain(n: bigint, decimals: number): string {
  const digits = abs(n).toString().padStart(decimals + 1, "0");
  const rest = digits.slice(-decimals).replace(/0+$/, "");
  return `${n < 0n ? "-" : ""}${digits.slice(0, -decimals)}${rest && `.${rest}`}`;
}
export const plainSol = (n: bigint): string => plain(n, 9);
export const plainCoins = (n: bigint): string => plain(n, 6);

const withCommas = (text: string): string => text.replace(/\d+/, (whole) => grouped(BigInt(whole)));

/// Every digit, for titles and for what somebody has typed: `1,234.500000001 SOL`, `1,234,567.890001`.
export const exactSol = (n: bigint): string => `${withCommas(plainSol(n))} SOL`;
export const exact = (n: bigint): string => withCommas(plainCoins(n));

/// The same money in dollars, in three digits: `$5.54K`. `usd` is what one SOL costs.
export function dollars(n: bigint, usd: number): string {
  const amount = BigInt(Math.round((Number(n) / 1e3) * usd));
  return amount < UNIT && n > 0n ? "<$1" : `$${short(amount)}`;
}

/// Coins: `1.23M`.
export function compactCoins(n: bigint): string {
  if (abs(n) < UNIT && n !== 0n) return "<1";
  return `${n < 0n ? "-" : ""}${short(n)}`;
}

/// `+4.2%`, `-31%`, `0%`, and `12x` for more than ten times as much. `ratio` is the change as a number: 0.042.
export function percent(ratio: number, signed = true): string {
  if (signed && ratio >= 9) return `${Math.round(ratio + 1).toLocaleString("en-US")}x`;
  const p = ratio * 100;
  const text = Math.abs(p) >= 10 ? Math.round(Math.abs(p)).toString() : (Math.round(Math.abs(p) * 10) / 10).toString();
  if (text === "0") return "0%";
  return `${p < 0 ? "-" : signed ? "+" : ""}${text}%`;
}

/// How far `b` is from `a`, as a number for `percent`.
export function change(a: bigint, b: bigint): number {
  return a === 0n ? 0 : Number(((b - a) * 1_000_000n) / a) / 1_000_000;
}

/// `now`, `40s`, `12m`, `3h`, `2d`.
export function age(seconds: number): string {
  if (seconds < 5) return "now";
  if (seconds < 60) return `${Math.floor(seconds)}s`;
  if (seconds < 3_600) return `${Math.floor(seconds / 60)}m`;
  if (seconds < 86_400) return `${Math.floor(seconds / 3_600)}h`;
  return `${Math.floor(seconds / 86_400)}d`;
}

export function shortAddress(address: string): string {
  return `${address.slice(0, 4)}…${address.slice(-4)}`;
}

/// What somebody typed, as base units. A comma is a decimal sign like a dot, because many phones have no dot on that keypad. Undefined for
/// anything that is not a positive amount with at most this many decimals. There are fewer than a billion SOL, and no more coins of a kind.
function parse(text: string, decimals: number): bigint | undefined {
  const clean = text.replace(/\s/g, "").replaceAll(",", ".");
  if (!/^(\d+\.?\d*|\.\d+)$/.test(clean)) return undefined;
  const [whole, rest = ""] = clean.split(".");
  if (rest.length > decimals || whole.length > 9) return undefined;
  const n = BigInt(whole + rest.padEnd(decimals, "0"));
  return n > 0n ? n : undefined;
}
export const parseSol = (text: string): bigint | undefined => parse(text, 9);
export const parseCoins = (text: string): bigint | undefined => parse(text, 6);
