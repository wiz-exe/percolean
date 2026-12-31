/// Numbers as text (docs/SITE.md, "Numbers"). Money is USDC in base units of 10^-6 dollars, coins are base units of 10^-6
/// coins, a price is USDC base units for one contract of 10,000 coins, so `price / 10^10` dollars for one coin and
/// `price * 100,000` base units for all coins. Every amount stays a bigint until here.

const UNIT = 1_000_000n;
/// USDC base units that all coins are worth at a price of 1.
export const VALUE_PER_PRICE = 100_000n;

export const valueOf = (price: bigint): bigint => price * VALUE_PER_PRICE;

function abs(n: bigint): bigint {
  return n < 0n ? -n : n;
}

function grouped(whole: bigint): string {
  return whole.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ",");
}

/// `1,234.50`, rounded towards zero.
function twoDecimals(n: bigint): string {
  const cents = abs(n) / 10_000n;
  return `${grouped(cents / 100n)}.${(cents % 100n).toString().padStart(2, "0")}`;
}

/// Exact money of the user: `$1,234.50`, `-$3.10`, `<$0.01`.
export function dollars(n: bigint): string {
  if (n !== 0n && abs(n) < 10_000n) return n < 0n ? "-<$0.01" : "<$0.01";
  return `${n < 0n ? "-" : ""}$${twoDecimals(n)}`;
}

/// A gain or a loss, always with its sign: `+$12.40`.
export function signedDollars(n: bigint): string {
  return n > 0n ? `+${dollars(n)}` : dollars(n);
}

const STEPS: [bigint, string][] = [
  [1_000_000_000n, "B"],
  [1_000_000n, "M"],
  [1_000n, "K"],
];

/// Three significant digits and a letter: `33.8K`, `1.20M`, `950`.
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

/// Money in three digits: `$33.8K`, `$469`. Under 100 dollars it is exact.
export function compactDollars(n: bigint): string {
  if (abs(n) < 100n * UNIT) return dollars(n);
  return `${n < 0n ? "-" : ""}$${short(n)}`;
}

/// Coins: `1.23M`.
export function compactCoins(n: bigint): string {
  if (abs(n) < UNIT && n !== 0n) return "<1";
  return `${n < 0n ? "-" : ""}${short(n)}`;
}

/// Every digit, for titles: `1,234,567.890001`.
export function exact(n: bigint): string {
  const rest = (abs(n) % UNIT).toString().padStart(6, "0").replace(/0+$/, "");
  return `${n < 0n ? "-" : ""}${grouped(abs(n) / UNIT)}${rest ? `.${rest}` : ""}`;
}

const SMALL = "₀₁₂₃₄₅₆₇₈₉";

/// What one coin costs, with four significant digits: `$0.0₅3384` for 0.000003384 dollars.
export function coinPrice(price: bigint): string {
  // price / 10^10 dollars
  if (price >= 10_000_000_000n) return dollars(price / 10_000n);
  const digits = price.toString().padStart(10, "0");
  const zeros = digits.length - digits.replace(/^0+/, "").length;
  const figures = digits.slice(zeros, zeros + 4).replace(/0+$/, "") || "0";
  if (zeros < 4) return `$0.${"0".repeat(zeros)}${figures}`;
  return `$0.0${[...zeros.toString()].map((d) => SMALL[Number(d)]).join("")}${figures}`;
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

/// What somebody typed, as base units. `undefined` for anything that is not a positive amount with at most six decimals.
export function parseAmount(text: string): bigint | undefined {
  const clean = text.replace(/[,\s$]/g, "");
  if (!/^(\d+\.?\d*|\.\d+)$/.test(clean)) return undefined;
  const [whole, rest = ""] = clean.split(".");
  if (rest.length > 6 || whole.length > 15) return undefined;
  const n = BigInt(whole || "0") * UNIT + BigInt(rest.padEnd(6, "0"));
  return n > 0n ? n : undefined;
}
