/// Core keeps no entry price: with every new price it books the result and starts again from there. So the entry of a position
/// comes from the user's own fills.

export interface Fill {
  /// Size units, above 0 for a purchase and below 0 for a sale.
  size: bigint;
  /// Core's price: USDC base units for a contract.
  price: bigint;
}

/// How many of the fills (newest first) it takes to explain a position of `size` that began at zero. Undefined if the list is too
/// short and older fills have to be read.
export function fillsNeeded(size: bigint, fills: readonly Fill[]): number | undefined {
  let before = size;
  for (let i = 0; i < fills.length; i++) {
    before -= fills[i].size;
    if (before === 0n || before > 0n !== size > 0n) return i + 1;
  }
  return undefined;
}

/// The average price at which the position of `size` was opened. Adding moves the average, reducing leaves it. Undefined if the
/// fills do not explain the position: Core also cuts a position by a takeover, which is no fill.
export function entryOf(size: bigint, fills: readonly Fill[]): bigint | undefined {
  const needed = size === 0n ? undefined : fillsNeeded(size, fills);
  if (needed === undefined) return undefined;
  let held = 0n;
  let cost = 0n; // of what is held, in price times size units
  let openings = 0;
  for (const f of fills.slice(0, needed).reverse()) {
    const after = held + f.size;
    if (held === 0n || held > 0n === f.size > 0n) {
      cost += abs(f.size) * f.price;
      openings++;
    } else if (after === 0n || after > 0n === held > 0n) {
      cost = (cost * abs(after)) / abs(held);
    } else {
      // It went through zero: the rest is a new position.
      cost = abs(after) * f.price;
      openings = 1;
    }
    held = after;
  }
  if (held === 0n || held > 0n !== size > 0n) return undefined;
  if (held !== size && openings > 1) return undefined;
  return (cost + abs(held) / 2n) / abs(held);
}

const abs = (n: bigint) => (n < 0n ? -n : n);
