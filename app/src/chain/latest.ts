/// The slot of the last transaction that this page has sent. Reads right after it ask for a node that has seen it. After a minute every
/// node has, and a read that still asked for it would only fail at one that is broken.
const FRESH = 60_000; // ms

let latest = { slot: 0, until: 0 };

export function sawSlot(slot: number, now = Date.now()): void {
  latest = { slot: Math.max(latestSlot(now) ?? 0, slot), until: now + FRESH };
}

export const latestSlot = (now = Date.now()): number | undefined => (now < latest.until ? latest.slot : undefined);
