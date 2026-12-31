import assert from "node:assert/strict";
import { test } from "node:test";
import { entryOf, fillsNeeded, type Fill } from "./entry.ts";

const fills = (...oldestFirst: [bigint, bigint][]): Fill[] => oldestFirst.map(([size, price]) => ({ size, price })).reverse();

test("one fill is the entry", () => {
  assert.equal(entryOf(100n, fills([100n, 30_000n])), 30_000n);
  assert.equal(entryOf(-100n, fills([-100n, 30_000n])), 30_000n);
});

test("adding moves the average, reducing leaves it", () => {
  assert.equal(entryOf(200n, fills([100n, 30_000n], [100n, 40_000n])), 35_000n);
  assert.equal(entryOf(50n, fills([100n, 30_000n], [100n, 40_000n], [-150n, 90_000n])), 35_000n);
});

test("an older position does not count", () => {
  const all = fills([500n, 1n], [-500n, 2n], [-100n, 30_000n]);
  assert.equal(fillsNeeded(-100n, all), 1);
  assert.equal(entryOf(-100n, all), 30_000n);
});

test("through zero in one fill", () => {
  assert.equal(entryOf(-50n, fills([100n, 30_000n], [-150n, 40_000n])), 40_000n);
});

test("more has to be read", () => {
  assert.equal(fillsNeeded(200n, fills([100n, 30_000n])), undefined);
  assert.equal(entryOf(200n, fills([100n, 30_000n])), undefined);
  assert.equal(entryOf(0n, fills([100n, 30_000n])), undefined);
});

test("a position that Core has cut", () => {
  // Opened with 100, a takeover took 40: one opening, so the price is still known.
  assert.equal(entryOf(60n, fills([100n, 30_000n])), 30_000n);
  // With two openings nobody knows which part was left when the second came.
  assert.equal(entryOf(80n, fills([100n, 30_000n], [50n, 40_000n])), undefined);
});
