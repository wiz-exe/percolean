import assert from "node:assert/strict";
import { test } from "node:test";
import { candlesOf, ticks } from "./candles.ts";

const start = { time: 60_010, value: 100, volume: 0 };

test("a candle opens where the last one closed, and quiet intervals are flat", () => {
  const candles = candlesOf(
    [
      { time: 60_020, value: 110, volume: 5 },
      { time: 60_030, value: 90, volume: 7 },
      { time: 60_200, value: 95, volume: 1 },
    ],
    "1m",
    start,
    60_250,
  );
  assert.deepEqual(
    candles.map((c) => [c.time, c.open, c.high, c.low, c.close, c.volume]),
    [
      [60_000, 100, 110, 90, 90, 12],
      [60_060, 90, 90, 90, 90, 0],
      [60_120, 90, 90, 90, 90, 0],
      [60_180, 90, 95, 90, 95, 1],
      [60_240, 95, 95, 95, 95, 0],
    ],
  );
});

test("only the newest candles, and they still open at the right price", () => {
  const points = Array.from({ length: 100 }, (_, i) => ({ time: 60_010 + i * 60, value: 100 + i, volume: 1 }));
  const candles = candlesOf(points, "1m", start, 60_010 + 99 * 60, 10);
  assert.equal(candles.length, 10);
  assert.equal(candles[0].open, 189);
  assert.equal(candles[9].close, 199);
});

test("a coin without a trade has one flat candle or more", () => {
  assert.deepEqual(candlesOf([], "1h", start, 60_020).map((c) => [c.open, c.close]), [[100, 100]]);
});

test("round numbers on the axis", () => {
  assert.deepEqual(ticks(2_900, 3_500), [3_000, 3_200, 3_400]);
  assert.deepEqual(ticks(0, 100), [0, 25, 50, 75, 100]);
  assert.deepEqual(ticks(5, 5), []);
});
