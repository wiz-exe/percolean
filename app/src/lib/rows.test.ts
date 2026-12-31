import assert from "node:assert/strict";
import { test } from "node:test";
import { decodeConfig, eventOf, NOBODY, type PadEvent, priceOf, type Seen, SUPPLY, type Traded } from "percolean-sdk";
import { bank, records, stories } from "../../../sdk/test/vectors.ts";
import { exact, valueOf } from "./format.ts";
import { fillsOf, pointsOf, rowOf, termsOf, tradesOf } from "./rows.ts";

/// States and events as the real programs have written them.

const config = decodeConfig(records.find((r) => r.kind === "Config")!.data);
const NAME = { mint: "", name: "Coin", symbol: "COIN" };

const events: Seen[] = stories
  .flatMap((s) => s.steps)
  .flatMap((step) => step.events)
  .flatMap((numbers) => {
    const event = eventOf(numbers.map((n) => BigInt(String(n).replace(/n$/, ""))), NOBODY);
    return event ? [event] : [];
  })
  .map((event: PadEvent, n) => ({ ...event, coin: NOBODY, signature: `s${n}`, index: 0, slot: n, time: 1_000 + n }) as Seen);

test("a coin of the list", () => {
  const states = stories.flatMap((s) => s.states.filter((_, n) => n % 40 === 0).map(bank)).flatMap((b) => b.coins);
  assert.ok(states.length > 20, `${states.length}`);
  for (const state of states) {
    const row = rowOf(state, NAME, config, 5);
    assert.equal(row.value, valueOf(priceOf(state.coin)));
    assert.ok(row.sold >= 0 && row.sold <= 1, `${row.sold}`);
    assert.ok([2, 3, 5].includes(row.leverage));
    assert.equal(row.closed, state.maker === null || state.market?.status !== 0);
    assert.ok(row.longs.open >= 0n && row.shorts.open >= 0n && row.longs.room >= 0n && row.shorts.room >= 0n);
    assert.equal(row.launched, 5);
  }
});

test("trades are shown newest first, and nothing but trades", () => {
  const rows = tradesOf(events);
  assert.ok(rows.length > 50, `${rows.length}`);
  assert.ok(rows.length < events.length);
  for (let n = 1; n < rows.length; n++) assert.ok(rows[n]!.time < rows[n - 1]!.time);
  for (const row of rows) assert.ok(row.value > 0n && row.coins > 0n && row.dollars >= 0n, JSON.stringify(row, (_, v) => (typeof v === "bigint" ? `${v}` : v)));
});

test("the chart follows the price after every event", () => {
  const points = pointsOf(events);
  assert.ok(points.length > 50);
  for (let n = 1; n < points.length; n++) assert.ok(points[n]!.time >= points[n - 1]!.time);
  for (const p of points) assert.ok(p.value > 0 && p.volume >= 0 && Number.isFinite(p.value));
});

test("a block without a time yet is as late as the one before it", () => {
  const [a, b] = events.filter((e) => "after" in e && e.after > 0n);
  const points = pointsOf([{ ...a!, time: 77 }, { ...b!, time: undefined }] as unknown as Seen[]);
  assert.deepEqual(points.map((p) => p.time), [77, 77]);
  assert.equal(pointsOf([{ ...b!, time: undefined }] as unknown as Seen[]).length, 0);
});

test("longs and shorts as fills", () => {
  const trades = events.filter((e): e is Seen<Traded> => "coins" in e && !["buy", "sell"].includes(e.kind));
  const fills = fillsOf(trades, NOBODY.toBase58());
  assert.equal(fills.length, trades.length);
  assert.equal(fillsOf(trades, "another").length, 0);
  trades.reverse().forEach((e, n) => assert.equal(fills[n]!.size > 0n, e.kind === "long" || e.kind === "close short"));
});

test("what every coin has in common", () => {
  const terms = new Map(termsOf(config).map((l) => [l.name, l.value]));
  assert.equal(terms.get("Coins"), exact(SUPPLY));
  assert.equal(terms.size, 6);
  for (const value of terms.values()) assert.ok(/^[\d,.]+%?$/.test(value), value);
});
