import assert from "node:assert/strict";
import { test } from "node:test";
import { crackOf, diceOf, plateOf } from "./plate.ts";

const many = Array.from({ length: 400 }, (_, i) => `address ${i}`);

test("an address always gives the same plate, and another address another one", () => {
  assert.deepEqual(plateOf("percolean"), plateOf("percolean"));
  assert.equal(new Set(many.map((a) => JSON.stringify(plateOf(a)))).size, many.length);
  // One letter less or more, in capitals or not.
  assert.notDeepEqual(plateOf("percolean").cells, plateOf("Percolean").cells);
});

test("every path can be drawn and stays on the plate", () => {
  for (const address of many) {
    const { cells, sectors, hand, rings, band } = plateOf(address);
    assert.equal(hand.length, sectors);
    for (const cell of cells) {
      assert.ok(cell.line.length > 200);
      for (const path of Object.values(cell)) {
        assert.match(path, /^(M-?[\d.]+ -?[\d.]+(l-?[\d.]+ -?[\d.]+)+z)*$/);
        // Every shape starts within the radius, and the painting does not reach into the picture.
        for (const [, x, y] of path.matchAll(/M(-?[\d.]+) (-?[\d.]+)/g)) {
          const far = Math.hypot(Number(x), Number(y));
          assert.ok(far < 93 && far > 50, `${address}: ${far}`);
        }
      }
    }
    for (const [radius, width] of band ? [...rings, band] : rings) assert.ok(radius + width / 2 < 93 && radius - width / 2 > 50);
    assert.match(crackOf(address), /^(M-?[\d.]+ -?[\d.]+(L-?[\d.]+ -?[\d.]+)+){3}$/);
  }
});

test("a plate stays small", () => {
  const sizes = many.map((a) => JSON.stringify(plateOf(a)).length);
  assert.ok(Math.max(...sizes) < 25_000, `${Math.max(...sizes)}`);
});

test("chance is even", () => {
  const chance = diceOf("even");
  const counts = new Array<number>(10).fill(0);
  for (let i = 0; i < 20_000; i++) counts[Math.floor(chance() * 10)]++;
  for (const n of counts) assert.ok(Math.abs(n - 2_000) < 200, counts.join(" "));
});
