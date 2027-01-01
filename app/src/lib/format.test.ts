import assert from "node:assert/strict";
import { test } from "node:test";
import {
  age,
  change,
  compactCoins,
  dollars,
  exact,
  exactSol,
  figure,
  parseCoins,
  parseSol,
  percent,
  plainCoins,
  plainSol,
  shortAddress,
  signedSol,
  sol,
  valueOf,
} from "./format.ts";

const SOL = 1_000_000_000n;

test("an amount of SOL has three digits that say something", () => {
  for (const [lamports, text] of [
    [0n, "0 SOL"],
    [1n, "<0.000001 SOL"],
    [999n, "<0.000001 SOL"],
    [1_000n, "0.000001 SOL"],
    [12_345n, "0.000012 SOL"],
    [10_000_000n, "0.01 SOL"],
    [41_299_999n, "0.0412 SOL"],
    [599_999_999n, "0.599 SOL"],
    [1_000_000_000n, "1 SOL"],
    [1_009_999_999n, "1 SOL"],
    [1_234_567_890n, "1.23 SOL"],
    [12_400_000_000n, "12.4 SOL"],
    [27_707_700_000n, "27.7 SOL"],
    [100_999_999_999n, "100 SOL"],
    [1_240n * SOL + 999_999_999n, "1,240 SOL"],
    [999_999n * SOL, "999,999 SOL"],
    [1_240_000n * SOL, "1.24M SOL"],
    [10n ** 18n, "1.00B SOL"],
  ] as const) {
    assert.equal(sol(lamports), text);
    if (lamports > 0n) assert.equal(sol(-lamports), `-${text}`);
  }
  assert.equal(figure(41_200_000n), "0.0412");
  assert.equal(signedSol(41_200_000n), "+0.0412 SOL");
  assert.equal(signedSol(-41_200_000n), "-0.0412 SOL");
  assert.equal(signedSol(0n), "0 SOL");
});

test("what all coins are worth, in SOL and in dollars", () => {
  assert.equal(sol(valueOf(277_077n)), "27.7 SOL");
  assert.equal(sol(valueOf(4_069_371n)), "406 SOL");
  assert.equal(dollars(valueOf(277_077n), 200), "$5.54K");
  assert.equal(dollars(valueOf(4_069_371n), 200.5), "$81.5K");
  assert.equal(dollars(6_000n * SOL, 200), "$1.20M");
  assert.equal(dollars(2n * SOL, 200), "$400");
  assert.equal(dollars(1_000_000n, 200), "<$1");
  assert.equal(dollars(0n, 200), "$0");
});

test("every digit, to read and to type", () => {
  assert.equal(exactSol(1_234_500_000_001n), "1,234.500000001 SOL");
  assert.equal(exactSol(250_000_000n), "0.25 SOL");
  assert.equal(plainSol(1_234_500_000_001n), "1234.500000001");
  assert.equal(exact(1_234_567_890_001n), "1,234,567.890001");
  assert.equal(exact(5_000_000n), "5");
  assert.equal(plainCoins(1_234_567_890_001n), "1234567.890001");
  assert.equal(plainCoins(-500_000n), "-0.5");
  for (const n of [1n, 10n, 987_654_321n, 10n ** 9n, 123n * 10n ** 9n]) {
    assert.equal(parseSol(plainSol(n)), n);
    assert.equal(parseCoins(plainCoins(n)), n);
  }
});

test("coins", () => {
  assert.equal(compactCoins(1_234_567_890_000n), "1.23M");
  assert.equal(compactCoins(950_000_000n), "950");
  assert.equal(compactCoins(5n), "<1");
  assert.equal(compactCoins(0n), "0");
});

test("changes and times", () => {
  assert.equal(percent(change(100n, 104n)), "+4%");
  assert.equal(percent(change(1_000n, 1_042n)), "+4.2%");
  assert.equal(percent(change(100n, 69n)), "-31%");
  assert.equal(percent(0), "0%");
  assert.equal(percent(8.9), "+890%");
  assert.equal(percent(11.2), "12x");
  assert.equal(percent(0.5, false), "50%");
  assert.deepEqual([3, 40, 720, 10_800, 180_000].map(age), ["now", "40s", "12m", "3h", "2d"]);
  assert.equal(shortAddress("9jqoQNpzc8Ci3L1pZJyvN6Dfb5LCkj33AXxz4o3mjd28"), "9jqo…jd28");
});

test("what somebody types", () => {
  assert.equal(parseSol("1000.5"), 1_000_500_000_000n);
  assert.equal(parseSol("0.000000001"), 1n);
  assert.equal(parseSol(".25"), 250_000_000n);
  assert.equal(parseCoins(".25"), 250_000n);
  for (const bad of ["", "0", "-1", "$1", "1.1234567891", "abc", "1.2.3", "."]) assert.equal(parseSol(bad), undefined, bad);
  assert.equal(parseSol("1.1234567"), 1_123_456_700n);
  assert.equal(parseCoins("1.1234567"), undefined);
  // a key that somebody holds down
  assert.equal(parseSol("999999999.999999999"), 10n ** 18n - 1n);
  assert.equal(parseSol("1000000000"), undefined);
});

test("a comma is a decimal sign, and one sign is all that an amount has", () => {
  assert.equal(parseSol("2,50"), 2_500_000_000n);
  assert.equal(parseSol("0,5"), 500_000_000n);
  assert.equal(parseSol(",25"), 250_000_000n);
  // too little instead of too much for somebody who means a thousand
  assert.equal(parseSol("1,000"), SOL);
  for (const bad of ["1,000.5", "1.000,5", "1,000,000", "1,2,3", "1..2", ",", ",."]) assert.equal(parseSol(bad), undefined, bad);
});
