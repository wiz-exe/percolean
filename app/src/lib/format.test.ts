import assert from "node:assert/strict";
import { test } from "node:test";
import {
  age, change, coinPrice, compactCoins, compactDollars, dollars, exact, parseAmount, percent, shortAddress, signedDollars, valueOf,
} from "./format.ts";

test("money of the user", () => {
  assert.equal(dollars(1_234_500_000n), "$1,234.50");
  assert.equal(dollars(0n), "$0.00");
  assert.equal(dollars(9_999n), "<$0.01");
  assert.equal(dollars(10_000n), "$0.01");
  assert.equal(dollars(-3_100_000n), "-$3.10");
  assert.equal(signedDollars(12_400_000n), "+$12.40");
  assert.equal(signedDollars(-12_400_000n), "-$12.40");
});

test("large amounts", () => {
  assert.equal(compactDollars(valueOf(33_838n)), "$3.38K");
  assert.equal(compactDollars(valueOf(338_380n)), "$33.8K");
  assert.equal(compactDollars(valueOf(3_383_800n)), "$338K");
  assert.equal(compactDollars(1_200_000_000_000n), "$1.20M");
  assert.equal(compactDollars(999_990_000n), "$999");
  assert.equal(compactDollars(99_990_000n), "$99.99");
  assert.equal(compactDollars(10n ** 17n), "$100B");
  assert.equal(compactCoins(1_234_567_890_000n), "1.23M");
  assert.equal(compactCoins(950_000_000n), "950");
  assert.equal(compactCoins(5n), "<1");
  assert.equal(exact(1_234_567_890_001n), "1,234,567.890001");
  assert.equal(exact(5_000_000n), "5");
});

test("the price of one coin", () => {
  assert.equal(coinPrice(33_838n), "$0.0₅3383"); // 0.0000033838 dollars
  assert.equal(coinPrice(29_785n), "$0.0₅2978");
  assert.equal(coinPrice(50_000_000n), "$0.005");
  assert.equal(coinPrice(12_345_000_000n), "$1.23");
  assert.equal(coinPrice(1n), "$0.0₉1");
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
  assert.equal(parseAmount("1,000.5"), 1_000_500_000n);
  assert.equal(parseAmount("$20"), 20_000_000n);
  assert.equal(parseAmount(".25"), 250_000n);
  for (const bad of ["", "0", "-1", "1.1234567", "abc", "1.2.3", "."]) assert.equal(parseAmount(bad), undefined, bad);
});
