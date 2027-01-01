import assert from "node:assert/strict";
import { test } from "node:test";
import { latestSlot, sawSlot } from "./latest.ts";

test("reads know the last transaction of this page for a minute", () => {
  assert.equal(latestSlot(0), undefined);
  sawSlot(7, 1_000);
  assert.equal(latestSlot(1_000), 7);
  // one that was confirmed in an earlier slot does not take it back
  sawSlot(5, 31_000);
  assert.equal(latestSlot(90_999), 7);
  assert.equal(latestSlot(91_000), undefined);
  sawSlot(3, 91_000);
  assert.equal(latestSlot(91_000), 3);
});
