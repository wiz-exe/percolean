import assert from "node:assert/strict";
import { test } from "node:test";
import { type Metadata, NOBODY } from "percolean-sdk";
import { lasts, namesOf } from "./names.ts";

test("a name that can change is read again, and another one only once", async () => {
  const chain: Record<string, Partial<Metadata>> = {
    fixed: { name: "Fixed", symbol: "FIX", mutable: false },
    open: { name: "Open", symbol: "OPEN", mutable: true },
  };
  const asked: string[][] = [];
  const read = async (mints: string[]) => {
    asked.push(mints);
    return mints.map((mint) => (chain[mint] ? ({ mint: NOBODY, uri: `ipfs://${mint}`, ...chain[mint] } as Metadata) : null));
  };
  const mints = ["fixed", "open", "late"];
  const first = await namesOf(mints, read);
  assert.deepEqual(first.fixed, { name: "Fixed", symbol: "FIX", uri: "ipfs://fixed", mutable: false });
  assert.equal(first.open?.name, "Open");
  assert.equal(first.late, null);

  chain.open = { name: "Another", symbol: "OPEN", mutable: true };
  chain.late = { name: "Late", symbol: "LATE", mutable: false };
  const second = await namesOf(mints, read);
  assert.deepEqual([second.fixed?.name, second.open?.name, second.late?.name], ["Fixed", "Another", "Late"]);
  await namesOf(["fixed", "late"], read);
  assert.deepEqual(asked, [mints, ["open", "late"]]);
});

test("how long a name stands", () => {
  const name = { name: "", symbol: "", uri: "" };
  const [fixed, open] = [{ ...name, mutable: false }, { ...name, mutable: true }];
  assert.equal(lasts({ a: fixed, b: fixed }), Infinity);
  assert.equal(lasts({ a: fixed, b: open }), 60_000);
  assert.equal(lasts({ a: open, b: null }), 20_000);
});
