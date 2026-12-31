import assert from "node:assert/strict";
import { test } from "node:test";
import { checkText, documentOf, EMPTY, linkOf } from "./launch.ts";

const good = { ...EMPTY, name: " Goose  Coin ", symbol: "goose" };

test("names and symbols", () => {
  assert.deepEqual(checkText(good), { text: { ...EMPTY, name: "Goose Coin", symbol: "GOOSE" } });
  const field = (change: object) => {
    const r = checkText({ ...good, ...change });
    return "problem" in r ? r.field : "fine";
  };
  assert.equal(field({ name: " " }), "name");
  assert.equal(field({ name: "x".repeat(32) }), "fine");
  assert.equal(field({ name: "x".repeat(33) }), "name");
  assert.equal(field({ name: "ğ".repeat(17) }), "name"); // 34 bytes
  assert.equal(field({ name: "a\u202eb" }), "name");
  assert.equal(field({ symbol: "" }), "symbol");
  assert.equal(field({ symbol: "A B" }), "symbol");
  assert.equal(field({ symbol: "ABCDEFGHIJ" }), "fine");
  assert.equal(field({ symbol: "ABCDEFGHIJK" }), "symbol");
  assert.equal(field({ description: "d".repeat(280) }), "fine");
  assert.equal(field({ description: "d".repeat(281) }), "description");
  assert.equal(field({ website: "no address" }), "website");
});

test("links", () => {
  assert.equal(linkOf("x", "@goose"), "https://x.com/goose");
  assert.equal(linkOf("x", "x.com/goose"), "https://x.com/goose");
  assert.equal(linkOf("x", "https://twitter.com/goose"), "https://twitter.com/goose");
  assert.equal(linkOf("x", "https://evil.com/goose"), undefined);
  assert.equal(linkOf("x", "https://x.com.evil.com/goose"), undefined);
  assert.equal(linkOf("telegram", "t.me/goose"), "https://t.me/goose");
  assert.equal(linkOf("website", "http://goose.fun"), "https://goose.fun/");
  assert.equal(linkOf("website", "javascript:alert(1)"), undefined);
  assert.equal(linkOf("website", "https://user:pass@goose.fun"), undefined);
  assert.equal(linkOf("website", "localhost"), undefined);
});

test("the document has only what was given", () => {
  assert.deepEqual(documentOf({ ...EMPTY, name: "Goose", symbol: "GOOSE", x: "https://x.com/goose" }, "ipfs://p", "https://s"), {
    name: "Goose",
    symbol: "GOOSE",
    description: "",
    image: "ipfs://p",
    twitter: "https://x.com/goose",
    createdOn: "https://s",
  });
});
