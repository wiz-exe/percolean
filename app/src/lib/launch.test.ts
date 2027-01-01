import assert from "node:assert/strict";
import { test } from "node:test";
import { checkText, documentOf, EMPTY, linkOf, readable } from "./launch.ts";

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

const isTaken = (change: object) => "text" in checkText({ ...good, ...change });

test("nothing in a name is hidden", () => {
  const hidden = [
    ...[0x0000, 0x001b, 0x007f, 0x0085, 0x00ad, 0x034f, 0x061c, 0x115f, 0x1160, 0x17b4, 0x180e, 0x200b, 0x200c, 0x200d, 0x200e],
    ...[0x202e, 0x2060, 0x2066, 0x2800, 0x3164, 0xfe0f, 0xffa0, 0xfff9, 0xe0041, 0xe0100],
  ].map((code) => String.fromCodePoint(code));
  for (const one of hidden) {
    const code = `U+${one.codePointAt(0)!.toString(16)}`;
    for (const text of [one, `GO${one}OSE`, `${one}\u{1fabf}`, `1${one}`]) {
      assert.ok(!isTaken({ name: text }), code);
      assert.ok(!isTaken({ symbol: text }), code);
      assert.equal(readable(text), text.replace(one, ""), code);
    }
  }
  for (const name of ["Goose 2", "Gänsemarsch", "Кот", "鹅", "إوزة", "नमस्ते", "กาแฟ"]) {
    assert.ok(isTaken({ name }), name);
    assert.equal(readable(name), name);
  }
});

test("an emoji may be made of several signs", () => {
  for (const one of [
    "\u{1fabf}", // a goose
    "\u2764\ufe0f", // a red heart
    "\u{1f468}\u200d\u{1f469}\u200d\u{1f467}", // a family
    "\u{1f3c3}\u{1f3fd}\u200d\u2640\ufe0f", // a running woman with a tone of skin
    "\u{1f3f3}\ufe0f\u200d\u{1f308}", // a flag
  ]) {
    assert.ok(isTaken({ name: `Goose ${one}` }), one);
    assert.equal(readable(`Goose ${one}`), `Goose ${one}`);
  }
  // the signs that join it stand nowhere else, not even twice
  for (const [text, shown] of [
    ["\u{1fabf}\u200d", "\u{1fabf}"],
    ["\u{1fabf}\ufe0f\ufe0f", "\u{1fabf}\ufe0f"],
    ["\u{1fabf}\u200d\u200d\u{1fabf}", "\u{1fabf}\u{1fabf}"],
    ["\u{1fabf}\u200dx", "\u{1fabf}x"],
  ]) {
    assert.ok(!isTaken({ name: text }));
    assert.equal(readable(text), shown);
  }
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
  // a megabyte of foreign letters as the host: to parse it took half a minute, and the server did nothing else
  const began = performance.now();
  const letters = Array.from({ length: 300_000 }, (_, n) => String.fromCodePoint(0x4e00 + (n % 20_000))).join("");
  assert.equal(linkOf("website", `${letters}.fun`), undefined);
  assert.ok(performance.now() - began < 2_000);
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
