import assert from "node:assert/strict";
import { test } from "node:test";
import { documentFrom, placeOf, readDocument } from "./document.ts";

const CID = "bafybeigdyrzt5sfp7udm7hu76uh7y26nf3efuylqabf3oclgtqy55fbzdi";
const HASH = "a".repeat(64);

test("a file comes from this site, also one that is on IPFS", () => {
  assert.equal(placeOf(`ipfs://${CID}`), `/api/ipfs/${CID}`);
  assert.equal(placeOf(`ipfs://ipfs/${CID}/a.png`), `/api/ipfs/${CID}/a.png`);
  assert.equal(placeOf(`https://someone.example/ipfs/${CID}`), `/api/ipfs/${CID}`);
  assert.equal(placeOf(`http://localhost:3000/api/file/${HASH}.webp`), `/api/file/${HASH}.webp`);
});

test("nothing is loaded from anywhere else", () => {
  const strange = [
    "",
    "https://someone.example/picture.png",
    "javascript:alert(1)",
    "data:image/svg+xml,<svg/>",
    `ipfs://${CID}/../../x`,
    `ipfs://${CID}/..`,
    `ipfs://${CID}/.`,
    `ipfs://${CID}/a/b.png`,
    `ipfs://${CID}?who=you`,
    "ipfs://short",
    `https://someone.example/api/file/${HASH}.svg`,
    `https://someone.example/api/file/../${HASH}`,
  ];
  for (const uri of strange) assert.equal(placeOf(uri), undefined, uri);
});

test("a document is checked field by field", () => {
  const good = documentFrom({
    image: `ipfs://${CID}`,
    description: " A goose\nthat watches. ",
    website: "goose.fun",
    twitter: "@goose",
    telegram: "t.me/goose",
  });
  assert.equal(good.picture, `/api/ipfs/${CID}`);
  assert.equal(good.description, "A goose that watches.");
  assert.deepEqual(good.links, { website: "https://goose.fun/", x: "https://x.com/goose", telegram: "https://t.me/goose" });

  const bad = documentFrom({
    image: { a: 1 },
    description: "\u202e" + "x".repeat(900),
    website: "javascript:alert(1)",
    twitter: "https://evil.example/goose",
    telegram: 5,
  });
  assert.equal(bad.picture, undefined);
  assert.equal(bad.description?.length, 280);
  assert.deepEqual(bad.links, { website: undefined, x: undefined, telegram: undefined });

  for (const nothing of [null, undefined, 5, "text", []]) assert.equal(documentFrom(nothing).description, undefined);
});

test("a document that is not there can come later, one that makes no sense has nothing in it", async (t) => {
  const asked: unknown[] = [];
  const answers = [new Response("", { status: 502 }), new Response("<html>"), Response.json({ description: "A goose" })];
  t.mock.method(globalThis, "fetch", async (place: unknown) => (asked.push(place), answers.shift()));
  await assert.rejects(readDocument(`ipfs://${CID}`), /502/);
  assert.deepEqual(await readDocument(`ipfs://${CID}`), { links: {} });
  assert.equal((await readDocument(`ipfs://${CID}`)).description, "A goose");
  assert.deepEqual(await readDocument("https://someone.example/a.json"), { links: {} });
  assert.deepEqual(asked, Array(3).fill(`/api/ipfs/${CID}`));
});

test("a picture as the document is not loaded", async (t) => {
  let sent = 0;
  const body = new ReadableStream({ pull: (to) => (sent++, to.enqueue(new Uint8Array(10_000))) }, { highWaterMark: 0 });
  t.mock.method(globalThis, "fetch", async () => new Response(body, { headers: { "content-type": "image/png" } }));
  assert.deepEqual(await readDocument(`ipfs://${CID}`), { links: {} });
  assert.equal(sent, 0);
});
