import assert from "node:assert/strict";
import { test } from "node:test";
import { documentFrom, placeOf } from "./document.ts";

const CID = "bafybeigdyrzt5sfp7udm7hu76uh7y26nf3efuylqabf3oclgtqy55fbzdi";
const HASH = "a".repeat(64);

test("a file comes from IPFS through one gateway, or from this site", () => {
  assert.equal(placeOf(`ipfs://${CID}`), `https://ipfs.io/ipfs/${CID}`);
  assert.equal(placeOf(`ipfs://ipfs/${CID}/a.png`), `https://ipfs.io/ipfs/${CID}/a.png`);
  assert.equal(placeOf(`https://someone.example/ipfs/${CID}`), `https://ipfs.io/ipfs/${CID}`);
  assert.equal(placeOf(`http://localhost:3000/api/file/${HASH}.webp`), `/api/file/${HASH}.webp`);
});

test("nothing is loaded from anywhere else", () => {
  const strange = [
    "",
    "https://someone.example/picture.png",
    "javascript:alert(1)",
    "data:image/svg+xml,<svg/>",
    `ipfs://${CID}/../../x`,
    `ipfs://${CID}?who=you`,
    "ipfs://short",
    `https://someone.example/api/file/${HASH}.svg`,
    `https://someone.example/api/file/../${HASH}`,
  ];
  for (const uri of strange) assert.equal(placeOf(uri), undefined, uri);
});

test("a document is checked field by field", () => {
  const good = documentFrom({ image: `ipfs://${CID}`, description: " A goose\nthat watches. ", website: "goose.fun", twitter: "@goose", telegram: "t.me/goose" });
  assert.equal(good.picture, `https://ipfs.io/ipfs/${CID}`);
  assert.equal(good.description, "A goose that watches.");
  assert.deepEqual(good.links, { website: "https://goose.fun/", x: "https://x.com/goose", telegram: "https://t.me/goose" });

  const bad = documentFrom({ image: { a: 1 }, description: "\u202e" + "x".repeat(900), website: "javascript:alert(1)", twitter: "https://evil.example/goose", telegram: 5 });
  assert.equal(bad.picture, undefined);
  assert.equal(bad.description?.length, 280);
  assert.deepEqual(bad.links, { website: undefined, x: undefined, telegram: undefined });

  for (const nothing of [null, undefined, 5, "text", []]) assert.equal(documentFrom(nothing).description, undefined);
});
