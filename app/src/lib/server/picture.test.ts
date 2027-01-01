import assert from "node:assert/strict";
import { test } from "node:test";
import { checkPicture } from "./picture.ts";

type Part = string | readonly number[] | Uint8Array;
const raw = (part: Part) => (typeof part === "string" ? Buffer.from(part, "latin1") : Buffer.from(part));
const join = (...parts: Part[]) => new Uint8Array(Buffer.concat(parts.map(raw)));
/// The lowest byte first.
const number = (value: number, bytes: number) => Array.from({ length: bytes }, (_, n) => Math.floor(value / 256 ** n) % 256);
const times = (count: number, part: Part) => join(...Array.from({ length: count }, () => part));

/// Every picture here has 40 by 30 pixels, if it is not said otherwise. Only its structure is real.
const image = (...place: [left: number, top: number, width: number, height: number]) =>
  join([0x2c], ...place.map((n) => number(n, 2)), [0, 2, 1, 0x44, 0]);
const gif = (...images: Part[]) => join("GIF89a", number(40, 2), number(30, 2), [0, 0, 0], ...images, [0x3b]);

const chunk = (type: string, content: Part) => join(type, number(content.length, 4), content, times(content.length % 2, [0]));
const webp = (...chunks: Part[]) => {
  const all = join("WEBP", ...chunks);
  return join("RIFF", number(all.length, 4), all);
};
const canvas = chunk("VP8X", [0, 0, 0, 0, ...number(39, 3), ...number(29, 3)]);
const lossy = (width: number, height: number) => chunk("VP8 ", [0, 0, 0, 0x9d, 1, 0x2a, ...number(width, 2), ...number(height, 2)]);
const lossless = (width: number, height: number) => chunk("VP8L", [0x2f, ...number(width - 1 + (height - 1) * 2 ** 14, 4), 0, 0, 0, 0]);

const block = (type: string, content: number[]) => join(number(content.length, 4).reverse(), type, content, [0, 0, 0, 0]);
const png = (...blocks: Part[]) =>
  join("\x89PNG\r\n\x1a\n", block("IHDR", [0, 0, 0, 40, 0, 0, 0, 30, 8, 6, 0, 0, 0]), ...blocks, block("IDAT", [1]), block("IEND", []));
const frames = (count: number) => block("acTL", [...number(count, 4).reverse(), 0, 0, 0, 0]);

const scan = [0xff, 0xda, 0, 8, 1, 1, 0, 1, 63, 0, 0xff, 0, 0x55];
const jpeg = (scans: number) => join([0xff, 0xd8, 0xff, 0xc2, 0, 11, 8, 0, 30, 0, 40, 1, 1, 0x11, 0], times(scans, scan), [0xff, 0xd9]);

const is = (type: string, file: Uint8Array) => assert.deepEqual(checkPicture(file), { type: `image/${type}`, width: 40, height: 30 });
const isNot = (why: RegExp, file: Uint8Array) => assert.match(String(checkPicture(file)), why);

test("the size of a picture", () => {
  is("gif", gif(image(0, 0, 40, 30)));
  is("png", png());
  is("jpeg", jpeg(1));
  is("webp", webp(lossy(40, 30)));
  is("webp", webp(lossless(40, 30)));
  is("webp", webp(canvas, chunk("ALPH", [1, 2, 3]), lossy(40, 30), chunk("EXIF", [1])));
  isNot(/not a PNG/, join("<svg xmlns='http://www.w3.org/2000/svg'/>"));
});

test("an image of a GIF has to lie on its screen, or a browser makes the screen larger", () => {
  is("gif", gif(image(0, 0, 40, 30), image(39, 29, 1, 1)));
  for (const one of [image(0, 0, 23_000, 23_000), image(0, 0, 41, 30), image(0, 0, 40, 31), image(1, 0, 40, 30), image(0, 1, 40, 30)]) {
    isNot(/damaged/, gif(one));
    isNot(/damaged/, gif(image(0, 0, 40, 30), one));
  }
});

test("a still WebP is as large as its canvas", () => {
  for (const pixels of [lossy, lossless]) {
    is("webp", webp(canvas, pixels(40, 30)));
    isNot(/damaged/, webp(canvas, pixels(16_383, 16_383)));
    isNot(/damaged/, webp(canvas, pixels(40, 29)));
  }
  // the first chunk is longer than usual, and its end looks like a chunk around all that follows
  const large = lossy(4_000, 4_000);
  isNot(/damaged/, webp(chunk("VP8X", join(canvas.subarray(8), "JUNK", number(large.length, 4))), large));
  isNot(/damaged/, webp(canvas, "VP8 ", number(4_000, 4)));
});

test("an animation has at most 300 frames", () => {
  const inWebp = chunk("ANMF", times(16, [0]));
  const inPng = block("fcTL", [0]);
  is("gif", gif(times(300, image(0, 0, 40, 30))));
  is("webp", webp(canvas, times(300, inWebp)));
  is("png", png(frames(300), times(300, inPng)));
  isNot(/300 frames/, gif(times(301, image(0, 0, 40, 30))));
  isNot(/300 frames/, webp(canvas, times(301, inWebp)));
  isNot(/300 frames/, png(frames(301)));
  isNot(/300 frames/, png(frames(2 ** 32 - 1)));
  // it says two and has more
  isNot(/300 frames/, png(frames(2), times(301, inPng)));
});

test("a JPEG has at most 50 scans, or a small file keeps a browser busy for minutes", () => {
  is("jpeg", jpeg(50));
  isNot(/damaged/, jpeg(51));
});
