/// A stored picture has to be a picture, not a picture's first bytes in front of something else. So the file is walked: the
/// structure of its format has to hold, its size has to be sane, and nothing may follow its end.

const EDGE = 2_048;

export interface Picture {
  type: "image/png" | "image/jpeg" | "image/gif" | "image/webp";
  width: number;
  height: number;
}

const NOT_ONE = "The file is not a PNG, JPEG, GIF or WebP picture.";
const BROKEN = "The picture is damaged. Export it again and retry.";

function u32be(b: Uint8Array, i: number): number {
  return ((b[i] << 24) >>> 0) + (b[i + 1] << 16) + (b[i + 2] << 8) + b[i + 3];
}
function u16be(b: Uint8Array, i: number): number {
  return (b[i] << 8) | b[i + 1];
}
function u16le(b: Uint8Array, i: number): number {
  return b[i] | (b[i + 1] << 8);
}
function u24le(b: Uint8Array, i: number): number {
  return b[i] | (b[i + 1] << 8) | (b[i + 2] << 16);
}
function u32le(b: Uint8Array, i: number): number {
  return (b[i] | (b[i + 1] << 8) | (b[i + 2] << 16) | ((b[i + 3] << 24) >>> 0)) >>> 0;
}
function ascii(b: Uint8Array, i: number, n: number): string {
  return String.fromCharCode(...b.subarray(i, i + n));
}

function sized(type: Picture["type"], width: number, height: number): Picture | string {
  if (width < 1 || height < 1) return BROKEN;
  if (width > EDGE || height > EDGE) return `The picture has ${width} by ${height} pixels. At most ${EDGE} on each side.`;
  return { type, width, height };
}

/// Chunks from the signature to IEND, which has to be the last byte.
function png(b: Uint8Array): Picture | string {
  if (b.length < 33 || ascii(b, 12, 4) !== "IHDR") return BROKEN;
  const width = u32be(b, 16);
  const height = u32be(b, 20);
  let at = 8;
  for (;;) {
    if (at + 12 > b.length) return BROKEN;
    const len = u32be(b, at);
    const type = ascii(b, at + 4, 4);
    const next = at + 12 + len;
    if (next > b.length) return BROKEN;
    if (type === "IEND") return next === b.length ? sized("image/png", width, height) : BROKEN;
    at = next;
  }
}

/// Sub-blocks: a size byte, that many bytes, until a zero size.
function skipSubBlocks(b: Uint8Array, at: number): number {
  for (;;) {
    if (at >= b.length) return -1;
    const n = b[at];
    at += 1;
    if (n === 0) return at;
    at += n;
  }
}

/// Header, screen descriptor and color table, then images and extensions
/// up to the 0x3B trailer, which has to be the last byte.
function gif(b: Uint8Array): Picture | string {
  if (b.length < 14 || !/^GIF8[79]a$/.test(ascii(b, 0, 6))) return BROKEN;
  const width = u16le(b, 6);
  const height = u16le(b, 8);
  const flags = b[10];
  let at = 13;
  if (flags & 0x80) at += 3 * (1 << ((flags & 0x07) + 1));
  for (;;) {
    if (at >= b.length) return BROKEN;
    const block = b[at];
    if (block === 0x3b) return at + 1 === b.length ? sized("image/gif", width, height) : BROKEN;
    if (block === 0x21) {
      at = skipSubBlocks(b, at + 2);
    } else if (block === 0x2c) {
      if (at + 10 > b.length) return BROKEN;
      const local = b[at + 9];
      at += 10;
      if (local & 0x80) at += 3 * (1 << ((local & 0x07) + 1));
      // LZW minimum code size, then the image data
      at = skipSubBlocks(b, at + 1);
    } else {
      return BROKEN;
    }
    if (at < 0) return BROKEN;
  }
}

/// RIFF size has to cover the file exactly; dimensions from the first chunk.
function webp(b: Uint8Array): Picture | string {
  if (b.length < 30 || u32le(b, 4) + 8 !== b.length) return BROKEN;
  const chunk = ascii(b, 12, 4);
  if (chunk === "VP8X") return sized("image/webp", u24le(b, 24) + 1, u24le(b, 27) + 1);
  if (chunk === "VP8L") {
    if (b[20] !== 0x2f) return BROKEN;
    const bits = u32le(b, 21);
    return sized("image/webp", (bits & 0x3fff) + 1, ((bits >>> 14) & 0x3fff) + 1);
  }
  if (chunk === "VP8 ") {
    if (b[23] !== 0x9d || b[24] !== 0x01 || b[25] !== 0x2a) return BROKEN;
    return sized("image/webp", u16le(b, 26) & 0x3fff, u16le(b, 28) & 0x3fff);
  }
  return BROKEN;
}

/// Marker segments up to the first SOF for the dimensions; the file has to
/// end on EOI.
function jpeg(b: Uint8Array): Picture | string {
  if (b.length < 4 || b[b.length - 2] !== 0xff || b[b.length - 1] !== 0xd9) return BROKEN;
  let at = 2;
  while (at + 4 <= b.length) {
    if (b[at] !== 0xff) return BROKEN;
    const marker = b[at + 1];
    if (marker === 0xff) {
      at += 1;
      continue;
    }
    const len = u16be(b, at + 2);
    if (len < 2) return BROKEN;
    const sof = marker >= 0xc0 && marker <= 0xcf && marker !== 0xc4 && marker !== 0xc8 && marker !== 0xcc;
    if (sof) {
      if (at + 9 > b.length) return BROKEN;
      return sized("image/jpeg", u16be(b, at + 7), u16be(b, at + 5));
    }
    // start of scan before any frame header
    if (marker === 0xda) return BROKEN;
    at += 2 + len;
  }
  return BROKEN;
}

/// The picture's format and size, or what is wrong with it.
export function checkPicture(b: Uint8Array): Picture | string {
  if (b.length >= 8 && b[0] === 0x89 && ascii(b, 1, 3) === "PNG" && b[4] === 0x0d && b[5] === 0x0a && b[6] === 0x1a && b[7] === 0x0a) {
    return png(b);
  }
  if (b.length >= 3 && b[0] === 0xff && b[1] === 0xd8 && b[2] === 0xff) return jpeg(b);
  if (b.length >= 4 && ascii(b, 0, 4) === "GIF8") return gif(b);
  if (b.length >= 12 && ascii(b, 0, 4) === "RIFF" && ascii(b, 8, 4) === "WEBP") return webp(b);
  return NOT_ONE;
}
