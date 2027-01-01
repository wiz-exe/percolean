import type { Kept } from "./store.ts";

/// The picture or the document of a coin.
export type CoinFile = { readonly bytes: Uint8Array<ArrayBuffer>; readonly type: Kept };

const YEAR = 31_536_000;

/// The answer with such a file. Its address follows from its content, so it is kept for ever. The CDN looks only at `s-maxage` for that.
/// Nobody guesses another type for it, and nothing in it can run.
export const serve = ({ bytes, type }: CoinFile): Response =>
  new Response(bytes, {
    headers: {
      "content-type": type,
      "cache-control": `public, max-age=${YEAR}, s-maxage=${YEAR}, immutable`,
      "x-content-type-options": "nosniff",
      "content-security-policy": "default-src 'none'; frame-ancestors 'none'",
    },
  });
