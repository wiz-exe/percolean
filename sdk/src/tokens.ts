/** The two instructions of other programs that a client needs: a token account, and the name of a new coin. */
import type { PublicKey, TransactionInstruction } from "@solana/web3.js";
import { type Addresses, ATA_PROGRAM, METADATA_PROGRAM, SYSTEM_PROGRAM, TOKEN_PROGRAM } from "./addresses.ts";
import { call, pack, r, s, w, ws } from "./wire.ts";

/** The associated token account of `owner`, paid by himself or by `payer`. It does nothing if the account exists. */
export function createTokens(at: Addresses, a: { owner: PublicKey; mint: PublicKey; payer?: PublicKey }): TransactionInstruction {
  const keys = [ws(a.payer ?? a.owner), w(at.tokens(a.owner, a.mint)), r(a.owner), r(a.mint), r(SYSTEM_PROGRAM), r(TOKEN_PROGRAM)];
  return call(ATA_PROGRAM, keys, pack(1));
}

/** What Metaplex takes, in bytes of UTF-8. */
export const MOST_LETTERS = { name: 32, symbol: 10, uri: 200 } as const;

export type Names = { readonly name: string; readonly symbol: string; readonly uri: string };

/** Metaplex CreateMetadataAccountV3, signed by the creator while he is still the mint authority. Nobody can change it later. */
export function createMetadata(at: Addresses, a: { creator: PublicKey; mint: PublicKey } & Names): TransactionInstruction {
  const text = (field: keyof Names) => {
    const bytes = new TextEncoder().encode(a[field]);
    const most = MOST_LETTERS[field];
    if (bytes.length === 0 || bytes.length > most) throw new RangeError(`${field}: 1 to ${most} bytes`);
    return pack(...[0, 8, 16, 24].map((shift) => (bytes.length >> shift) & 255), bytes);
  };
  const [royalty, creators, collection, uses, isMutable, details] = [[0, 0], 0, 0, 0, 0, 0] as const;
  const data = pack(33, text("name"), text("symbol"), text("uri"), ...royalty, creators, collection, uses, isMutable, details);
  const keys = [w(at.metadata(a.mint)), r(a.mint), s(a.creator), ws(a.creator), s(a.creator), r(SYSTEM_PROGRAM)];
  return call(METADATA_PROGRAM, keys, data);
}
