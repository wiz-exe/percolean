/** How the bytes and the account lists of instructions are written. Shaped after percolator-cli's src/next/wire.ts (Apache-2.0). */
import { type AccountMeta, type PublicKey, TransactionInstruction } from "@solana/web3.js";

const U64 = 2n ** 64n;

export const r = (pubkey: PublicKey): AccountMeta => ({ pubkey, isSigner: false, isWritable: false });
export const w = (pubkey: PublicKey): AccountMeta => ({ pubkey, isSigner: false, isWritable: true });
export const s = (pubkey: PublicKey): AccountMeta => ({ pubkey, isSigner: true, isWritable: false });
export const ws = (pubkey: PublicKey): AccountMeta => ({ pubkey, isSigner: true, isWritable: true });

/** A number is one byte, a bigint a little endian u64. */
export function pack(...parts: readonly (number | bigint | Uint8Array)[]): Uint8Array {
  const chunks = parts.map((part) => {
    if (part instanceof Uint8Array) return part;
    if (typeof part === "number") return Uint8Array.of(part);
    if (part < 0n || part >= U64) throw new RangeError(`${part} is not a u64`);
    const chunk = new Uint8Array(8);
    new DataView(chunk.buffer).setBigUint64(0, part, true);
    return chunk;
  });
  const out = new Uint8Array(chunks.reduce((sum, chunk) => sum + chunk.length, 0));
  let at = 0;
  for (const chunk of chunks) {
    out.set(chunk, at);
    at += chunk.length;
  }
  return out;
}

const DIGITS = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

/** How Solana writes signatures, and the bytes that a filter looks for. A `PublicKey` does this for 32 bytes only. */
export function base58(bytes: Uint8Array): string {
  let number = bytes.reduce((sum, byte) => sum * 256n + BigInt(byte), 0n);
  let digits = "";
  for (; number > 0n; number /= 58n) digits = DIGITS[Number(number % 58n)] + digits;
  const zeros = bytes.findIndex((byte) => byte !== 0);
  return "1".repeat(zeros < 0 ? bytes.length : zeros) + digits;
}

/** web3.js types the data as a Buffer of node, and takes any Uint8Array. */
export function call(programId: PublicKey, keys: AccountMeta[], data: Uint8Array): TransactionInstruction {
  return new TransactionInstruction({ programId, keys, data: data as TransactionInstruction["data"] });
}
