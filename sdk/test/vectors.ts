/** Reads vectors.json, which tests/vectors.py has written from the real programs. */
import { readFileSync } from "node:fs";
import { PublicKey } from "@solana/web3.js";
import {
  Addresses,
  type Coin,
  type CoinState,
  type Market,
  type PoolPlaces,
  type Portfolio,
  decodeCoin,
  decodeMarket,
  decodePortfolio,
} from "../src/index.ts";

export const bytes = (hex: string) => Uint8Array.from(hex.match(/../g) ?? [], (pair) => parseInt(pair, 16));
export const hex = (data: Uint8Array) => Array.from(data, (n) => n.toString(16).padStart(2, "0")).join("");

/** "12n" is a bigint, {hex} are bytes, any other string a key. */
function revive(value: unknown): unknown {
  if (typeof value === "string") return /^\d+n$/.test(value) ? BigInt(value.slice(0, -1)) : new PublicKey(value);
  if (Array.isArray(value)) return value.map(revive);
  if (typeof value !== "object" || value === null) return value;
  if ("hex" in value) return bytes(String(value.hex));
  return Object.fromEntries(Object.entries(value).map(([name, x]) => [name, revive(x)]));
}

type Blob = string | [number, ...(number | string)[]];
/** Coin, market, the vault's portfolio, its SOL, and the SOL that Raydium has paid to the coin's mover. */
type Row = [number, number | null, number | null, string, string];
type State = { slot: string; coins: Row[]; folios: (number | null)[] };
export type Step = {
  from: number;
  to: number;
  calls: ["pad" | "core", string, number[]][];
  error: [number, number | string] | null;
  events: string[][];
  units: number;
  size: number;
};
export type Story = { title: string; mints: string[]; users: string[]; keys: string[]; states: State[]; steps: Step[] };

const file = JSON.parse(readFileSync(process.env.VECTORS ?? new URL("./vectors.json", import.meta.url), "utf8")) as {
  network: object;
  addresses: object[];
  instructions: Record<string, { args: object; keys: [string, string][]; data: string }[]>;
  records: { kind: string; blob: number; fields: object }[];
  stories: Story[];
  blobs: Blob[];
};

const blobs: Uint8Array[] = [];
for (const blob of file.blobs) {
  if (typeof blob === "string") blobs.push(bytes(blob));
  else {
    const [base, ...patches] = blob;
    const data = blobs[base]!.slice();
    for (let n = 0; n < patches.length; n += 2) data.set(bytes(String(patches[n + 1])), Number(patches[n]));
    blobs.push(data);
  }
}
export const blob = (n: number) => blobs[n]!;

type Keys<Names extends string> = Record<Names, PublicKey>;
export const network = revive(file.network) as Keys<"pad" | "core" | "treasury" | "ammConfig" | "config" | "dex" | "coreVault">;
export const at = new Addresses(network.pad, network.core);
export const addresses = file.addresses.map(revive) as (Record<string, PublicKey> & { salt: Uint8Array; poolPlaces: PoolPlaces })[];
export const records = file.records.map((r) => ({ kind: r.kind, data: blob(r.blob), fields: revive(r.fields) as object }));
export const instructions = Object.entries(file.instructions).flatMap(([builder, found]) =>
  found.map((x) => ({ builder, args: revive(x.args), keys: x.keys, data: x.data })),
);
export const stories = file.stories;

/** All accounts of a bank, and for each coin what Raydium has paid for it and nobody has collected. */
export type Bank = {
  readonly slot: bigint;
  readonly coins: readonly CoinState[];
  readonly waits: readonly bigint[];
  readonly folios: readonly (Portfolio | null)[];
};

const decoded = new Map<number, unknown>();
function record<T>(n: number | null, decode: (data: Uint8Array) => T): T | null {
  if (n === null) return null;
  if (!decoded.has(n)) decoded.set(n, decode(blob(n)));
  return decoded.get(n) as T;
}

export function bank(state: State): Bank {
  const slot = revive(state.slot) as bigint;
  const rows = state.coins.flatMap(([coin, market, maker, cash, paid]) => {
    const found = record<Coin>(coin, decodeCoin);
    const [m, k] = [record<Market>(market, decodeMarket), record<Portfolio>(maker, decodePortfolio)];
    const money = [cash, paid].map((n) => revive(n) as bigint);
    return found ? [{ coin: { coin: found, market: m, maker: k, cash: money[0]!, slot }, waits: money[1]! }] : [];
  });
  const folios = state.folios.map((n) => record<Portfolio>(n, decodePortfolio));
  return { slot, coins: rows.map((row) => row.coin), waits: rows.map((row) => row.waits), folios };
}
export const numbers = (event: string[]) => event.map((n) => revive(n) as bigint);
