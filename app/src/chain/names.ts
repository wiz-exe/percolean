import type { Metadata } from "percolean-sdk";
import { readable } from "../lib/launch.ts";

export type Name = Pick<Metadata, "name" | "symbol" | "uri" | "mutable">;
/// By mint. null: the chain does not have it, or not yet.
export type Names = Readonly<Record<string, Name | null>>;

/// The names that nobody can change any more. Each is read once.
const kept = new Map<string, Name>();

export async function namesOf(mints: readonly string[], read: (mints: string[]) => Promise<readonly (Metadata | null)[]>): Promise<Names> {
  const names: Record<string, Name | null> = Object.fromEntries(mints.map((mint) => [mint, kept.get(mint) ?? null]));
  const missing = mints.filter((mint) => !kept.has(mint));
  const found = missing.length > 0 ? await read(missing) : [];
  found.forEach((one, n) => {
    if (!one) return;
    const name = { name: readable(one.name), symbol: readable(one.symbol), uri: one.uri, mutable: one.mutable };
    names[missing[n]] = name;
    if (!one.mutable) kept.set(missing[n], name);
  });
  return names;
}

/// For how many ms these names can be shown before they are read again. A coin that is new can lack its name for some seconds.
export function lasts(names: Names): number {
  const all = Object.values(names);
  return all.includes(null) ? 20_000 : all.some((one) => one?.mutable) ? 60_000 : Infinity;
}
