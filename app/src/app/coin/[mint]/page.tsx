import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { Addresses, Connection, NOBODY, PublicKey, readNames } from "percolean-sdk";
import { cache } from "react";
import { readable } from "@/lib/launch";
import { ADDRESSES, IS_OPEN } from "@/lib/network";
import { NODE } from "@/lib/server/node";
import { Coin } from "@/screens/Coin";

interface Props {
  params: Promise<{ mint: string }>;
}

function keyOf(text: string): PublicKey | undefined {
  try {
    const key = new PublicKey(text);
    return key.toBase58() === text ? key : undefined;
  } catch {
    return undefined;
  }
}

/// The name for the title and for link previews. The page itself does not wait for it.
const nameOf = cache(async (key: PublicKey) => {
  const patient: typeof fetch = (input, init) => fetch(input, { ...init, signal: AbortSignal.timeout(3_000) });
  const rpc = new Connection(NODE, { commitment: "confirmed", fetch: patient, disableRetryOnRateLimit: true });
  try {
    const at = new Addresses(new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core), NOBODY);
    return (await readNames(rpc, at, [key]))[0];
  } catch {
    return null;
  }
});

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const key = keyOf((await params).mint);
  const found = IS_OPEN && key && (await nameOf(key));
  if (!found) return { title: "Coin" };
  const title = `${readable(found.name)} (${readable(found.symbol)})`;
  return { title, description: `Buy it, long it or short it.`, openGraph: { title } };
}

export default async function Page({ params }: Props) {
  const { mint } = await params;
  if (!IS_OPEN || !keyOf(mint)) notFound();
  return <Coin key={mint} mint={mint} />;
}
