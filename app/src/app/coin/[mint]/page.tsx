import type { Metadata } from "next";
import { headers } from "next/headers";
import { notFound } from "next/navigation";
import { cache } from "react";
import { readable } from "@/lib/launch";
import { IS_OPEN } from "@/lib/network";
import { visitorOf } from "@/lib/server/limit";
import { keyOf, nameOf } from "@/lib/server/title";
import { Coin } from "@/screens/Coin";

interface Props {
  params: Promise<{ mint: string }>;
}

/// The page itself does not wait for the name.
const found = cache(async (mint: string) => {
  const key = keyOf(mint);
  return key ? nameOf(key, visitorOf({ headers: await headers() })) : null;
});

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const name = await found((await params).mint);
  if (!name) return { title: "Coin" };
  return { title: `${readable(name.name)} (${readable(name.symbol)})`, description: "Buy it, long it or short it." };
}

export default async function Page({ params }: Props) {
  const { mint } = await params;
  if (!IS_OPEN || !keyOf(mint)) notFound();
  return <Coin key={mint} mint={mint} />;
}
