/// The name of a coin, for the title of its page and for link previews.
import { Addresses, Connection, type Metadata, PublicKey, readNames } from "percolean-sdk";
import { ADDRESSES, IS_OPEN } from "../network.ts";
import { limit } from "./limit.ts";
import { NODE, read } from "./node.ts";

/// The mint in the address of a page. Nobody decodes a long one: that takes half a second for 16,000 letters.
export function keyOf(text: string): PublicKey | undefined {
  if (!/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(text)) return undefined;
  try {
    const key = new PublicKey(text);
    return key.toBase58() === text ? key : undefined;
  } catch {
    return undefined;
  }
}

/// Every page of a coin that is opened asks for a name. The page works without it.
const mayOpen = limit(300, 60_000);

/// The way of the relay: what many want to know at the same time is asked once, and a node in trouble is left alone.
const relay: typeof fetch = async (_, init) => {
  const { method, params } = JSON.parse(init!.body as string) as { method: string; params: unknown[] };
  const { status, body } = await read(method, params);
  return new Response(body, { status });
};
const rpc = new Connection(NODE, { commitment: "confirmed", fetch: relay, disableRetryOnRateLimit: true });
const at = IS_OPEN ? new Addresses(new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core)) : undefined;

/// Null if there is none, if the node does not say it within three seconds, or if `who` has opened too many pages.
export async function nameOf(mint: PublicKey, who: string): Promise<Metadata | null> {
  if (!at || !mayOpen(who)) return null;
  const late = new Promise<null>((done) => setTimeout(done, 3_000, null).unref());
  return Promise.race([late, readNames(rpc, at, [mint]).then(([name]) => name)]).catch(() => null);
}
