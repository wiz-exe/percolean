import { DESCRIPTION_LETTERS, type Links, linkOf, readable } from "./launch.ts";
import { IS_MAINNET } from "./network.ts";

/// The document behind a coin's Metaplex account and the picture that it names. Anybody can write anything there, so everything
/// is checked again before it is shown.

export interface Document {
  picture?: string;
  description?: string;
  links: Partial<Links>;
}

/// The gateway for IPFS, with the slash at its end.
const GATEWAY = (process.env.NEXT_PUBLIC_IPFS_GATEWAY || "https://ipfs.io/ipfs/").replace(/\/*$/, "/");
const ON_IPFS = /^(?:ipfs:\/\/(?:ipfs\/)?|https:\/\/[^/?#]+\/ipfs\/)((?:Qm[1-9A-HJ-NP-Za-km-z]{44}|b[a-z2-7]{20,100})(?:\/[\w.-]{1,100})?)$/;
const OWN = /\/api\/file\/([0-9a-f]{64}\.(?:png|jpg|gif|webp|json))$/;

/// Where to load a file of a coin from: IPFS through the gateway of this site, or this site's own storage. Undefined for any other
/// address, because loading it would tell a stranger who looks at his coin.
export function placeOf(uri: string): string | undefined {
  const hash = ON_IPFS.exec(uri)?.[1];
  if (hash) return GATEWAY + hash;
  const name = OWN.exec(uri)?.[1];
  return name && !IS_MAINNET ? `/api/file/${name}` : undefined;
}

export function documentFrom(json: unknown): Document {
  const field = (...names: string[]): string => {
    const values = names.map((name) => (json as Record<string, unknown> | null)?.[name]);
    return String(values.find((value) => typeof value === "string" && value.trim() !== "") ?? "");
  };
  const link = (kind: keyof Links, ...names: string[]) => linkOf(kind, field(...names));
  return {
    picture: placeOf(field("image")),
    description: readable(field("description")).slice(0, DESCRIPTION_LETTERS) || undefined,
    links: { website: link("website", "website", "external_url"), x: link("x", "twitter", "x"), telegram: link("telegram", "telegram") },
  };
}

const MOST_BYTES = 100_000;

/// Reads the document. Nothing is shown of one that cannot be read, but the coin still trades.
export async function readDocument(uri: string): Promise<Document> {
  const place = placeOf(uri);
  if (!place) return { links: {} };
  const answer = await fetch(place, { signal: AbortSignal.timeout(15_000), referrerPolicy: "no-referrer" });
  if (!answer.ok || !answer.body) throw new Error(`the document answered ${answer.status}`);
  const parts: Uint8Array<ArrayBuffer>[] = [];
  let bytes = 0;
  const reader = answer.body.getReader();
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    bytes += value.length;
    if (bytes > MOST_BYTES) {
      await reader.cancel();
      return { links: {} };
    }
    parts.push(value);
  }
  try {
    return documentFrom(JSON.parse(await new Blob(parts).text()));
  } catch {
    return { links: {} };
  }
}
