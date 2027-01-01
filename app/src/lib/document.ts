import { DESCRIPTION_LETTERS, type Links, linkOf, readable } from "./launch.ts";

/// The document behind a coin's Metaplex account and the picture that it names. Anybody can write anything there, so everything
/// is checked again before it is shown.

export interface Document {
  picture?: string;
  description?: string;
  links: Partial<Links>;
}

/// The hash of the content, and at most the name of one file behind it.
const CID = /Qm[1-9A-HJ-NP-Za-km-z]{44}|b[a-z2-7]{20,100}/;
const ON_IPFS = new RegExp(`^(?:ipfs://(?:ipfs/)?|https://[^/?#]+/ipfs/)((?:${CID.source})(?:/[\\w-][\\w.-]{0,99})?)$`);
const OWN = /\/api\/file\/([0-9a-f]{64}\.(?:png|jpg|gif|webp|json))$/;

/// Where to load a file of a coin from. It is always this site, which has it, or gets it from IPFS and checks it. Undefined for any other
/// address, because loading it would tell a stranger who looks at his coin.
export function placeOf(uri: string): string | undefined {
  const hash = ON_IPFS.exec(uri)?.[1];
  if (hash) return `/api/ipfs/${hash}`;
  const name = OWN.exec(uri)?.[1];
  return name && `/api/file/${name}`;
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

/// Reads the document. Nothing is shown of one that cannot be read, but the coin still trades.
export async function readDocument(uri: string): Promise<Document> {
  const place = placeOf(uri);
  if (!place) return { links: {} };
  const answer = await fetch(place, { signal: AbortSignal.timeout(20_000) });
  if (!answer.ok) throw new Error(`the document answered ${answer.status}`);
  // A coin can name a picture of a megabyte as its document, and the wall reads the documents of all coins.
  if (!answer.headers.get("content-type")?.startsWith("application/json")) {
    await answer.body?.cancel();
    return { links: {} };
  }
  const text = await answer.text();
  try {
    return documentFrom(JSON.parse(text));
  } catch {
    return { links: {} };
  }
}
