/// Where the picture and the document of a new coin are kept, always under a name that is the hash of the content, so everybody can check
/// that nobody changed it later. With PINATA_JWT on IPFS. Else with this site: in the Blob store that is connected to it on Vercel, and on
/// a chain without real money in the folder `.data`. Only the server runs this. No key and no answer of these services reaches a browser.
import { BlobNotFoundError, head, put } from "@vercel/blob";
import { createHash } from "node:crypto";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { IS_MAINNET } from "../network.ts";
import { SITE_URL } from "../site.ts";

const FOLDER = join(process.cwd(), ".data");
const ENDINGS = {
  "image/png": "png",
  "image/jpeg": "jpg",
  "image/gif": "gif",
  "image/webp": "webp",
  "application/json": "json",
} as const;
export type Kept = keyof typeof ENDINGS;

/// Vercel writes one of the two when a store is connected.
const hasBlobs = (): boolean => !!(process.env.BLOB_STORE_ID || process.env.BLOB_READ_WRITE_TOKEN);
/// A file that this site keeps itself is found under the site's address. That goes into the coin for ever, so on mainnet it has to be a
/// public one.
export const canStore = (): boolean => !!process.env.PINATA_JWT || !IS_MAINNET || (hasBlobs() && SITE_URL.startsWith("https://"));

/// The address of the stored file. `site` is the origin for files that this site keeps itself.
export async function store(bytes: Uint8Array, type: Kept, site: string): Promise<string> {
  if (process.env.PINATA_JWT) return `ipfs://${await pin(bytes, type, process.env.PINATA_JWT)}`;
  const name = `${createHash("sha256").update(bytes).digest("hex")}.${ENDINGS[type]}`;
  if (hasBlobs()) {
    // the same name has the same content
    const abortSignal = AbortSignal.timeout(20_000);
    await put(name, Buffer.from(bytes), { access: "public", contentType: type, allowOverwrite: true, abortSignal });
  } else {
    if (IS_MAINNET) throw new Error("no storage");
    await mkdir(FOLDER, { recursive: true });
    await writeFile(join(FOLDER, name), bytes);
  }
  return `${site}/api/file/${name}`;
}

/// A file that `store` kept with this site.
export async function stored(name: string): Promise<{ bytes: Uint8Array<ArrayBuffer>; type: Kept } | undefined> {
  const ending = /^[0-9a-f]{64}\.(png|jpg|gif|webp|json)$/.exec(name)?.[1];
  const type = (Object.keys(ENDINGS) as Kept[]).find((t) => ENDINGS[t] === ending);
  if (!type) return undefined;
  if (hasBlobs()) {
    try {
      const { url } = await head(name, { abortSignal: AbortSignal.timeout(10_000) });
      const answer = await fetch(url, { signal: AbortSignal.timeout(15_000) });
      if (!answer.ok) throw new Error(`the store answered ${answer.status}`);
      return { bytes: new Uint8Array(await answer.arrayBuffer()), type };
    } catch (problem) {
      if (problem instanceof BlobNotFoundError) return undefined;
      throw problem;
    }
  }
  try {
    return { bytes: new Uint8Array(await readFile(join(FOLDER, name))), type };
  } catch {
    return undefined;
  }
}

async function pin(bytes: Uint8Array, type: Kept, key: string): Promise<string> {
  const form = new FormData();
  form.append("file", new Blob([new Uint8Array(bytes)], { type }), `coin.${ENDINGS[type]}`);
  form.append("network", "public");
  const answer = await fetch("https://uploads.pinata.cloud/v3/files", {
    method: "POST",
    headers: { authorization: `Bearer ${key}` },
    body: form,
    signal: AbortSignal.timeout(20_000),
  });
  if (!answer.ok) throw new Error(`Pinata answered ${answer.status}`);
  const cid = ((await answer.json()) as { data?: { cid?: string } }).data?.cid ?? "";
  if (!/^(Qm[1-9A-HJ-NP-Za-km-z]{44}|b[a-z2-7]{20,})$/.test(cid)) throw new Error("Pinata sent no address");
  return cid;
}

