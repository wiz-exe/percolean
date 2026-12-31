/// Where the picture and the document of a new coin are kept. With PINATA_JWT: on IPFS, under an address that is the content's
/// hash, so nobody can change it later. Without it, and only on a chain without real money: in the folder `.data` of this site.
/// Only the server runs this. The key never reaches a browser, and Pinata's answers are not repeated to it.
import { createHash } from "node:crypto";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { IS_MAINNET } from "../network.ts";

const FOLDER = join(process.cwd(), ".data");
const ENDINGS = {
  "image/png": "png",
  "image/jpeg": "jpg",
  "image/gif": "gif",
  "image/webp": "webp",
  "application/json": "json",
} as const;
export type Kept = keyof typeof ENDINGS;

export const canStore = (): boolean => !!process.env.PINATA_JWT || !IS_MAINNET;

/// The address of the stored file. `site` is the origin for files that this site keeps itself.
export async function store(bytes: Uint8Array, type: Kept, site: string): Promise<string> {
  if (process.env.PINATA_JWT) return `ipfs://${await pin(bytes, type, process.env.PINATA_JWT)}`;
  if (IS_MAINNET) throw new Error("no storage");
  const name = `${createHash("sha256").update(bytes).digest("hex")}.${ENDINGS[type]}`;
  await mkdir(FOLDER, { recursive: true });
  await writeFile(join(FOLDER, name), bytes);
  return `${site}/api/file/${name}`;
}

/// A file that `store` kept in the folder.
export async function stored(name: string): Promise<{ bytes: Uint8Array<ArrayBuffer>; type: Kept } | undefined> {
  const ending = /^[0-9a-f]{64}\.(png|jpg|gif|webp|json)$/.exec(name)?.[1];
  const type = (Object.keys(ENDINGS) as Kept[]).find((t) => ENDINGS[t] === ending);
  if (!type) return undefined;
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

// a brake for one noisy visitor, kept in memory

const WINDOW = 10 * 60_000;
const VISITS = 10;
const visits = new Map<string, number[]>();

/// False if this visitor has stored too much in the last ten minutes.
export function mayStore(who: string, now = Date.now()): boolean {
  const recent = (visits.get(who) ?? []).filter((t) => now - t < WINDOW);
  if (recent.length >= VISITS) return false;
  if (visits.size > 5_000) visits.clear();
  visits.set(who, [...recent, now]);
  return true;
}
