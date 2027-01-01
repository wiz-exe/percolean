/// Pictures and documents from IPFS. Anybody can put anything there: an SVG with a program in it, or a small file with a billion pixels. So
/// this site loads them itself, and gives a browser only what it has checked.
import { placeOf } from "../document.ts";
import { PICTURE_BYTES } from "../launch.ts";
import { bytesOf } from "./bytes.ts";
import type { CoinFile } from "./file.ts";
import { checkPicture } from "./picture.ts";

/// With the slash at its end.
const GATEWAY = new URL((process.env.IPFS_GATEWAY || "https://ipfs.io/ipfs/").replace(/\/*$/, "/"));
/// Ours have less than 5,000, and the wall reads the documents of all coins.
const DOCUMENT_BYTES = 20_000;

/// Some gateways send each file on to a subdomain of their own. This server goes nowhere else, because a stranger's folder can name any
/// address.
async function ask(url: URL, signal: AbortSignal, hops = 3): Promise<Response> {
  const answer = await fetch(url, { signal, redirect: "manual" });
  const place = answer.headers.get("location");
  if (answer.status < 300 || answer.status > 399 || !place) return answer;
  const next = new URL(place, url);
  const isTheirs = next.protocol === GATEWAY.protocol && `.${next.host}`.endsWith(`.${GATEWAY.host}`);
  if (!isTheirs || hops === 0) throw new Error("the gateway sent us away");
  return ask(next, signal, hops - 1);
}

function typeOf(bytes: Uint8Array): CoinFile["type"] | undefined {
  const picture = checkPicture(bytes);
  if (typeof picture === "object") return picture.type;
  if (bytes.length > DOCUMENT_BYTES) return undefined;
  try {
    const json: unknown = JSON.parse(new TextDecoder().decode(bytes));
    return typeof json === "object" && json !== null && !Array.isArray(json) ? "application/json" : undefined;
  } catch {
    return undefined;
  }
}

/// `path` is what stands behind `ipfs://`. Undefined if there is no such file, or if it is neither a picture nor a document. An exception
/// says that the gateway is in trouble.
export async function fromIpfs(path: string): Promise<CoinFile | undefined> {
  if (placeOf(`ipfs://${path}`) !== `/api/ipfs/${path}`) return undefined;
  const patience = AbortSignal.timeout(15_000);
  try {
    const answer = await ask(new URL(path, GATEWAY), patience);
    if ([404, 410, 504].includes(answer.status)) return undefined;
    if (!answer.ok) throw new Error(`the gateway answered ${answer.status}`);
    const bytes = await bytesOf(answer, PICTURE_BYTES);
    const type = bytes && typeOf(bytes);
    return bytes && type && { bytes, type };
  } catch (problem) {
    // a gateway looks for a long time for what nobody has
    if (patience.aborted) return undefined;
    throw problem;
  }
}
