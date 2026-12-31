import { checkText, documentOf, EMPTY, PICTURE_BYTES, type CoinText } from "@/lib/launch";
import { limit, visitorOf } from "@/lib/server/limit";
import { checkPicture } from "@/lib/server/picture";
import { canStore, store } from "@/lib/server/store";
import { IS_MAINNET } from "@/lib/network";
import { SITE_URL } from "@/lib/site";

/// Keeps the picture and the document of a coin and answers with the document's address, which goes into the coin's Metaplex
/// account and can never be changed there.

export const runtime = "nodejs";
export const maxDuration = 45;

const mayStore = limit(10, 10 * 60_000);

const refuse = (status: number, message: string) => Response.json({ message }, { status, headers: { "cache-control": "no-store" } });

export async function POST(request: Request): Promise<Response> {
  if (!canStore()) return refuse(503, "Launching is closed: this site has no storage for pictures.");
  if (Number(request.headers.get("content-length") ?? 0) > PICTURE_BYTES + 20_000) return refuse(413, "The picture is too large.");

  let picture: Uint8Array;
  const typed: CoinText = { ...EMPTY };
  try {
    const form = await request.formData();
    const file = form.get("picture");
    if (!(file instanceof File) || file.size === 0) return refuse(400, "Add a picture.");
    if (file.size > PICTURE_BYTES) return refuse(413, "The picture is too large.");
    picture = new Uint8Array(await file.arrayBuffer());
    for (const key of Object.keys(EMPTY) as (keyof CoinText)[]) typed[key] = String(form.get(key) ?? "");
  } catch {
    return refuse(400, "Could not read the form.");
  }
  const checked = checkText(typed);
  if ("problem" in checked) return refuse(400, `${checked.problem}.`);
  const kind = checkPicture(picture);
  if (typeof kind !== "object") return refuse(415, kind);

  if (!mayStore(visitorOf(request))) return refuse(429, "Too many launches from here. Wait ten minutes.");

  // the address is for ever, so it is not the one of a preview
  const site = IS_MAINNET ? SITE_URL : new URL(request.url).origin;
  try {
    const image = await store(picture, kind.type, site);
    const text = new TextEncoder().encode(JSON.stringify(documentOf(checked.text, image, site)));
    return Response.json({ uri: await store(text, "application/json", site) });
  } catch (error) {
    console.error("storing a coin failed:", error instanceof Error ? error.message : error);
    return refuse(502, "Could not store the picture. Try again.");
  }
}
