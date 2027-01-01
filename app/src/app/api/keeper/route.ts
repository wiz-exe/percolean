import { createHash, timingSafeEqual } from "node:crypto";
import { work } from "@/app/api/keeper/shift";
import { IS_OPEN, NOT_OPEN } from "@/lib/network";

/// The keeper at work for a little more than two minutes. Vercel asks for this in every minute and sends CRON_SECRET with it.

export const runtime = "nodejs";
export const dynamic = "force-dynamic";
export const maxDuration = 180;

const say = (status: number, text: string) =>
  new Response(`${text}\n`, { status, headers: { "content-type": "text/plain; charset=utf-8", "cache-control": "no-store" } });

const hash = (text: string) => createHash("sha256").update(text).digest();

export async function GET(request: Request): Promise<Response> {
  // as long as there is nothing to do, that is no error
  if (!IS_OPEN) return say(200, `${NOT_OPEN}.`);
  const { CRON_SECRET, KEEPER_KEY } = process.env;
  if (!CRON_SECRET) return say(503, "CRON_SECRET is not set.");
  const given = request.headers.get("authorization") ?? "";
  // two hashes have the same length, and comparing them takes the same time for every wrong secret
  if (!timingSafeEqual(hash(given), hash(`Bearer ${CRON_SECRET}`))) return say(401, "Only for the cron of this site.");
  if (!KEEPER_KEY) return say(503, "KEEPER_KEY is not set.");
  const looks = await work(KEEPER_KEY);
  return looks === null ? say(500, "The keeper has not worked. The log says why.") : say(200, `${looks} looks.`);
}
