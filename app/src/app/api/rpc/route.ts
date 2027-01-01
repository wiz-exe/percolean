import { bytesOf } from "@/lib/server/bytes";
import { isForeign, limit, visitorOf } from "@/lib/server/limit";
import { type Answer, call, mayAsk, read } from "@/lib/server/node";
import { isRead } from "@/lib/rpc";

/// The way from the pages to the node.

export const runtime = "nodejs";
export const maxDuration = 30;

/// The page of a busy coin asks for up to 500 transactions at first and then for about one thing a second. What the CDN has does not count.
const mayCome = limit(1_200, 60_000);
/// The list of all coins is the longest answer by far, up to megabytes, and with a slot in it every question is a new one for the node.
const mayList = limit(60, 60_000);

const no = (status: number) => new Response(null, { status, headers: { "cache-control": "no-store" } });

const say = ({ status, body, lasts }: Answer) =>
  new Response(body || null, {
    status,
    headers: { "content-type": "application/json", "cache-control": lasts > 0 ? `public, max-age=0, s-maxage=${lasts}` : "no-store" },
  });

async function answer(request: Request, method: unknown, params: unknown): Promise<Response> {
  if (typeof method !== "string" || !mayAsk(method, params) || isForeign(request)) return no(403);
  const who = visitorOf(request);
  if (!mayCome(who) || (method === "getProgramAccounts" && !mayList(who))) return no(429);
  return say(await (isRead(method) ? read : call)(method, params));
}

export async function GET(request: Request): Promise<Response> {
  const query = new URL(request.url).searchParams;
  const method = query.get("method") ?? "";
  if (!isRead(method)) return no(403);
  try {
    return await answer(request, method, JSON.parse(query.get("params") ?? "[]"));
  } catch {
    return no(400);
  }
}

const MOST_BYTES = 10_000;

export async function POST(request: Request): Promise<Response> {
  try {
    const body = await bytesOf(request, MOST_BYTES);
    if (!body) return no(413);
    const { method, params } = JSON.parse(new TextDecoder().decode(body)) as { method?: unknown; params?: unknown };
    return await answer(request, method, params ?? []);
  } catch {
    return no(400);
  }
}
