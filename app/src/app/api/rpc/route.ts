import { limit, visitorOf } from "@/lib/server/limit";
import { type Answer, call, mayAsk, read } from "@/lib/server/node";
import { isRead } from "@/lib/rpc";

/// The way from the pages to the node.

export const runtime = "nodejs";
export const maxDuration = 30;

/// The page of a coin asks for a hundred transactions at first and then for less than one thing a second.
const mayCome = limit(600, 60_000);

const no = (status: number) => new Response(null, { status, headers: { "cache-control": "no-store" } });

const say = ({ status, body, lasts }: Answer) =>
  new Response(body || null, {
    status,
    headers: { "content-type": "application/json", "cache-control": lasts > 0 ? `public, max-age=0, s-maxage=${lasts}` : "no-store" },
  });

async function answer(request: Request, method: unknown, params: unknown, ask: typeof read): Promise<Response> {
  const from = request.headers.get("sec-fetch-site");
  if (typeof method !== "string" || !mayAsk(method, params) || (from !== null && from !== "same-origin")) return no(403);
  if (!mayCome(visitorOf(request))) return no(429);
  return say(await ask(method, params));
}

export async function GET(request: Request): Promise<Response> {
  const query = new URL(request.url).searchParams;
  const method = query.get("method") ?? "";
  if (!isRead(method)) return no(403);
  try {
    return await answer(request, method, JSON.parse(query.get("params") ?? "[]"), read);
  } catch {
    return no(400);
  }
}

const MOST_BYTES = 10_000;

export async function POST(request: Request): Promise<Response> {
  if (Number(request.headers.get("content-length") ?? 0) > MOST_BYTES) return no(413);
  try {
    const { method, params } = (await request.json()) as { method?: unknown; params?: unknown };
    return await answer(request, method, params ?? [], call);
  } catch {
    return no(400);
  }
}
