import { serve } from "@/lib/server/file";
import { fromIpfs } from "@/lib/server/ipfs";
import { isForeign, limit, visitorOf } from "@/lib/server/limit";

/// The way from the pages to the pictures and documents on IPFS.

export const runtime = "nodejs";
export const maxDuration = 30;

/// The wall asks for two files of each coin at first. The CDN has most of them.
const mayCome = limit(600, 60_000);

const no = (status: number, cache = "no-store") => new Response(null, { status, headers: { "cache-control": cache } });

export async function GET(request: Request, { params }: { params: Promise<{ path: string[] }> }): Promise<Response> {
  if (isForeign(request)) return no(403);
  if (!mayCome(visitorOf(request))) return no(429);
  try {
    const file = await fromIpfs((await params).path.join("/"));
    // What is not there now can be there a minute later. Until then the CDN says so, and not everybody waits for it again.
    if (!file) return no(404, "public, max-age=0, s-maxage=60");
    const answer = serve(file);
    // The CDN does not see whose page asks, so the browser refuses it to other sites.
    answer.headers.set("cross-origin-resource-policy", "same-origin");
    return answer;
  } catch {
    return no(502);
  }
}
