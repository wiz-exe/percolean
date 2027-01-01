import { serve } from "@/lib/server/file";
import { limit, visitorOf } from "@/lib/server/limit";
import { stored } from "@/lib/server/store";

/// The files that this site keeps itself. The name is the hash of the content, so everybody can check that it never changed.
export const runtime = "nodejs";

/// The wall asks for two files of each coin at first. The CDN has most of them, and each of the others is two questions to the store.
const mayCome = limit(1_200, 60_000);

const no = (status: number, cache = "no-store") => new Response(null, { status, headers: { "cache-control": cache } });

export async function GET(request: Request, { params }: { params: Promise<{ name: string }> }): Promise<Response> {
  if (!mayCome(visitorOf(request))) return no(429);
  try {
    const file = await stored((await params).name);
    if (!file) return no(404, "public, max-age=0, s-maxage=60");
    const answer = serve(file);
    // wallets and explorers read the document in the browser as well
    answer.headers.set("access-control-allow-origin", "*");
    return answer;
  } catch (problem) {
    console.error("loading a file failed:", problem instanceof Error ? problem.message : problem);
    return no(502);
  }
}
