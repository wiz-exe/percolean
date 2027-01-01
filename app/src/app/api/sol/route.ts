import { priceOfSol } from "@/lib/server/price";

/// The price of SOL in dollars. The pages show it beside amounts in SOL, and nothing depends on it.

export const runtime = "nodejs";
export const dynamic = "force-dynamic";

export async function GET(): Promise<Response> {
  return Response.json({ usd: await priceOfSol() }, { headers: { "cache-control": "public, max-age=0, s-maxage=60" } });
}
