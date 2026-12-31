import { stored } from "@/lib/server/store";

/// Files that this site keeps itself (a chain without real money). The name is the content's hash, so it never changes.
export const runtime = "nodejs";

export async function GET(_: Request, { params }: { params: Promise<{ name: string }> }): Promise<Response> {
  const file = await stored((await params).name);
  if (!file) return new Response("Not found", { status: 404 });
  return new Response(file.bytes, {
    headers: {
      "content-type": file.type,
      "cache-control": "public, max-age=31536000, immutable",
      "access-control-allow-origin": "*",
      "x-content-type-options": "nosniff",
      "content-security-policy": "default-src 'none'",
    },
  });
}
