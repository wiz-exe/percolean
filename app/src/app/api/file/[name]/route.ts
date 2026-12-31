import { stored } from "@/lib/server/store";

/// The files that this site keeps itself. The name is the hash of the content, so everybody can check that it never changed.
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
