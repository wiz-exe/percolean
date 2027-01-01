import { createHash } from "node:crypto";
import { call, Connection, Keypair, pack, PublicKey, send, SYSTEM_PROGRAM, type VersionedTransaction, w, ws } from "percolean-sdk";
import { NETWORK } from "@/lib/network";
import { NODE } from "@/lib/server/node";

/// Test money for one wallet: 100 SOL of the local chain, enough to buy a whole curve. On any other network this address does not exist.

export const runtime = "nodejs";

const LAMPORTS = 100_000_000_000n;

/// The test keys of networks/local.json are no secret: each comes from its name. This one has all the SOL of the local chain.
const bank = () => Keypair.fromSeed(createHash("sha256").update("percolean local admin").digest());

export async function POST(request: Request): Promise<Response> {
  if (NETWORK !== "local") return new Response(null, { status: 404 });
  let user: PublicKey;
  try {
    user = new PublicKey(((await request.json()) as { address: string }).address);
  } catch {
    return Response.json({ message: "That is not an address." }, { status: 400 });
  }
  try {
    const from = bank();
    // System's Transfer
    const pay = call(SYSTEM_PROGRAM, [ws(from.publicKey), w(user)], pack(2, 0, 0, 0, LAMPORTS));
    const sign = async (transaction: VersionedTransaction) => (transaction.sign([from]), transaction);
    const result = await send(new Connection(NODE, "confirmed"), [pay], { payer: from.publicKey, sign, pause: 300 });
    if ("failure" in result) throw new Error(result.failure.sentence);
    return Response.json({ signature: result.sent.signature });
  } catch (error) {
    console.error("faucet:", error instanceof Error ? error.message : error);
    return Response.json({ message: "The local chain did not answer." }, { status: 502 });
  }
}
