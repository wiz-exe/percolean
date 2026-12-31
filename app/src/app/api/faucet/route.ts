import { createHash } from "node:crypto";
import {
  ATA_PROGRAM,
  call,
  Connection,
  Keypair,
  openLaunchpad,
  pack,
  PublicKey,
  r,
  s,
  send,
  SYSTEM_PROGRAM,
  TOKEN_PROGRAM,
  w,
  ws,
} from "percolean-sdk";
import { ADDRESSES, NETWORK } from "@/lib/network";
import { NODE } from "@/lib/server/node";

/// Test money for one wallet: 5 SOL and 1,000 dollars of the local chain. On any other network this address does not exist.

export const runtime = "nodejs";

const SOL = 5_000_000_000;
const DOLLARS = 1_000_000_000n;

/// The test keys of networks/local.json are no secret: each comes from its name.
const localKey = (name: string) => Keypair.fromSeed(createHash("sha256").update(`percolean local ${name}`).digest());

/// A little SOL, and the wait until it is there.
async function airdrop(rpc: Connection, to: PublicKey): Promise<void> {
  const signature = await rpc.requestAirdrop(to, SOL);
  for (let tries = 0; tries < 80; tries++) {
    const [status] = (await rpc.getSignatureStatuses([signature])).value;
    if (status && status.confirmationStatus !== "processed") return;
    await new Promise((done) => setTimeout(done, 250));
  }
  throw new Error("the airdrop did not arrive");
}

export async function POST(request: Request): Promise<Response> {
  if (NETWORK !== "local") return new Response(null, { status: 404 });
  let user: PublicKey;
  try {
    user = new PublicKey(((await request.json()) as { address: string }).address);
  } catch {
    return Response.json({ message: "That is not an address." }, { status: 400 });
  }
  try {
    const rpc = new Connection(NODE, "confirmed");
    const { at } = await openLaunchpad(rpc, new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core));
    const bank = localKey("usdc");
    await Promise.all([airdrop(rpc, user), airdrop(rpc, bank.publicKey)]);
    const tokens = at.tokens(user, at.quoteMint);
    const instructions = [
      // 1: create the token account, or do nothing if it is there.
      call(ATA_PROGRAM, [ws(bank.publicKey), w(tokens), r(user), r(at.quoteMint), r(SYSTEM_PROGRAM), r(TOKEN_PROGRAM)], pack(1)),
      call(TOKEN_PROGRAM, [w(at.quoteMint), w(tokens), s(bank.publicKey)], pack(7, DOLLARS)),
    ];
    const sign = async (transaction: Parameters<Parameters<typeof send>[2]["sign"]>[0]) => (transaction.sign([bank]), transaction);
    const result = await send(rpc, instructions, { payer: bank.publicKey, sign, pause: 300 });
    if ("failure" in result) throw new Error(result.failure.sentence);
    return Response.json({ signature: result.sent.signature });
  } catch (error) {
    console.error("faucet:", error instanceof Error ? error.message : error);
    return Response.json({ message: "The local chain did not answer." }, { status: 502 });
  }
}
