/**
 * Makes what the local chain needs before its first coin: USDC, the config of the launchpad, a lookup table, and wallets with
 * money. What is there already stays as it is, so it can run again at any time. The addresses go into networks/local.json.
 *
 *   node scripts/local/setup.ts
 */
import { mkdirSync, writeFileSync } from "node:fs";
import {
  Addresses,
  PublicKey,
  SYSTEM_PROGRAM,
  TOKEN_PROGRAM,
  call,
  createTokens,
  pack,
  pad,
  r,
  s,
  sharedAddresses,
  w,
  ws,
} from "../../sdk/src/index.ts";
import { NETWORK_FILE, admin, fund, issuer, keyOf, network, rpc, sendAs } from "./chain.ts";

const COIN = 1_000_000n;
const tier = (im: bigint, mm: bigint, liq: bigint, step: bigint, maxLong: bigint, maxShort: bigint) => {
  return { im, mm, liq, step, maxLong, maxShort };
};

/** SPEC 3. */
const TERMS: pad.Terms = {
  x0: 3_036_368_463n,
  y0: 1_019_400_000n * COIN,
  sale: 753_400_000n * COIN,
  lp: 196_600_000n * COIN,
  stock: 50_000_000n * COIN,
  feeBps: 100n,
  feeVaultBps: 4_000n,
  feeCreatorBps: 3_000n,
  minFee: 10_000n,
  spreadBps: 50n,
  spreadCreatorBps: 2_000n,
  spreadProtocolBps: 2_000n,
  tiers: [
    tier(5_000n, 2_500n, 200n, 400n, 300n, 300n),
    tier(3_334n, 1_800n, 150n, 300n, 300n, 300n),
    tier(2_000n, 1_200n, 100n, 200n, 300n, 300n),
  ],
};

const WALLETS = ["ann", "ben", "cat", "keeper"];
const TABLES = new PublicKey("AddressLookupTab1e1111111111111111111111111");
const MINT_SIZE = 82;

const mint = keyOf("usdc mint");
const at = new Addresses(new PublicKey(network.pad), new PublicKey(network.core), mint.publicKey);
const exists = async (key: PublicKey) => (await rpc.getAccountInfo(key)) !== null;

/** USDC of our own: 6 decimals, and a freeze authority like the real one. */
async function makeUsdc(): Promise<void> {
  if (await exists(mint.publicKey)) return;
  const rent = BigInt(await rpc.getMinimumBalanceForRentExemption(MINT_SIZE));
  const [size, authority] = [BigInt(MINT_SIZE), issuer.publicKey.toBytes()];
  await sendAs(
    [admin, mint],
    [
      call(SYSTEM_PROGRAM, [ws(admin.publicKey), ws(mint.publicKey)], pack(0, 0, 0, 0, rent, size, TOKEN_PROGRAM.toBytes())),
      call(TOKEN_PROGRAM, [w(mint.publicKey)], pack(20, 6, authority, 1, authority)),
    ],
  );
}

/** The treasury is the USDC account of the admin. */
async function makeConfig(): Promise<void> {
  if (await exists(at.config)) return;
  const owner = admin.publicKey;
  const treasury = at.tokens(owner, at.quoteMint);
  await sendAs(
    [admin],
    [createTokens(at, { owner, mint: at.quoteMint }), pad.initConfig(at, { admin: owner, treasury, terms: TERMS })],
  );
}

/** The address of a table has the slot in it in which it was made, so every new chain has another one. */
async function makeTable(): Promise<string> {
  if (network.table && (await exists(new PublicKey(network.table)))) return network.table;
  const slot = BigInt((await rpc.getSlot()) - 1);
  const [table, bump] = PublicKey.findProgramAddressSync([admin.publicKey.toBytes(), pack(slot)], TABLES);
  const keys = [w(table), s(admin.publicKey), ws(admin.publicKey), r(SYSTEM_PROGRAM)];
  const addresses = sharedAddresses(at).map((key) => key.toBytes());
  await sendAs(
    [admin],
    [
      call(TABLES, keys, pack(0, 0, 0, 0, slot, bump)),
      call(TABLES, keys, pack(2, 0, 0, 0, BigInt(addresses.length), ...addresses)),
    ],
  );
  return table.toBase58();
}

if (!(await exists(at.pad).catch(() => false))) {
  throw new Error(`There is no chain with our programs at ${network.rpc}. Start it: wsl -d Ubuntu -u root bash scripts/local/up`);
}
await makeUsdc();
await makeConfig();
const table = await makeTable();
const { note, ...known } = network;
writeFileSync(NETWORK_FILE, `${JSON.stringify({ ...known, usdc: mint.publicKey.toBase58(), table, note }, null, 2)}\n`);
console.log(`USDC          ${mint.publicKey}`);
console.log(`treasury      ${at.tokens(admin.publicKey, at.quoteMint)}`);
console.log(`lookup table  ${table}`);

for (const name of WALLETS) {
  await fund(at, keyOf(name), 100n, 10_000n);
  console.log(`${name.padEnd(13)} ${keyOf(name).publicKey}, 100 SOL and 10,000 USDC`);
}
/** The keeper reads its key from a file. */
const keys = new URL("../../local/", import.meta.url);
mkdirSync(keys, { recursive: true });
writeFileSync(new URL("keeper.json", keys), JSON.stringify([...keyOf("keeper").secretKey]));
