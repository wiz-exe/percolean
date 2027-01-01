/**
 * The whole life of a coin on the local chain, through the SDK, as a site would do it: launch, trade, let the keeper run, close, withdraw,
 * claim, buy the last coins of the sale, trade in the coin's own pool, move to Raydium, trade there, and read everything back. A second
 * coin moves with the last buy itself. After every transaction the accounts must be what the SDK computes for it, to the last unit. At the
 * end the vaults must have all that the books of the coins say, the list of coins and the histories must tell the same story, and a table
 * shows what every transaction took.
 *
 * Each run launches new coins with new wallets. No other keeper may run at the same time, its prices would come in between.
 *
 *   node scripts/e2e.ts
 */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import {
  type Account,
  BPS,
  CONTRACT,
  type CoinState,
  type Config,
  type Desk,
  type Keypair,
  LAMPORTS,
  MOST_BYTES,
  POOL,
  PORTFOLIO_SIZE,
  type PadEvent,
  PublicKey,
  type Refused,
  SU,
  SUPPLY,
  SOL_MINT,
  type Seen,
  TOKEN_ACCOUNT_SIZE,
  type Trade,
  type Trader,
  type TransactionInstruction,
  actions,
  amountFor,
  bytesOf,
  decodeTokenAccount,
  equityOf,
  isTooFar,
  listCoins,
  migrate,
  newCoin,
  openLaunchpad,
  pad,
  price,
  priceOf,
  quoteTrade,
  readCoinHistory,
  readConfig,
  readDesk,
  readHoldings,
  readNames,
  readTrader,
  readTraderHistory,
  sizeIn,
  sizeOf,
  tend,
  valueOfAll,
  venues,
  walkCoins,
  withdrawableOf,
} from "../sdk/src/index.ts";
import { fund, keyOf, network, rpc, sendAs } from "./local/chain.ts";

const MILLI = LAMPORTS / 1_000n;
const COIN = 1_000_000n;
const TIER = 1;
/** What is left for whoever sends the move to Raydium. */
const REWARD = 10n * MILLI;
const slippageBps = 200n;
const NAMES = { name: "Percolean", symbol: "PLATE", uri: "https://example.com/a-plate-that-is-painted-once-and-stays.json" };

if (!network.table) throw new Error("Run node scripts/local/setup.ts first.");
const { at, config } = await openLaunchpad(rpc, new PublicKey(network.pad), new PublicKey(network.core));
const { value: table } = await rpc.getAddressLookupTable(new PublicKey(network.table));
assert.ok(table, "the lookup table of networks/local.json is not on this chain: run node scripts/local/setup.ts");
const perByte = BigInt(await rpc.getMinimumBalanceForRentExemption(0)) / 128n;

const run = Date.now();
const [ann, ben, cat, dan] = ["ann", "ben", "cat", "dan"].map((name) => keyOf(`e2e ${run} ${name}`)) as [
  Keypair,
  Keypair,
  Keypair,
  Keypair,
];
await fund(20n, ann, ben, dan);
await fund(100n, cat);

// what is sent, and what it took

type Plain = Record<string, unknown>;
type Row = { what: string; bytes: number; withTable: number; units: number };
const rows: Row[] = [];
/** Every event that the histories must show, in this order. */
const story: Plain[] = [];
/** The coins of this run, and the one of the next steps. */
const mints: PublicKey[] = [];
let mint!: PublicKey;

function ok<T>(result: T | Refused): T {
  if (typeof result === "object" && result !== null && "error" in result) assert.fail(`refused: ${result.error}`);
  return result as T;
}

/** Without the classes of keys and numbers, so that a difference can be read. */
const plain = (value: unknown) => JSON.parse(JSON.stringify(value, (_, one) => (typeof one === "bigint" ? `${one}` : one)));
const same = (found: unknown, wanted: unknown, what: string) => assert.deepEqual(plain(found), plain(wanted), what);

/** What a transaction took, from the chain, and its fee. A node can confirm a transaction a moment before it can show it. */
async function measure(what: string, signature: string, instructions?: readonly TransactionInstruction[]): Promise<bigint> {
  const ask = () => rpc.getTransaction(signature, { commitment: "confirmed", maxSupportedTransactionVersion: 1 });
  let found = await ask();
  for (let tries = 0; !found && tries < 20; tries++) {
    await new Promise((done) => setTimeout(done, 200));
    found = await ask();
  }
  assert.ok(found?.meta, `${what} is not in the history of the node`);
  const { message, signatures } = found.transaction;
  assert.equal(signatures.length, 1, `${what} has one signature`);
  const withTable = 1 + 64 + message.serialize().length;
  const payer = message.staticAccountKeys[0]!;
  const bytes = instructions ? bytesOf(instructions, payer) : withTable;
  if (instructions) assert.equal(bytesOf(instructions, payer, [table!]), withTable, `${what}: bytesOf`);
  assert.ok(bytes <= MOST_BYTES, `${what} has ${bytes} bytes`);
  rows.push({ what, bytes, withTable, units: found.meta.computeUnitsConsumed! });
  return BigInt(found.meta.fee);
}

/** `fee`: what the network took from the wallet. */
type Done = { readonly signature: string; readonly slot: number; readonly fee: bigint };

/** Sends an action of the SDK with the lookup table. */
async function act(what: string, user: Keypair, action: actions.Action | Refused): Promise<Done> {
  const { instructions } = ok(action);
  const sent = await sendAs([user], instructions, [table!]);
  return { ...sent, fee: await measure(what, sent.signature, instructions) };
}

/** These events must stand in the history, in one transaction. */
function tell({ signature, slot }: Omit<Done, "fee">, ...events: (PadEvent | null)[]): void {
  const happened = events.filter((event) => event !== null);
  story.push(...happened.map((event, index) => plain({ ...event, coin: at.of(mint).coin, signature, index, slot })));
}

const look = (user: Keypair, since?: number): Promise<Desk> => readDesk(rpc, at, mint, user.publicKey, since);
const sameCoin = (found: CoinState, wanted: CoinState, what: string) => {
  same({ ...found, slot: 0 }, { ...wanted, slot: 0 }, what);
};
const sameAccount = (found: Account, wanted: Account, what: string) => {
  const markets = [...wanted.markets].filter(([id]) => found.markets.has(id));
  same([found.portfolio, ...found.markets], [wanted.portfolio, ...markets], what);
};

/** A wallet must have `change` more than before, but for the fee and for the rent of new accounts of these sizes. */
function sameWallet(now: Trader, before: Trader, change: bigint, fee: bigint, ...sizes: number[]): void {
  const rent = sizes.reduce((sum, size) => sum + BigInt(128 + size) * perByte, 0n);
  assert.equal(now.lamports, before.lamports + change - fee - rent, "the SOL in the wallet");
  assert.equal(now.wrapped, before.wrapped, "no SOL stays behind as a token");
}

/** The coin after a `tend` in this slot, and the event of its price. */
function tended(state: CoinState, slot: number): { state: CoinState; event: PadEvent | null } {
  const after = ok(tend({ ...state, slot: BigInt(slot) }));
  const event = after.price && ({ kind: "price", mark: after.price.next, after: priceOf(after.state.coin) } as const);
  return { state: after.state, event };
}

const sol = (n: bigint) => `${Number((Number(n) / Number(LAMPORTS)).toFixed(4))} SOL`;
const worth = (p: bigint) => `${(Number(valueOfAll(p)) / Number(LAMPORTS)).toFixed(2)} SOL`;
function say(what: string, { coin, market }: CoinState): void {
  const [longs, shorts] = [coin.longs, coin.shorts].map((n) => `${(n / 100n).toLocaleString("en-US")}`);
  const prices = `all coins ${worth(priceOf(coin))}, for Core ${worth(market!.markPrice)}`;
  console.log(`${what}\n    ${prices}, longs ${longs}, shorts ${shorts}`);
}

// launch

async function launch(name: string, user: Keypair, firstBuy: bigint): Promise<void> {
  const salt = actions.freshSalt(at, user.publicKey);
  const order = ok(actions.launch(at, config, { creator: user.publicKey, salt, tier: TIER, firstBuy, ...NAMES }));
  mint = order.mint;
  mints.push(mint);
  const before = await readTrader(rpc, at, user.publicKey);
  const sent = await act("launch, name and first buy", user, order);
  const { used, out, pays } = order.quote!;
  const { coin, market, ...rest } = order.quote!.state;
  const now = await look(user, sent.slot);
  const { marketId, bump, handBump, older, number } = now.state.coin;
  const slot = BigInt(sent.slot);
  const known = { marketId, bump, handBump, older, number };
  const born = { ...coin, ...known, createdSlot: slot };
  const opened = { ...market!, marketId, lastOracleSlot: slot };
  sameCoin(now.state, { ...rest, coin: born, market: opened }, "the coin after its launch");
  assert.equal(now.coins, out);
  const { coin: account, coinVault, solVault, market: inCore, maker } = at.of(mint);
  const made = [mint, account, coinVault, solVault, inCore, maker, at.metadata(mint), at.tokens(user.publicKey, mint)];
  const held = (await rpc.getMultipleAccountsInfo(made)).reduce((sum, one) => sum + BigInt(one!.lamports), 0n);
  sameWallet(now.trader, before, -held, sent.fee);
  assert.deepEqual(await readNames(rpc, at, [mint]), [{ mint, ...NAMES, mutable: false }]);
  const fresh = newCoin(at, config, TIER).coin;
  tell(
    sent,
    { kind: "launch", number, tier: TIER, after: priceOf(fresh) },
    { kind: "buy", who: user.publicKey, money: used, coins: out, price: price(used, out), after: priceOf(coin), last: false },
  );
  say(`${name} launches ${mint} for ${sol(held - pays)} of rent and buys for ${sol(pays)}`, now.state);
}

// the steps

async function push(what: string): Promise<void> {
  const before = await look(ann);
  const sent = await act(what, ann, { instructions: [pad.tend(at, { mint })] });
  const { state, event } = tended(before.state, sent.slot);
  sameCoin((await look(ann, sent.slot)).state, state, what);
  tell(sent, event);
}

/** With `move` the last buy of the sale takes the coin to Raydium as well. */
async function buy(name: string, user: Keypair, budget: bigint, move?: Config): Promise<void> {
  const before = await look(user);
  const order = ok(actions.buy(at, before, { amount: amountFor(before.state.coin, budget), slippageBps, move }));
  const { used, out, kept, pays, last } = order.quote;
  const { moves } = order;
  const first = before.coins === null;
  const what = moves ? "the last, and the move to Raydium" : last ? "the last of the sale" : first ? "first of this coin" : "";
  const sent = await act(what ? `buy, ${what}` : "buy", user, order);
  const { coin, ...rest } = order.quote.state;
  const bought = { ...rest, coin: last ? { ...coin, ended: BigInt(sent.slot) } : coin };
  const now = await look(user, sent.slot);
  const { state, event } = moves
    ? { state: ok(migrate(at, bought)), event: await movedFrom(bought, now) }
    : tended(bought, sent.slot);
  sameCoin(now.state, state, "the coin after a buy");
  assert.equal(now.coins, (before.coins ?? 0n) + out);
  sameWallet(now.trader, before.trader, (moves ? REWARD : 0n) - pays, sent.fee, ...(first ? [TOKEN_ACCOUNT_SIZE] : []));
  const done = { kind: "buy", who: user.publicKey, money: used, coins: out, price: price(used, out), after: priceOf(coin), last } as const;
  tell(sent, done, kept > 0n ? { kind: "extra", who: user.publicKey, amount: 0n, coins: kept } : null, event);
  const stays = kept > 0n ? `, and ${(kept / COIN).toLocaleString("en-US")} coins stay with the vault` : "";
  say(`${name} buys for ${sol(pays)}${stays}${moves ? ", and the coin is on Raydium" : ""}`, now.state);
}

async function sell(name: string, user: Keypair, amount: bigint): Promise<void> {
  const before = await look(user);
  const order = ok(actions.sell(at, before, { amount, slippageBps }));
  const sent = await act("sell", user, order);
  const { state, event } = tended(order.quote.state, sent.slot);
  const now = await look(user, sent.slot);
  sameCoin(now.state, state, "the coin after a sale");
  assert.equal(now.coins, before.coins! - amount);
  sameWallet(now.trader, before.trader, order.quote.paid, sent.fee);
  const money = order.quote.gross;
  const after = priceOf(order.quote.state.coin);
  tell(sent, { kind: "sell", who: user.publicKey, money, coins: amount, price: price(money, amount), after, last: false }, event);
  say(`${name} sells for ${sol(order.quote.paid)}`, now.state);
}

type Open = { readonly buys: boolean; readonly money: bigint; readonly deposit: bigint };

/** Opens a long or a short, or closes what is open. */
async function perp(what: string, name: string, user: Keypair, open?: Open): Promise<void> {
  const before = await look(user);
  const size = sizeIn(before.trader.account, before.state.coin.marketId);
  const buys = open?.buys ?? size < 0n;
  const asked: Trade = open
    ? { buys, quantity: sizeOf(open.money, priceOf(before.state.coin)), deposit: open.deposit }
    : { buys, quantity: size < 0n ? -size : size, reduce: true };
  const order = ok(open ? actions.trade(at, before, { ...asked, slippageBps }) : actions.close(at, before, { slippageBps }));
  assert.equal(order.quote.quantity, asked.quantity, "the vault fills everything");
  const sent = await act(what, user, order);

  const met = { ...before.state, slot: BigInt(sent.slot) };
  const quote = ok(quoteTrade(met, before.trader.account, { ...asked, limit: order.limit }));
  const now = await look(user, sent.slot);
  sameCoin(now.state, quote.state, `the coin after: ${what}`);
  sameAccount(now.trader.account, quote.account, `the account after: ${what}`);
  sameWallet(now.trader, before.trader, -(asked.deposit ?? 0n), sent.fee, ...(before.trader.exists ? [] : [PORTFOLIO_SIZE]));
  assert.equal(sizeIn(now.trader.account, met.coin.marketId), open ? (buys ? 1n : -1n) * asked.quantity : 0n);
  const kind = open ? (buys ? "long" : "short") : buys ? "close short" : "close long";
  const [money, coins] = [(quote.quantity * quote.price) / CONTRACT, quote.quantity * SU];
  const after = priceOf(quote.state.coin);
  const done = { kind, who: user.publicKey, money, coins, price: quote.price, after, last: false } as const;
  tell(sent, tended(before.state, sent.slot).event, done);
  say(`${name}: ${kind} of ${sol(money)}, all his money there is ${sol(equityOf(now.trader.account))}`, now.state);
}

async function withdraw(what: string, name: string, user: Keypair): Promise<void> {
  const before = await look(user);
  const amount = ok(withdrawableOf(before.trader.account));
  const sent = await act(what, user, actions.withdraw(at, before.trader, amount));
  const now = await look(user, sent.slot);
  sameWallet(now.trader, before.trader, amount, sent.fee);
  const rest = equityOf(now.trader.account);
  console.log(`${name} withdraws ${sol(amount)}${rest > 0n ? `, and ${sol(rest)} of his gain wait for the losers` : ""}`);
}

/** What the real keeper logs in one look, as a program of its own. If a request of it hangs (see chain.ts), it looks again. */
function keeperLog(): string {
  const cwd = fileURLToPath(new URL("..", import.meta.url));
  const env = { ...process.env, KEEPER_KEY: "local/keeper.json" };
  const command = ["keeper/main.ts", "--network", "local", "--once", "--priority-fee", "1"];
  for (let tries = 1; ; tries++) {
    const { status, stdout, stderr } = spawnSync(process.execPath, command, { cwd, env, encoding: "utf8" });
    if (status === 0) return stdout;
    if (tries === 3 || !stderr.includes("aborted due to timeout")) throw new Error(`the keeper failed\n${stdout}${stderr}`);
  }
}

async function keeper(): Promise<void> {
  const before = await look(ann);
  const log = keeperLog();
  const line = log.split("\n").find((one) => one.includes(` tend ${mint}: `));
  assert.ok(line, `the keeper sends a price\n${log}`);
  const signature = line.trim().split(" ").at(-1)!;
  const [status] = (await rpc.getSignatureStatuses([signature])).value;
  assert.ok(status && status.err === null, line);
  await measure("the keeper's tend", signature);
  const { state, event } = tended(before.state, status.slot);
  sameCoin((await look(ann, status.slot)).state, state, "the coin after the keeper");
  tell({ signature, slot: status.slot }, event);
  say(`the keeper: ${line.slice(line.indexOf(": ") + 2, line.lastIndexOf(";"))}`, state);
}

/** The part of the creator or of the protocol in all fees, with those that wait on Raydium. Anybody may send the protocol's. */
async function claim(what: string, by: "creator" | "protocol"): Promise<void> {
  const isCreator = by === "creator";
  const user = isCreator ? ann : dan;
  const treasury = async () => BigInt(await rpc.getBalance(config.treasury));
  const [before, had] = [await look(user), await treasury()];
  const { state, trader, raydium } = before;
  const claimed = isCreator
    ? actions.claimCreator(at, state, trader, raydium)
    : actions.claimProtocol(at, state, config, raydium, user.publicKey);
  const { amount } = ok(claimed);
  // Raydium makes the account into which it pays, and whoever sends the transaction pays for it
  const opens = raydium !== null && raydium.creatorFees > 0n && !(await rpc.getAccountInfo(at.tokens(at.of(mint).mover, SOL_MINT)));
  const sent = await act(what, user, claimed);
  const now = await look(user, sent.slot);
  sameWallet(now.trader, trader, isCreator ? amount : 0n, sent.fee, ...(opens ? [TOKEN_ACCOUNT_SIZE] : []));
  assert.equal((await treasury()) - had, isCreator ? 0n : amount, "the treasury");

  // what has come in from Raydium is what the two are owed more than before
  const more = (one: "creatorOwed" | "protocolOwed", paid: bigint) => now.state.coin[one] - state.coin[one] + paid;
  const [creator, protocol] = [more("creatorOwed", isCreator ? amount : 0n), more("protocolOwed", isCreator ? 0n : amount)];
  const all = creator + protocol;
  assert.equal(creator, (all * config.feeCreatorBps) / BPS, "the creator's part of it");
  assert.equal((now.raydium?.creatorFees ?? 0n) + (now.raydium?.collected ?? 0n), 0n, "nothing waits on Raydium");
  tell(sent, all > 0n ? { kind: "collect", amount: all, creator } : null, { kind: "claim", by, amount });
  console.log(`the ${by} gets ${sol(amount)}${all > 0n ? `, and ${sol(all)} came from Raydium` : ""}`);
}

/** The pool on Raydium has all coins that waited, and nobody can take anything out. The event says what is in it. */
async function movedFrom({ coin }: CoinState, now: Desk): Promise<PadEvent> {
  const { sol: lamports, coins } = now.raydium!;
  assert.equal(coins, coin.out, "all coins that waited are in the pool");
  assert.equal((await rpc.getTokenSupply(at.poolPlaces(mint).lpMint)).value.amount, "0", "nobody can take the pool's money");
  return { kind: "move", lamports, coins, cost: coin.aside - lamports };
}

/** What waits since the end of the sale goes to Raydium. Anybody may send it, and gets a little for it. */
async function move(name: string, user: Keypair): Promise<void> {
  const before = await look(user);
  const sent = await act("move to Raydium", user, actions.migrate(at, config, before.state, user.publicKey));
  const now = await look(user, sent.slot);
  sameCoin(now.state, ok(migrate(at, before.state)), "the coin after its move");
  sameWallet(now.trader, before.trader, REWARD, sent.fee);
  tell(sent, await movedFrom(before.state, now));
  say(`${name} moves the coin to Raydium with ${sol(now.raydium!.sol)} and gets ${sol(REWARD)}`, now.state);
  // Raydium takes trades from the next second on
  await new Promise((done) => setTimeout(done, 2_000));
}

/** A trade on the better venue, and that must be Raydium. */
async function swap(name: string, user: Keypair, order: { budget: bigint } | { amount: bigint }): Promise<void> {
  const before = await look(user);
  const isBuy = "budget" in order;
  const best = isBuy
    ? ok(venues.bestBuy(at, before, { ...order, slippageBps }))
    : ok(venues.bestSell(at, before, { ...order, slippageBps }));
  assert.equal(best.venue, "raydium");
  const sent = await act(isBuy ? "buy on Raydium" : "sell on Raydium", user, best);
  const now = await look(user, sent.slot);
  const [coins, money] = "out" in best ? [best.out, -best.pays] : [-(order as { amount: bigint }).amount, best.paid];
  assert.equal(now.coins, (before.coins ?? 0n) + coins);
  sameWallet(now.trader, before.trader, money, sent.fee, ...(before.coins === null ? [TOKEN_ACCOUNT_SIZE] : []));
  sameCoin(now.state, before.state, "a trade on Raydium leaves the coin's own pool alone");
  const { sol: has, coins: y } = now.raydium!;
  console.log(`${name} ${isBuy ? "buys" : "sells"} on Raydium for ${sol(isBuy ? -money : money)}, all coins ${worth(price(has, y))} there`);
}

/** Buys in the cheaper pool and sells in the other one, until both have about the same price. */
async function level(name: string, user: Keypair): Promise<void> {
  const before = await look(user);
  const order = venues.level(at, before);
  assert.ok(order, "the gap between the two pools pays");
  const sent = await act("level the two pools", user, order);
  const now = await look(user, sent.slot);
  const earned = now.trader.lamports - before.trader.lamports;
  assert.equal(now.coins, before.coins);
  const [a, b] = [before.state.coin, now.state.coin];
  const isBuy = b.x > a.x;
  const [money, coins] = isBuy ? [b.x - a.x, a.y - b.y] : [a.x - b.x, b.y - a.y];
  const [kind, after] = [isBuy ? "buy" : "sell", priceOf(b)] as const;
  const trade = { kind, who: user.publicKey, money, coins, price: price(money, coins), after, last: false } as const;
  tell(sent, trade, { kind: "price", mark: b.mark, after });
  say(`${name} levels the two pools with ${sol(money)} and earns ${sol(earned)}, where ${sol(order.gain)} were expected`, now.state);
}

/** What is in the vault must be what the books of the coin say. Nobody has a long or a short any more. */
async function audit({ coin, market, maker, cash }: CoinState): Promise<void> {
  const held = async (account: PublicKey) => decodeTokenAccount((await rpc.getAccountInfo(account))!.data).amount;
  const wallets = await Promise.all([ann, ben, cat, dan].map((user) => readHoldings(rpc, at, user.publicKey, [mint])));
  const kept = coin.y - coin.yEnd + coin.lp + coin.out + coin.stock;
  assert.equal(await held(at.of(mint).coinVault), kept, "the coins in the vault");
  const others = wallets.flat().reduce<bigint>((sum, n) => sum + (n ?? 0n), await held(at.poolPlaces(mint).coinVault));
  assert.equal(others, SUPPLY - kept, "the coins of everybody else");

  const made = maker ? equityOf({ portfolio: maker, markets: new Map([[coin.marketId, market!]]) }) : 0n;
  const inCore = made + market!.bankruptcyBuffer;
  const own = cash - coin.creatorOwed - coin.protocolOwed - coin.aside + inCore;
  assert.ok(own >= coin.x, `the vault lacks ${coin.x - own} lamports`);
  console.log(`the vault of ${mint} has ${sol(own)} of its own, ${sol(inCore)} of it in Core`);
  console.log(`    the coin's pool counts ${sol(coin.x)} of it, and ${sol(own - coin.x)} are earned`);
}

// the sale

await launch("ann", ann, 2_500n * MILLI);
await push("tend");
await perp("open a portfolio, deposit and long", "ben", ben, { buys: true, money: 35n * MILLI, deposit: 25n * MILLI });
for (const budget of [500n, 500n, 500n]) await buy("cat", cat, budget * MILLI);
{
  const refused = actions.trade(at, await look(dan), { buys: false, quantity: SU, deposit: 25n * MILLI, slippageBps });
  assert.deepEqual(refused, { error: 1036 }, "no short as long as the price is far behind the curve");
}
while (isTooFar((await look(ann)).state.coin, false)) await keeper();
await perp("open a portfolio, deposit and short", "dan", dan, { buys: false, money: 35n * MILLI, deposit: 25n * MILLI });
await perp("close a long", "ben", ben);
// the price runs away from the short, so this buy leaves coins with the vault
await buy("cat", cat, 5n * LAMPORTS);
await perp("close a short", "dan", dan);
await sell("cat", cat, (await look(cat)).coins! / 2n);
await withdraw("withdraw after a gain", "ben", ben);
await withdraw("withdraw after a loss", "dan", dan);
await claim("claim the creator's fees", "creator");
await claim("claim the protocol's fees", "protocol");

// the end of the sale, and the coin's own pool

assert.deepEqual(actions.migrate(at, config, (await look(ann)).state, ann.publicKey), { error: 1014 }, "nothing moves during the sale");
while ((await look(cat)).state.coin.status !== POOL) await buy("cat", cat, 30n * LAMPORTS);
{
  const { coin } = (await look(cat)).state;
  console.log(`the sale is over: ${sol(coin.aside)} wait for Raydium, ${sol(coin.x)} are in the coin's own pool`);
  assert.deepEqual(actions.keep(at, (await look(cat)).state), { error: 1015 }, "Raydium has a week to take the pool");
}
await buy("ben", ben, LAMPORTS);
await sell("cat", cat, 10_000_000n * COIN);
await perp("open a long again", "ben", ben, { buys: true, money: 400n * MILLI, deposit: 200n * MILLI });

// Raydium

await move("dan", dan);
assert.deepEqual(actions.migrate(at, config, (await look(ann)).state, ann.publicKey), { error: 1014 }, "it moves once");
await swap("cat", cat, { amount: 30_000_000n * COIN });
await swap("dan", dan, { budget: 5n * LAMPORTS });
await perp("close a long again", "ben", ben);
await claim("claim the creator's fees, also from Raydium", "creator");
await swap("cat", cat, { amount: 2_000_000n * COIN });
await claim("claim the protocol's fees, also from Raydium", "protocol");
await level("dan", dan);

// another coin, and the last buy moves it

await launch("ben", ben, LAMPORTS);
await fund(100n, cat);
while ((await look(cat)).state.coin.status !== POOL) await buy("cat", cat, 30n * LAMPORTS, config);

// the books, and everything read back

const list = await listCoins(rpc, at);
assert.deepEqual(list.map((one) => one.coin.number), list.map((_, n) => BigInt(list.length - n)), "newest first, none missing");
const { newest } = await readConfig(rpc, at);
const walked = await walkCoins(rpc, at, newest, 3);
same(walked.map((one) => one.coin), list.slice(0, 3).map((one) => one.coin), "the list by `older`");

const told = (events: readonly Seen[]) => events.map(({ time: _, ...event }) => event);
for (mint of mints) {
  const { state, coins } = await look(ann);
  await audit(state);
  sameCoin(list.find((one) => one.coin.mint.equals(mint))!, state, "the coin in the list");
  assert.deepEqual(await readHoldings(rpc, at, ann.publicKey, [mint]), [coins]);
  const history = await readCoinHistory(rpc, at, mint);
  same(told(history.events), story.filter((one) => one.coin === at.of(mint).coin.toBase58()), "the history of the coin");
}
const perps = new Set(["long", "short", "close long", "close short"]);
for (const user of [ben, dan]) {
  const own = await readTraderHistory(rpc, at, user.publicKey);
  const wanted = story.filter((one) => perps.has(String(one.kind)) && one.who === user.publicKey.toBase58());
  same(told(own.events), wanted, "the history of a trader");
  assert.ok(wanted.length >= 2);
}

console.log(`\n${story.length} events in the histories, ${list.length} coins in the list. Everything is as the SDK computed it.\n`);
const WIDTHS = [44, 8, 13, 16];
const line = (cells: string[]) => cells.map((cell, n) => (n ? cell.padStart(WIDTHS[n]!) : cell.padEnd(WIDTHS[n]!))).join("");
console.log(line(["transaction", "bytes", "with table", "compute units"]));
for (const { what, bytes, withTable, units } of rows) {
  console.log(line([what, ...[bytes, withTable, units].map((n) => n.toLocaleString("en-US"))]));
}
