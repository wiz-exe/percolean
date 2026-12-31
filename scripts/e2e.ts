/**
 * The whole story on the local chain, through the SDK, as a site would do it: launch, trade, let the keeper run, close,
 * withdraw, claim, and read everything back. After every transaction the accounts must be what the SDK computes for it, to the
 * last unit. At the end the list of coins and the history must tell the same story, and a table shows what every transaction
 * took.
 *
 * Each run launches a new coin with new wallets. No other keeper may run at the same time, its prices would come in between.
 *
 *   node scripts/e2e.ts
 */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { fileURLToPath } from "node:url";
import {
  type Account,
  CONTRACT,
  type CoinState,
  type Desk,
  type Keypair,
  MOST_BYTES,
  type PadEvent,
  PublicKey,
  type Refused,
  SU,
  type Seen,
  type Trade,
  type TransactionInstruction,
  actions,
  amountFor,
  bytesOf,
  equityOf,
  listCoins,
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
  readTraderHistory,
  sizeIn,
  sizeOf,
  tend,
  valueOfAll,
  walkCoins,
  withdrawableOf,
} from "../sdk/src/index.ts";
import { fund, keyOf, network, rpc, sendAs } from "./local/chain.ts";

const USD = 1_000_000n;
const TIER = 1;
const slippageBps = 200n;
const NAMES = { name: "Percolean", symbol: "PLATE", uri: "https://example.com/a-plate-that-is-painted-once-and-stays.json" };

if (!network.usdc || !network.table) throw new Error("Run node scripts/local/setup.ts first.");
const { at, config } = await openLaunchpad(rpc, new PublicKey(network.pad), new PublicKey(network.core));
const { value: table } = await rpc.getAddressLookupTable(new PublicKey(network.table));
assert.ok(table, "the lookup table of networks/local.json is not on this chain: run node scripts/local/setup.ts");

const run = Date.now();
const [ann, ben, cat, dan] = ["ann", "ben", "cat", "dan"].map((name) => keyOf(`e2e ${run} ${name}`)) as [
  Keypair,
  Keypair,
  Keypair,
  Keypair,
];
for (const user of [ann, ben, cat, dan]) await fund(at, user, 10n, 1_000n);

// what is sent, and what it took

type Plain = Record<string, unknown>;
type Row = { what: string; bytes: number; withTable: number; units: number };
const rows: Row[] = [];
/** Every event that the history must show, in this order. */
const story: Plain[] = [];

function ok<T>(result: T | Refused): T {
  if (typeof result === "object" && result !== null && "error" in result) assert.fail(`refused: ${result.error}`);
  return result as T;
}

/** Without the classes of keys and numbers, so that a difference can be read. */
const plain = (value: unknown) => JSON.parse(JSON.stringify(value, (_, one) => (typeof one === "bigint" ? `${one}` : one)));
const same = (found: unknown, wanted: unknown, what: string) => assert.deepEqual(plain(found), plain(wanted), what);

/** What a transaction took, from the chain. A node can confirm a transaction a moment before it can show it. */
async function measure(what: string, signature: string, instructions?: readonly TransactionInstruction[]): Promise<void> {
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
}

type Done = { readonly signature: string; readonly slot: number };

/** Sends an action of the SDK with the lookup table. */
async function act(what: string, user: Keypair, action: actions.Action | Refused): Promise<Done> {
  const { instructions } = ok(action);
  const sent = await sendAs([user], instructions, [table!]);
  await measure(what, sent.signature, instructions);
  return sent;
}

/** These events must stand in the history, in one transaction. */
function tell({ signature, slot }: Done, ...events: (PadEvent | null)[]): void {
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

/** The coin after a `tend` in this slot, and the event of its price. */
function tended(state: CoinState, slot: number): { state: CoinState; event: PadEvent | null } {
  const after = ok(tend({ ...state, slot: BigInt(slot) }));
  const event = after.price && ({ kind: "price", mark: after.price.next, after: priceOf(after.state.coin) } as const);
  return { state: after.state, event };
}

const dollars = (n: bigint) => `$${(Number(n) / 1e6).toFixed(2)}`;
const worth = (p: bigint) => `$${(Number(valueOfAll(p)) / 1e6).toLocaleString("en-US", { maximumFractionDigits: 0 })}`;
function say(what: string, { coin, market }: CoinState): void {
  const [longs, shorts] = [coin.longs, coin.shorts].map((n) => `${(n / 100n).toLocaleString("en-US")}`);
  const prices = `all coins ${worth(priceOf(coin))}, for Core ${worth(market!.markPrice)}`;
  console.log(`${what}\n    ${prices}, longs ${longs}, shorts ${shorts}`);
}

// launch

const launched = ok(
  actions.launch(at, config, { creator: ann.publicKey, salt: randomBytes(32), tier: TIER, firstBuy: 250n * USD, ...NAMES }),
);
const mint = launched.mint;
{
  const sent = await act("launch, name and first buy", ann, launched);
  const { coin, market, ...rest } = launched.quote!.state;
  const now = await look(ann, sent.slot);
  const { marketId, bump, handBump, older, number } = now.state.coin;
  const slot = BigInt(sent.slot);
  const known = { marketId, bump, handBump, older, number };
  const born = { ...coin, ...known, createdSlot: slot };
  const opened = { ...market!, marketId, lastOracleSlot: slot };
  sameCoin(now.state, { ...rest, coin: born, market: opened }, "the coin after its launch");
  assert.equal(now.coins, launched.quote!.out);
  assert.equal(now.trader.usdc, 1_000n * USD - launched.quote!.pays);
  assert.deepEqual(await readNames(rpc, at, [mint]), [{ mint, ...NAMES }]);
  const fresh = newCoin(at, config, TIER).coin;
  const { used, out } = launched.quote!;
  tell(
    sent,
    { kind: "launch", number, tier: TIER, after: priceOf(fresh) },
    { kind: "buy", who: ann.publicKey, money: used, coins: out, price: price(used, out), after: priceOf(coin), last: false },
  );
  say(`ann launches ${mint} and buys for ${dollars(launched.quote!.pays)}`, now.state);
}

// the steps

async function push(what: string): Promise<void> {
  const before = await look(ann);
  const sent = await act(what, ann, { instructions: [pad.tend(at, { mint })] });
  const { state, event } = tended(before.state, sent.slot);
  sameCoin((await look(ann, sent.slot)).state, state, what);
  tell(sent, event);
}

async function buy(name: string, user: Keypair, budget: bigint): Promise<void> {
  const before = await look(user);
  const order = ok(actions.buy(at, before, { amount: amountFor(before.state.coin, budget), slippageBps }));
  const first = before.coins === null;
  const sent = await act(first ? "buy, first of this coin" : "buy", user, order);
  const { state, event } = tended(order.quote.state, sent.slot);
  const now = await look(user, sent.slot);
  sameCoin(now.state, state, "the coin after a buy");
  assert.equal(now.coins, (before.coins ?? 0n) + order.quote.out);
  assert.equal(now.trader.usdc, before.trader.usdc! - order.quote.pays);
  const { used, out } = order.quote;
  const after = priceOf(order.quote.state.coin);
  tell(sent, { kind: "buy", who: user.publicKey, money: used, coins: out, price: price(used, out), after, last: false }, event);
  say(`${name} buys for ${dollars(order.quote.pays)}`, now.state);
}

async function sell(name: string, user: Keypair, amount: bigint): Promise<void> {
  const before = await look(user);
  const order = ok(actions.sell(at, before, { amount, slippageBps }));
  const sent = await act("sell", user, order);
  const { state, event } = tended(order.quote.state, sent.slot);
  const now = await look(user, sent.slot);
  sameCoin(now.state, state, "the coin after a sale");
  assert.equal(now.coins, before.coins! - amount);
  assert.equal(now.trader.usdc, before.trader.usdc! + order.quote.paid);
  const money = order.quote.gross;
  const after = priceOf(order.quote.state.coin);
  tell(sent, { kind: "sell", who: user.publicKey, money, coins: amount, price: price(money, amount), after, last: false }, event);
  say(`${name} sells for ${dollars(order.quote.paid)}`, now.state);
}

type Open = { readonly buys: boolean; readonly dollars: bigint; readonly deposit: bigint };

/** Opens a long or a short, or closes what is open. */
async function perp(what: string, name: string, user: Keypair, open?: Open): Promise<void> {
  const before = await look(user);
  const size = sizeIn(before.trader.account, before.state.coin.marketId);
  const buys = open?.buys ?? size < 0n;
  const asked: Trade = open
    ? { buys, quantity: sizeOf(open.dollars, priceOf(before.state.coin)), deposit: open.deposit }
    : { buys, quantity: size < 0n ? -size : size, reduce: true };
  const order = ok(open ? actions.trade(at, before, { ...asked, slippageBps }) : actions.close(at, before, { slippageBps }));
  assert.equal(order.quote.quantity, asked.quantity, "the vault fills everything");
  const sent = await act(what, user, order);

  const met = { ...before.state, slot: BigInt(sent.slot) };
  const quote = ok(quoteTrade(met, before.trader.account, { ...asked, limit: order.limit }));
  const now = await look(user, sent.slot);
  sameCoin(now.state, quote.state, `the coin after: ${what}`);
  sameAccount(now.trader.account, quote.account, `the account after: ${what}`);
  assert.equal(now.trader.usdc, before.trader.usdc! - (asked.deposit ?? 0n));
  assert.equal(sizeIn(now.trader.account, met.coin.marketId), open ? (buys ? 1n : -1n) * asked.quantity : 0n);
  const kind = open ? (buys ? "long" : "short") : buys ? "close short" : "close long";
  const [money, coins] = [(quote.quantity * quote.price) / CONTRACT, quote.quantity * SU];
  const after = priceOf(quote.state.coin);
  const done = { kind, who: user.publicKey, money, coins, price: quote.price, after, last: false } as const;
  tell(sent, tended(before.state, sent.slot).event, done);
  say(`${name}: ${kind} of ${dollars(money)}, all his money there is ${dollars(equityOf(now.trader.account))}`, now.state);
}

async function withdraw(what: string, name: string, user: Keypair): Promise<void> {
  const before = await look(user);
  const amount = ok(withdrawableOf(before.trader.account));
  const sent = await act(what, user, actions.withdraw(at, before.trader, amount));
  const now = await look(user, sent.slot);
  assert.equal(now.trader.usdc, before.trader.usdc! + amount);
  const rest = equityOf(now.trader.account);
  console.log(`${name} withdraws ${dollars(amount)}${rest > 0n ? `, and ${dollars(rest)} of his gain wait for the losers` : ""}`);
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

// the story

await push("tend");
await perp("open a portfolio, deposit and long", "ben", ben, { buys: true, dollars: 40n * USD, deposit: 25n * USD });
for (const budget of [60n, 60n, 60n]) await buy("cat", cat, budget * USD);
await keeper();
await perp("open a portfolio, deposit and short", "dan", dan, { buys: false, dollars: 30n * USD, deposit: 20n * USD });
await perp("close a long", "ben", ben);
await perp("close a short", "dan", dan);
await sell("cat", cat, (await look(cat)).coins! / 2n);
await withdraw("withdraw after a gain", "ben", ben);
await withdraw("withdraw after a loss", "dan", dan);
{
  const before = await look(ann);
  const order = ok(actions.claimCreator(at, before.state, before.trader));
  assert.equal(order.amount, before.state.coin.creatorOwed, "all fees can be claimed");
  const sent = await act("claim the creator's fees", ann, order);
  const now = await look(ann, sent.slot);
  assert.equal(now.trader.usdc, before.trader.usdc! + order.amount);
  assert.equal(now.state.coin.creatorOwed, 0n);
  tell(sent, { kind: "claim", by: "creator", amount: order.amount });
  console.log(`ann claims ${dollars(order.amount)}`);
}

// read it back

const { state, coins } = await look(ann);
const list = await listCoins(rpc, at);
sameCoin(list.find((one) => one.coin.mint.equals(mint))!, state, "the coin in the list");
assert.deepEqual(list.map((one) => one.coin.number), list.map((_, n) => BigInt(list.length - n)), "newest first, none missing");
const { newest } = await readConfig(rpc, at);
const walked = await walkCoins(rpc, at, newest, 3);
same(walked.map((one) => one.coin), list.slice(0, 3).map((one) => one.coin), "the list by `older`");
assert.deepEqual(await readHoldings(rpc, at, ann.publicKey, [mint]), [coins]);

const history = await readCoinHistory(rpc, at, mint);
const told = (events: readonly Seen[]) => events.map(({ time: _, ...event }) => event);
same(told(history.events), story, "the history of the coin");
const perps = new Set(["long", "short", "close long", "close short"]);
for (const user of [ben, dan]) {
  const own = await readTraderHistory(rpc, at, user.publicKey);
  const wanted = story.filter((one) => perps.has(String(one.kind)) && one.who === user.publicKey.toBase58());
  same(told(own.events), wanted, "the history of a trader");
  assert.equal(wanted.length, 2);
}

console.log(`\n${story.length} events in the history, ${list.length} coins in the list. Everything is as the SDK computed it.\n`);
const WIDTHS = [36, 8, 13, 16];
const line = (cells: string[]) => cells.map((cell, n) => (n ? cell.padStart(WIDTHS[n]!) : cell.padEnd(WIDTHS[n]!))).join("");
console.log(line(["transaction", "bytes", "with table", "compute units"]));
for (const { what, bytes, withTable, units } of rows) {
  console.log(line([what, ...[bytes, withTable, units].map((n) => n.toLocaleString("en-US"))]));
}
