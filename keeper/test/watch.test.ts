/** The reader with a memory, against a node that is behind, fails, or has junk in it. */
import assert from "node:assert/strict";
import { afterEach, beforeEach, mock, test } from "node:test";
import { LAMPORTS, NOBODY, POOL, RESOLVED } from "../../sdk/src/index.ts";
import { type Look, deeds } from "../decide.ts";
import { Watch } from "../watch.ts";
import { TERMS } from "../../scripts/terms.ts";
import { type FakeCoin, FakeNode, newKey } from "./fake.ts";

const KEEPER = newKey();
const NOTHING: ReadonlySet<string> = new Set();
const SECOND = 1_000;
/** So much money on the curve, in thousandths of a SOL. */
const bought = (milli: bigint) => ({ x: TERMS.x0 + milli * 1_000_000n });

let node: FakeNode;
let watch: Watch;
let said: string[];

beforeEach(() => {
  mock.timers.enable({ apis: ["Date"], now: 1_800_000_000_000 });
  [node, said] = [new FakeNode(), []];
  watch = new Watch(node, node.at, KEEPER, (name, text) => void said.push(`${name}: ${text}`));
});
afterEach(() => mock.timers.reset());

/** A second later: five slots, and what the node was asked for this look. */
async function look(mints = NOTHING, ms = SECOND): Promise<{ look: Look; asked: FakeNode["asked"] }> {
  mock.timers.tick(ms);
  node.slot += 5;
  node.asked = [];
  return { look: await watch.look(0, mints), asked: node.asked };
}

const mintsOf = ({ coins }: Look) => coins.map(({ coin }) => coin.mint.toBase58()).sort();
const namesOf = (...coins: FakeCoin[]) => coins.map(({ mint }) => mint.toBase58()).sort();
const ownersOf = ({ folios }: Look) => {
  return folios.filter((f) => f.portfolio.matcherCtx.equals(NOBODY)).map((f) => String(f.portfolio.owner)).sort();
};
const launch = (count: number) => Array.from({ length: count }, () => node.launch());

test("a quiet launchpad: two lists at the start, and then one request in every look", async () => {
  launch(10);
  assert.deepEqual((await look()).asked, ["coins", "portfolios", 4 + 10]);
  for (let n = 0; n < 5; n++) {
    const { look: seen, asked } = await look();
    assert.deepEqual(asked, [4 + 10]);
    assert.deepEqual([seen.coins, seen.folios], [[], []]);
  }
});

test("busy coins and their people are in one request, and the quiet coins fill it up", async () => {
  const [one, two] = launch(300);
  const users = Array.from({ length: 30 }, () => node.user());
  for (const [n, user] of users.entries()) node.hold(user, n % 2 ? one! : two!, BigInt(n) * 1_000n + 1_000n);
  // everything of two more coins has to be read, because there is a position
  assert.deepEqual((await look()).asked, ["coins", "portfolios", 100, 100, 100, 34, 8]);
  const { look: seen, asked } = await look();
  assert.deepEqual(asked, [100]);
  assert.deepEqual(mintsOf(seen), namesOf(one!, two!));
  assert.deepEqual(ownersOf(seen), users.map(String).sort());
  // the vaults are there as well, and everything is from the same slot
  assert.equal(seen.folios.length, 32);
  assert.deepEqual([...new Set(seen.coins.map((c) => c.slot))], [BigInt(node.slot + 2)]);
});

test("a new coin costs one request, and is there with its market", async () => {
  launch(3);
  await look();
  const coin = node.launch();
  const { look: seen, asked } = await look();
  assert.deepEqual(asked, [4 + 3, 4]);
  assert.deepEqual(mintsOf(seen), namesOf(coin));
  assert.deepEqual((await look()).asked, [4 + 4]);
});

test("a few new coins are found one behind the other, and many with a list", async () => {
  launch(2);
  await look();
  const few = launch(4);
  assert.deepEqual(mintsOf((await look()).look), namesOf(...few));

  launch(30);
  for (let n = 0; n < 8; n++) assert.ok((await look()).asked.every((one) => typeof one === "number"));
  // not sooner than ten seconds after the last list
  assert.ok((await look()).asked.includes("coins"));
  await look();
  assert.deepEqual((await look()).asked, [4 + 36]);
  assert.deepEqual(said, []);
});

test("somebody new in a quiet coin is found with one list, and is in the same look", async () => {
  const [, coin] = launch(3);
  const [ann, ben] = [node.user(), node.user()];
  await look();
  node.hold(ann, coin!, 5_000n);
  const { look: seen, asked } = await look(NOTHING, 3 * SECOND);
  // it stirs, the rest of it is read, a second look has the gap as well, then the list, and a look with her
  assert.deepEqual(asked, [4 + 3, 4, 4 + 4 + 2, "portfolios", 4 + 4 + 1 + 2]);
  assert.deepEqual([mintsOf(seen), ownersOf(seen)], [namesOf(coin!), [String(ann)]]);

  // a second one in the same coin, and the first one goes on
  node.hold(ben, coin!, -2_000n);
  node.hold(ann, coin!, 6_000n);
  const next = await look(NOTHING, 3 * SECOND);
  assert.equal(next.asked.filter((one) => one === "portfolios").length, 1);
  assert.deepEqual(ownersOf(next.look), [ann, ben].map(String).sort());
  assert.deepEqual((await look()).asked, [4 + 4 + 2 + 2]);
});

test("whoever closes his position is forgotten, and the coin is quiet again", async () => {
  const [coin] = launch(2);
  const ann = node.user();
  node.hold(ann, coin!, 5_000n);
  await look();
  assert.deepEqual(ownersOf((await look()).look), [String(ann)]);
  node.hold(ann, coin!, 0n);
  const { look: seen } = await look();
  assert.deepEqual([mintsOf(seen), ownersOf(seen)], [namesOf(coin!), []]);
  const { look: after, asked } = await look();
  assert.deepEqual([asked, after.coins], [[4 + 2], []]);
});

test("a coin stays in the look as long as something in it is due", async () => {
  const [coin] = launch(2);
  coin!.market = { ...coin!.market, lastOracleSlot: BigInt(node.slot - 800_000) };
  const { look: seen } = await look();
  assert.deepEqual(deeds(seen).map((deed) => [deed.mint, deed.why]), [[String(coin!.mint), "the price is old"]]);
  assert.deepEqual(mintsOf((await look(new Set(namesOf(coin!)))).look), namesOf(coin!));
  coin!.market = { ...coin!.market, lastOracleSlot: BigInt(node.slot) };
  await look();
  assert.deepEqual((await look()).look.coins, []);
});

test("more busy coins than a look has room for take turns, and the one in which something is due is in every look", async () => {
  const coins = launch(620);
  const users = Array.from({ length: 78 }, () => node.user());
  for (const [n, coin] of coins.entries()) node.hold(users[Math.floor(n / 8)]!, coin, 5_000n);
  const first = await look();
  const due = coins.find(({ mint }) => mintsOf(first.look).includes(String(mint)))!;
  const second = await look(new Set(namesOf(due)));
  assert.equal(second.asked.length, 21);
  for (const { look: seen } of [first, second]) assert.equal(seen.coins.length, 500);
  assert.equal(new Set([first, second].flatMap((one) => mintsOf(one.look))).size, 620);
  assert.ok(mintsOf(second.look).includes(String(due.mint)));
  assert.deepEqual(said, []);
});

test("of 700 people the largest and those for whom something is due are in every look, and the others take turns", async () => {
  const [coin] = launch(1);
  const users = Array.from({ length: 700 }, () => node.user());
  for (const user of users) node.hold(user, coin!, 1_000n);
  const [large, waiting] = [String(users[600]), String(users[650])];
  node.margins.set(large, 5_000_000n);
  await look();

  const due = new Set([String(node.at.portfolio(users[650]!))]);
  const turns: string[][] = [];
  for (let n = 0; n < 3; n++) {
    // whoever has been read has the new amount
    node.capital++;
    const { look: seen, asked } = await look(due);
    assert.deepEqual(asked, [100, 100, 100, 8]);
    assert.deepEqual(ownersOf(seen), users.map(String).sort());
    turns.push(ownersOf({ ...seen, folios: seen.folios.filter((f) => f.portfolio.capital === node.capital) }));
  }
  for (const read of turns) assert.ok(read.length === 300 && read.includes(large) && read.includes(waiting));
  assert.equal(new Set(turns.flat()).size, 700);

  // it is not his turn, but the sums of the market show that somebody has traded
  const ann = users.find((user) => turns[2]!.includes(String(user)) && ![large, waiting].includes(String(user)))!;
  node.hold(ann, coin!, 9_000n);
  const { look: seen, asked } = await look();
  assert.deepEqual(asked, [100, 100, 100, 8, 100, 100, 100, 100, 100, 100, 100, 8]);
  assert.equal(seen.folios.find((f) => f.portfolio.owner.equals(ann))!.portfolio.positions[0]!.rawBasis, 9_000n);
  assert.deepEqual((await look()).asked, [100, 100, 100, 8]);
  assert.deepEqual(said, []);
});

test("250 coins: each is looked at within six seconds, and costs no request of its own", async () => {
  const coins = launch(250);
  const ann = node.user();
  await look();
  for (const pause of [1, 2, 3]) {
    const { asked } = await look(NOTHING, pause * SECOND);
    assert.deepEqual(asked, pause < 3 ? [100] : [100, 100]);
  }
  // a request has room for 96 of them, and the more looks there are the sooner it is the turn of each
  for (const [pause, most] of [[1, 3], [3, 6]] as const) {
    for (const n of [0, 77, 140, 249]) {
      node.hold(ann, coins[n]!, 7_000n);
      let time = 0;
      for (let seen: Look | null = null; !seen || seen.coins.length === 0; time += pause) {
        ({ look: seen } = await look(NOTHING, pause * SECOND));
      }
      assert.ok(time <= most, `coin ${n} after ${time} seconds`);
      node.hold(ann, coins[n]!, 0n);
      for (let more = 0; more < 4; more++) await look();
    }
  }
});

test("a node that is behind is asked again, and no answer is older than the last one", async () => {
  launch(250);
  await look();
  // one answer of the same look is four slots behind the other one
  node.behind = [0, 4];
  const { asked } = await look(NOTHING, 3 * SECOND);
  assert.equal(asked.length, 3);
  // and now all nodes are before the last look
  node.behind = [9, 9];
  const late = await look();
  assert.ok(late.asked.length > 1);
  assert.deepEqual(said, []);
});

test("a node that once was far ahead does not stop the keeper", async () => {
  launch(2);
  await look();
  node.behind = [-100_000];
  await look();
  node.behind = Array(20).fill(0);
  await assert.rejects(look(), /context slot/);
  assert.deepEqual((await look()).asked, [4 + 2]);
});

test("after a failed request the memory is as good as before", async () => {
  const [coin] = launch(20);
  const ann = node.user();
  node.hold(ann, coin!, 5_000n);
  await look();
  node.failures = ["fetch failed"];
  await assert.rejects(look(), /fetch failed/);
  const { look: seen, asked } = await look();
  assert.deepEqual([asked, ownersOf(seen)], [[4 + 4 + 1 + 19], [String(ann)]]);
});

test("without the first list there is nothing to look at, and it is tried again", async () => {
  launch(2);
  node.failures = ["429 Too Many Requests"];
  await assert.rejects(look(), /429/);
  assert.deepEqual((await look()).asked, ["coins", "portfolios", 4 + 2]);
});

test("a list that fails later stops nothing", async () => {
  const [coin] = launch(3);
  const ann = node.user();
  await look();
  node.hold(ann, coin!, 5_000n);
  // it stirs, the rest of it is read, and a second look: then comes the list
  node.then = [() => {}, () => {}, () => void node.failures.push("503 Service Unavailable")];
  const { look: seen } = await look(NOTHING, 3 * SECOND);
  assert.deepEqual([mintsOf(seen), ownersOf(seen)], [namesOf(coin!), []]);
  assert.match(said.join(), /^no list: Error: 503/);
  for (let n = 0; n < 3; n++) await look();
  assert.deepEqual(ownersOf((await look()).look), [String(ann)]);
});

test("junk is left out, also if the node does not filter", async () => {
  const [coin] = launch(3);
  const ann = node.user();
  node.hold(ann, coin!, 5_000n);
  for (const owner of [node.at.pad, node.at.core]) {
    for (const size of [0, 1, 472, 512, 704, 904]) {
      node.others.set(newKey().toBase58(), { owner, lamports: 1, data: new Uint8Array(size) });
    }
  }
  for (const filters of [true, false]) {
    node.filters = filters;
    watch = new Watch(node, node.at, KEEPER, (name, text) => void said.push(`${name}: ${text}`));
    await look();
    const { look: seen, asked } = await look();
    assert.deepEqual([asked, mintsOf(seen), ownersOf(seen)], [[4 + 4 + 1 + 2], namesOf(coin!), [String(ann)]]);
  }
  assert.deepEqual(said, []);
});

test("a coin that cannot be read is said to be so, and the others are there", async () => {
  const [good, bad] = launch(3);
  const ann = node.user();
  for (const coin of [good!, bad!]) node.hold(ann, coin, 5_000n);
  await look();
  const { market } = node.at.of(bad!.mint);
  const accounts = node.accounts.bind(node);
  node.accounts = () => accounts().set(market.toBase58(), { owner: node.at.core, lamports: 1, data: new Uint8Array(472) });
  const { look: seen } = await look();
  assert.deepEqual(mintsOf(seen), namesOf(good!));
  assert.ok(said.every((line) => line === `coin ${bad!.mint}: its accounts cannot be read`) && said.length > 0, said.join("\n"));
});

test("a gap that no list closes is worth fewer and fewer lists", async () => {
  const [coin] = launch(2);
  const ann = node.user();
  node.hold(ann, coin!, 5_000n);
  node.hidden.add(node.at.portfolio(ann).toBase58());
  const times: number[] = [];
  for (let second = 0; second < 100; second++) if ((await look()).asked.includes("portfolios")) times.push(second);
  assert.deepEqual(times, [0, 3, 6, 12, 24, 48, 96]);
});

test("somebody who trades between two requests is no gap", async () => {
  const [coin] = launch(200);
  const users = Array.from({ length: 120 }, () => node.user());
  for (const user of users) node.hold(user, coin!, 5_000n);
  await look();
  for (let n = 0; n < 5; n++) await look();
  // the market is in the first answer, and he in the second one
  node.then = [() => node.hold(users[110]!, coin!, 9_000n)];
  const { look: seen, asked } = await look();
  assert.ok(asked.every((one) => typeof one === "number"), asked.join());
  assert.equal(seen.coins[0]!.market!.rawBasisLong, 120n * 5_000n + 4_000n);
});

test("every ten minutes a list shows what no market does, and only coins that people buy get a new market", async () => {
  const over = { market: null, maker: null };
  const [loved, left] = [500n, 499n].map((milli) => node.launch({ ...over, coin: bought(milli) }));
  // one that never had a market is left to its creator
  node.launch({ ...over, coin: { market: NOBODY, maker: NOBODY, ...bought(2_000n) } });
  const lost = node.launch({ maker: null, coin: bought(900n) });
  const opens = (seen: Look) => deeds(seen).map((deed) => deed.name).sort();
  const wanted = [loved!, lost].map(({ mint }) => `open ${mint}`).sort();
  assert.deepEqual(opens((await look()).look), wanted);
  // somebody buys
  left!.coin = bought(500n);
  assert.deepEqual((await look()).look.coins, []);
  const { look: seen, asked } = await look(NOTHING, 600 * SECOND);
  assert.ok(asked.includes("coins") && asked.includes("portfolios"));
  assert.deepEqual(opens(seen), [...wanted, `open ${left!.mint}`].sort());
});

test("coins that nobody buys cost nothing but an address, and a second one in every minute, whatever they lack", async () => {
  for (let n = 0; n < 60; n++) node.launch({ market: null, maker: null, coin: bought(499n) });
  // each of them is read once
  await look();
  for (const [second, requests] of [[1, [4 + 60]], [2, [4 + 60]], [600, [100, 4 + 20]], [2, [4 + 60]]] as const) {
    const { look: seen, asked } = await look(NOTHING, second * SECOND);
    assert.deepEqual([asked.filter((one) => typeof one === "number"), seen.coins], [requests, []]);
  }
});

test("a quiet coin that is sold out is there in the next round if much was on its curve, and else within a minute", async () => {
  const [small, large] = [1_000n, 10_000n].map((milli) => node.launch({ coin: bought(milli) }));
  await look();
  // in every look there is the market of each, and the account of the large one
  assert.deepEqual((await look()).asked, [4 + 3]);
  for (const [coin, most] of [[large!, 1], [small!, 60]] as const) {
    coin.coin = { ...coin.coin, status: POOL, aside: 60n * LAMPORTS, ended: BigInt(node.slot) };
    let time = 0;
    for (let seen: Look | null = null; !seen || seen.coins.length === 0; time++) ({ look: seen } = await look());
    assert.ok(time <= most, `after ${time} seconds`);
    const { look: seen } = await look(new Set(namesOf(coin)));
    assert.deepEqual(deeds(seen).map((deed) => [deed.name, deed.isLate]), [[`move ${coin.mint} to Raydium`, true]]);
    node.move(coin);
    await look();
  }
  assert.deepEqual(said, []);
});

test("the pools of busy coins are in every look, and those of the others now and then", async () => {
  const coins = launch(40);
  const ann = node.user();
  for (const coin of coins) node.move(coin);
  const busy = coins.slice(0, 7);
  for (const coin of busy) node.hold(ann, coin, 5_000n);
  await look();
  // four addresses for the keeper, one for her, four for each busy coin and one for each other one, and six for a pool
  const least = 4 + 1 + 4 * 7 + 33 + 6 * 7;
  const counts: number[] = [];
  for (let second = 0; second < 60; second++) {
    const { look: seen, asked } = await look();
    assert.deepEqual([...seen.pools.keys()].sort(), namesOf(...busy));
    counts.push(asked.reduce((all: number, one) => all + Number(one), 0) - least);
  }
  // at first nobody has looked at the others, and then each of them has its turn once in a minute: two requests, now and then a third one
  assert.ok(counts.every((more) => more <= 7 * 9), counts.join());
});

test("fees that wait on Raydium, and two prices that are apart, wake a quiet coin", async () => {
  const [rich, apart, other] = launch(3);
  const pools = [rich!, apart!, other!].map((coin) => node.move(coin));
  await look();
  for (let n = 0; n < 61; n++) assert.deepEqual((await look()).look.coins, []);
  pools[0]!.record = { creatorSol: 30_000_000n };
  pools[0]!.collected = 20_000_000n;
  pools[1]!.sol = (pools[1]!.sol * 103n) / 100n;
  const found = new Set<string>();
  for (let n = 0; n < 61; n++) {
    const { look: seen } = await look();
    for (const mint of mintsOf(seen)) found.add(mint);
    for (const pool of seen.pools.values()) assert.equal(pool.coins, null);
  }
  assert.deepEqual([...found].sort(), namesOf(rich!, apart!));
  assert.deepEqual(said, []);
});

test("a coin that was launched without a market is there as soon as it has got one", async () => {
  launch(2);
  const coin = node.launch({ market: null, maker: null, coin: { market: NOBODY, maker: NOBODY } });
  const ann = node.user();
  await look();
  assert.deepEqual((await look()).asked, [4 + 3]);
  [coin.coin, coin.market, coin.maker] = [{}, {}, {}];
  node.hold(ann, coin, 5_000n);
  const { look: seen } = await look(NOTHING, 3 * SECOND);
  assert.deepEqual([mintsOf(seen), ownersOf(seen)], [namesOf(coin), [String(ann)]]);
});

test("a market that ends wakes its coin, and the gains that wait in it count", async () => {
  const coins = launch(3);
  await look();
  coins[1]!.market = { ...coins[1]!.market, status: RESOLVED, resolvedDen: 1n };
  assert.deepEqual(mintsOf((await look()).look), namesOf(coins[1]!));
  assert.deepEqual(mintsOf((await look()).look), namesOf(coins[1]!));
  coins[1]!.market = null;
  assert.deepEqual(mintsOf((await look()).look), namesOf(coins[1]!));
  assert.deepEqual(mintsOf((await look()).look), []);
  coins[1]!.market = { lastOracleSlot: BigInt(node.slot) };
  assert.deepEqual(mintsOf((await look()).look), namesOf(coins[1]!));
});

test("a position of the keeper himself is in the look", async () => {
  const [coin] = launch(2);
  node.user(KEEPER);
  node.hold(KEEPER, coin!, 3_000n);
  await look();
  const { look: seen, asked } = await look();
  assert.deepEqual(asked, [4 + 4 + 1]);
  assert.equal(seen.keeper.account.markets.size, 1);
  assert.deepEqual(ownersOf(seen), [String(KEEPER)]);
});
