import assert from "node:assert/strict";
import { test } from "node:test";
import { type History, NOBODY, type Page, type Seen } from "percolean-sdk";
import { ENOUGH, isIncomplete, join, readBack, readNew, type Tape } from "./tape.ts";

const PAGE = 10;

/// A node that knows these transactions, the oldest first: "t" for a trade and "p" for a new price. It answers like the SDK, ten at a time.
function node(kinds: string) {
  const place = (n: number) => ({ coin: NOBODY, signature: `${n}`, index: 0, slot: n, time: n });
  const trade = { kind: "buy", who: NOBODY, money: 1n, coins: 1n, price: 1n, after: 1n, last: false } as const;
  const all = [...kinds].map((kind, n): Seen => ({ ...(kind === "t" ? trade : { kind: "price", mark: 1n, after: 1n }), ...place(n) }));
  const asked: Page[] = [];
  const read = async (page: Page): Promise<History> => {
    asked.push(page);
    const end = page.before === undefined ? all.length : Number(page.before);
    const events = all.slice(Math.max(page.until === undefined ? 0 : Number(page.until) + 1, end - PAGE), end);
    const older = events.length === PAGE ? events[0]!.signature : undefined;
    return { events, newest: events.at(-1)?.signature ?? page.until, older, cut: 0 };
  };
  return { all, asked, read };
}
const trades = ({ events }: History) => events.filter((e) => e.kind === "buy").length;

test("the first look goes back until the list of trades is full", async () => {
  // a rally: a few trades, and after each of them many steps of the price
  const { all, asked, read } = node("t".repeat(30) + "ptpp".repeat(10));
  const tape = await readBack(read, ENOUGH);
  assert.ok(trades(tape) >= ENOUGH && trades(tape) < ENOUGH + PAGE, `${trades(tape)}`);
  assert.deepEqual(tape.events, all.slice(-asked.length * PAGE));
  assert.deepEqual([tape.newest, tape.older], [all.at(-1)!.signature, tape.events[0]!.signature]);
});

test("the first look is five pages long at most, and older transactions stay within reach", async () => {
  const { asked, read } = node("t" + "p".repeat(99));
  const tape = await readBack(read, ENOUGH);
  assert.deepEqual([asked.length, trades(tape), tape.older], [5, 0, "50"]);
  const more = await readBack(read, 1, tape.older);
  assert.deepEqual([asked.length, trades(more)], [10, 1]);
  assert.equal(join(more, tape).events.length, 100);
});

test("a short history is read once and to its end", async () => {
  const { all, asked, read } = node("ptp");
  const tape = await readBack(read, ENOUGH);
  assert.deepEqual([tape.events, tape.older, asked.length], [all, undefined, 1]);
});

test("what is new follows what is known without a gap", async () => {
  const kinds = "tp".repeat(40);
  const known = await readBack(node(kinds).read, ENOUGH);
  const { all, read } = node(kinds + "ppt".repeat(15));
  const news = await readNew(read, known.newest!);
  assert.equal(news.events.length, 45);
  const both = join(known, news);
  assert.deepEqual(both.events, all.slice(-both.events.length));
  assert.deepEqual([both.newest, both.older], [all.at(-1)!.signature, known.older]);
});

test("after a long sleep only the newest part is read", async () => {
  const known = await readBack(node("t").read, ENOUGH);
  const { all, asked, read } = node("tp".repeat(500));
  const news = await readNew(read, known.newest!);
  assert.deepEqual([asked.length, news.events, news.newest], [5, all.slice(-50), all.at(-1)!.signature]);
  // the rest comes on demand
  assert.equal(news.older, news.events[0]!.signature);
});

test("trades are called missing only if no older part can bring them", async () => {
  const part = await readBack(node("ptptp").read, ENOUGH);
  const tape = (more: Partial<Tape>): Tape => ({ ...part, count: 0n, due: 0n, ...more });
  assert.equal(isIncomplete(tape({ count: 2n, due: 2n })), false);
  assert.equal(isIncomplete(tape({ count: 3n, due: 3n })), true);
  // the third one is a second old, and the node can still bring it
  assert.equal(isIncomplete(tape({ count: 3n, due: 2n })), false);
  // the rest can be in the older parts, unless a log is cut
  assert.equal(isIncomplete(tape({ older: "0", count: 9n, due: 9n })), false);
  assert.equal(isIncomplete(tape({ older: "0", count: 9n, due: 9n, cut: 1 })), true);
  // the log that is cut was not the one of a trade, because all of them are there
  assert.equal(isIncomplete(tape({ count: 2n, due: 2n, cut: 1 })), false);
  assert.equal(join({ ...part, cut: 1 }, { ...part, cut: 2 }).cut, 3);
});
