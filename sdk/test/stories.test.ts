/** Computes every transaction of the stories again, and compares all accounts of the bank with what the programs left behind. */
import assert from "node:assert/strict";
import { test } from "node:test";
import { Refusal } from "../src/engine.ts";
import { ACTIVE, BPS, PublicKey, RESOLVED, equityOf, exitPrice, isTooFar, room } from "../src/index.ts";
import { Replay, isComputed } from "./replay.ts";
import { type Step, at, bank, bytes, numbers, stories } from "./vectors.ts";

const folioOf = new Map(stories.flatMap((s) => s.users).map((user) => [user, at.portfolio(new PublicKey(user)).toBase58()]));

/** How often the rarer things have happened. flow.test.ts has one more: a vault without the money for a better price than Core's. */
const seen = new Map<string, number>();
const saw = (what: string, is: boolean) => seen.set(what, (seen.get(what) ?? 0) + Number(is));

let computed = 0;
for (const story of stories) {
  test(`${story.title}: ${story.steps.length} transactions`, () => {
    for (const [n, step] of story.steps.entries()) {
      const calls = step.calls.map(([program, data, keys]) => ({ program, data: bytes(data), keys: keys.map((k) => story.keys[k]!) }));
      if (calls.some(({ program, data }) => !isComputed(program, data[0]!))) continue;
      const replay = new Replay(story.users.map((user) => folioOf.get(user)!), bank(story.states[step.from]!));
      const what = `${n}: ${calls.map(({ program, data }) => `${program} ${data[0]}`).join(", ")}`;
      let error: Step["error"] = null;
      for (const [k, { program, data, keys }] of calls.entries()) {
        try {
          replay.run(program, data, keys);
        } catch (problem) {
          if (!(problem instanceof Refusal)) throw problem;
          error = [k, problem.code];
          break;
        }
      }
      // before Raydium has paid for the first time the program misses an account there, and the SDK sees that nothing waits
      const isMissing = step.error?.[1] === 1003 && calls[step.error[0]]!.data[0] === 15;
      assert.deepEqual(error, isMissing ? [step.error![0], 1007] : step.error, what);
      computed++;
      const last = replay.orders.at(-1);
      if (error && last) {
        const { order, coin } = last;
        const code = error[1];
        const full = room(coin, order.buys);
        const isOther = code === 1035 && !("error" in full) && full.limit === "other";
        for (const [side, is] of [["long", order.buys], ["short", !order.buys]] as const) {
          saw(`a new ${side} is refused because the price is too far on the wrong side of the exit price`, is && code === 1036);
          saw(`a new ${side} is refused because the other side has too many coins`, is && isOther);
        }
        const isNear = !isTooFar(coin.coin, !order.buys);
        saw("a close is refused near the curve because fees cannot pay for it", order.reduce! && code === 130 && isNear);
      }
      if (error) continue;
      assert.deepEqual(replay.bank, bank(story.states[step.to]!), what);
      const ours = step.events.map(numbers).filter(([kind]) => kind! > 100n);
      assert.deepEqual(replay.events, ours, `the log of ${what}`);
      saw("a sale pays extra", ours.some(([kind, lamports]) => kind === 112n && lamports! > 0n));
      saw("a buy leaves coins with the vault", ours.some(([kind, , coins]) => kind === 112n && coins! > 0n));
      for (const { order, coin, user, quote } of replay.fills) {
        // the accounts are those of the programs, so this is what the trade has cost
        assert.equal(equityOf(user) - equityOf(quote.account), quote.loss, what);
        const { mark, im, mm, spreadBps, relief } = coin.coin;
        const [way, exit] = [order.buys ? 1n : -1n, exitPrice(coin.coin)];
        const best = (mark * (BPS - way * (im - mm)) * (BPS + way * spreadBps)) / BPS ** 2n;
        saw("a new position costs more because the price is behind", !order.reduce && way * (mark - exit) > 0n);
        saw("a close costs more because the price is behind", order.reduce! && way * (mark - exit) > 0n);
        const worse = way * (quote.price - best);
        saw("a close at the best price of Core's band", order.reduce! && worse >= 0n && worse <= 2n);
        saw("a close at the worst one, because fees pay the rest", quote.state.coin.relief < relief);
        saw("a position begins with a gain", !order.reduce && quote.loss < 0n);
        saw("the vault cuts an order", quote.limit !== null);
      }
      const cleared = step.events.map(numbers).some(([kind]) => kind === 13n) && !calls.some(({ data }) => data[0] === 13);
      for (const { state, waits, buffer, margin, back, bufferBack, reward, before, asksBack } of replay.tends) {
        const { market, coin } = before;
        saw("the vault sells the coins of longs that went broke", state.coin.stock < coin.stock);
        saw("the vault buys back the coins of shorts that went broke", state.coin.stock > coin.stock);
        for (const why of ["size", "losers", "money"]) saw(`the price waits: ${why}`, waits === why);
        saw("the vault's units without a contract are cleared", cleared);
        saw("money for the buffer", buffer > 0n && !asksBack);
        saw("money for the buffer although the vault wants money back", buffer > 0n && asksBack);
        saw("all money of the fund for the buffer", buffer > 0n && buffer === coin.fund);
        saw("the buffer has enough, and the fund gets smaller", state.coin.fund < coin.fund - buffer + bufferBack);
        saw("the relief gets smaller", state.coin.relief < coin.relief);
        saw("money for the vault's portfolio", margin > 0n);
        saw("money back from it", back > 0n);
        saw("money back from the buffer while nobody holds a position", bufferBack > 0n && market?.status === ACTIVE);
        saw("money back from the buffer of a market that is over", bufferBack > 0n && market?.status === RESOLVED);
        saw("a reward", reward > 0n);
      }
    }
  });
}

test("most transactions were computed", () => {
  const all = stories.reduce((sum, story) => sum + story.steps.length, 0);
  assert.ok(computed > 0.9 * all, `${computed} of ${all}`);
});

test("everything has happened that the program can do", () => {
  for (const [what, times] of seen) assert.ok(times > 0, what);
});
