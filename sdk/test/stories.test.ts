/** Computes every transaction of the stories again, and compares all accounts of the bank with what the programs left behind. */
import assert from "node:assert/strict";
import { test } from "node:test";
import { Refusal } from "../src/engine.ts";
import { ACTIVE, PublicKey, RESOLVED } from "../src/index.ts";
import { Replay, isComputed } from "./replay.ts";
import { type Step, at, bank, bytes, numbers, stories } from "./vectors.ts";

const folioOf = new Map(stories.flatMap((s) => s.users).map((user) => [user, at.portfolio(new PublicKey(user)).toBase58()]));

/** How often the rarer things have happened. */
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
      assert.deepEqual(error, step.error, what);
      computed++;
      if (error) continue;
      assert.deepEqual(replay.bank, bank(story.states[step.to]!), what);
      const ours = step.events.map(numbers).filter(([kind]) => kind! > 100n);
      assert.deepEqual(replay.events, ours, `the log of ${what}`);
      saw("a sale pays extra", ours.some(([kind]) => kind === 112n));
      const cleared = step.events.map(numbers).some(([kind]) => kind === 13n) && !calls.some(({ data }) => data[0] === 13);
      for (const { waits, buffer, margin, back, bufferBack, reward, market, asksBack } of replay.tends) {
        for (const why of ["size", "losers", "money"]) saw(`the price waits: ${why}`, waits === why);
        saw("the vault's units without a contract are cleared", cleared);
        saw("money for the buffer", buffer > 0n && !asksBack);
        saw("money for the buffer although the vault wants money back", buffer > 0n && asksBack);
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
