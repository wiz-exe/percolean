import { setTimeout } from "node:timers/promises";
import { PRIORITY_FEE, connect, hider, keyFrom } from "percolean-keeper/node";
import { Keeper } from "percolean-keeper/run";
import { PublicKey, openLaunchpad } from "percolean-sdk";
import { ADDRESSES } from "@/lib/network";
import { NODE } from "@/lib/server/node";

/// One run of the keeper after the other. There is one keeper in a process, and what he remembers of the coins and of what was refused
/// stays there: the next run mostly comes into the same process, and then it needs no lists.

/// How long a run takes, in ms. The next one is asked for a minute after this one. If it comes late or not at all, there is no gap.
const SHIFT = 130_000;
/// How long the end of a run waits for the transactions that are on their way. With the last look this is less than `maxDuration`.
const LAST = 20_000;
/// After a start that has failed.
const PAUSE = 5_000;

let keeper: Keeper | null = null;
let stop = new AbortController();
let before: Promise<unknown> = Promise.resolve();

/// Works for the time of a run, or until the next run begins, and gives the number of looks. null: it could not even begin. That is
/// no failure of a run that the next one has stopped before.
export async function work(key: string): Promise<number | null> {
  // two at the same time would only send everything twice
  stop.abort();
  const next = new AbortController();
  stop = next;
  const signal = AbortSignal.any([next.signal, AbortSignal.timeout(SHIFT)]);
  let hide = (text: string) => text;
  // Vercel writes the time in front of it
  const log = (line: string) => console.log(hide(line));
  const run = before.then(async () => {
    const url = process.env.KEEPER_RPC || NODE;
    hide = hider(url);
    const pair = keyFrom(key);
    while (!keeper && !signal.aborted) {
      try {
        const rpc = connect(url);
        const { at } = await openLaunchpad(rpc, new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core));
        keeper = new Keeper({ rpc, at, key: pair, priorityFee: PRIORITY_FEE, log });
      } catch (problem) {
        log(`no start: ${problem}`);
        await setTimeout(PAUSE, undefined, { signal }).catch(() => {});
      }
    }
    if (keeper) return keeper.run(signal);
    return next.signal.aborted ? 0 : null;
  });
  before = run.catch(() => {});
  try {
    const looks = await run;
    await keeper?.end(LAST);
    if (looks !== null) log(`${looks} looks`);
    return looks;
  } catch (problem) {
    log(`the keeper has stopped: ${problem}`);
    return null;
  }
}
