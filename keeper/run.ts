/** Looks, decides, sends, and looks again. One line in the log for each transaction. */
import { setTimeout } from "node:timers/promises";
import {
  type AccountRpc,
  type Addresses,
  type Keypair,
  type SendRpc,
  type VersionedTransaction,
  listCoins,
  listPortfolios,
  readTrader,
  send,
  simulate,
} from "../sdk/src/index.ts";
import { type Deed, type Look, apart, deeds } from "./decide.ts";

export type Options = {
  readonly rpc: AccountRpc & SendRpc;
  readonly at: Addresses;
  readonly key: Keypair;
  /** One look, and what it shows is done. */
  readonly once: boolean;
  /** Nothing is sent, everything is simulated. */
  readonly dryRun: boolean;
  /** Micro lamports for one compute unit. */
  readonly priorityFee: bigint;
  readonly log: (line: string) => void;
  /** Ends the loop. What is on its way is waited for. */
  readonly stop: AbortSignal;
};

/** Between two looks if nothing has been done, in ms. */
const PAUSE = 1_000;
const LONGEST_REST = 60_000;
/** About one slot. The price can take its next step two slots after the last one. */
const SLOT = 220;

export async function lookAround({ rpc, at, key }: Options, since: number): Promise<Look> {
  const [coins, folios, keeper] = await Promise.all([
    listCoins(rpc, at, since),
    listPortfolios(rpc, at, since),
    readTrader(rpc, at, key.publicKey, since),
  ]);
  return { at, coins, folios, keeper };
}

export async function run(o: Options): Promise<void> {
  const payer = o.key.publicKey;
  const running = new Map<Deed, Promise<void>>();
  /** What has failed rests, twice as long after every failure. */
  const rests = new Map<string, { readonly accounts: string; readonly until: number; readonly ms: number }>();
  let since = 0;

  const accountsOf = (deed: Deed) => deed.instructions.flatMap((one) => one.keys.map((key) => key.pubkey)).join();
  /** The last failure. With other accounts it is a new try, or somebody could stop a price by going from market to market. */
  const failureOf = (deed: Deed) => {
    const last = rests.get(deed.name);
    return last?.accounts === accountsOf(deed) ? last : undefined;
  };
  const rest = (deed: Deed) => {
    const ms = Math.min(LONGEST_REST, 2 * (failureOf(deed)?.ms ?? PAUSE / 2));
    rests.set(deed.name, { accounts: accountsOf(deed), until: Date.now() + ms, ms });
  };
  const sign = async (transaction: VersionedTransaction) => {
    transaction.sign([o.key]);
    return transaction;
  };

  /** What came of it, for the log. */
  async function act(deed: Deed): Promise<string> {
    const { name, instructions } = deed;
    if (o.dryRun) {
      rest(deed);
      const { failure, units } = await simulate(o.rpc, instructions, { payer });
      return failure ? `it would be refused: ${failure.sentence}` : `not sent, it would take ${units} compute units`;
    }
    const result = await send(o.rpc, instructions, { payer, priorityFee: o.priorityFee, sign, pause: SLOT });
    if ("failure" in result) {
      rest(deed);
      return `refused: ${result.failure.sentence}`;
    }
    rests.delete(name);
    since = Math.max(since, result.sent.slot);
    return result.sent.signature;
  }

  function start(deed: Deed): void {
    const done = act(deed)
      .catch((problem) => {
        rest(deed);
        return String(problem);
      })
      .then((end) => {
        running.delete(deed);
        o.log(`${deed.name}: ${deed.why}; ${end}`);
      });
    running.set(deed, done);
  }

  do {
    let pause = PAUSE;
    try {
      const look = await lookAround(o, since);
      const due = deeds(look).filter((deed) => (failureOf(deed)?.until ?? 0) <= Date.now());
      for (const deed of apart(due, running.keys(), look)) start(deed);
    } catch (problem) {
      if (o.once) throw problem;
      o.log(`no look: ${problem}`);
      pause = 5 * PAUSE;
    }
    if (!o.once) await Promise.race([setTimeout(pause, undefined, { signal: o.stop }).catch(() => {}), ...running.values()]);
  } while (!o.once && !o.stop.aborted);
  await Promise.all(running.values());
}
