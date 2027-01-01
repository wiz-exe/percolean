/** Looks, decides, sends, and looks again. One line in the log for each transaction. */
import { setTimeout } from "node:timers/promises";
import {
  type AccountRpc,
  type Addresses,
  type Keypair,
  LATER,
  listCoins,
  listPortfolios,
  readConfig,
  readHoldings,
  readRaydium,
  readTrader,
} from "../sdk/src/index.ts";
import { type Deed, type Look, type Memory, type Pool, apart, deeds, hasMoved, refusedIn, slotsLeft, warn, whoWaits } from "./decide.ts";
import { SLOT, Sender, type SenderRpc } from "./sender.ts";
import { Watch } from "./watch.ts";

export type Options = {
  readonly rpc: AccountRpc & SenderRpc;
  readonly at: Addresses;
  readonly key: Keypair;
  /** Nothing is sent, everything is simulated. */
  readonly dryRun?: boolean;
  /** Micro lamports for one compute unit. */
  readonly priorityFee: bigint;
  readonly log: (line: string) => void;
};

/**
 * From the beginning of a look to the next one, in ms. The end of a transaction begins one as well.
 *
 * The fastest price brings a new position in 29 slots to its maintenance margin, and from there in 44 to nothing, which are 9.5
 * seconds (sdk/test/math.test.ts). The keeper looks again after an eighth of the time that the next position has until then. So he
 * sees in time whom he can take over, and while somebody is broke or nearly so he looks as often as it makes sense.
 */
const PART = 8;
const QUICK = 2 * SLOT;
const CALM = 3_000;
/** After this time, in ms, a price can take a whole step again. */
const STEP = 4 * SLOT;
/**
 * So many transactions are on their way at the same time, and so many of them for the same coin. There are twice as many with those
 * that take so long that they are made again. So a coin whose transactions never come to an end stops neither the others nor what is
 * broke, also not in the same coin. What is late never takes a place of these.
 */
const MOST = { urgent: [36, 12], other: [24, 3], late: [1, 1] } as const;
/** What closes a broke position is made again if it has not come to its end after this time, in ms. */
const TOO_LONG = 3_000;
/** And it pays so many times the fee, because the buffer of the market pays for every slot that it comes later. */
const URGENT = 10n;
/** Whoever has won waits no longer than this, in ms, for those who owe him something. Then he is treated like everybody else. */
const PATIENCE = 3_000;
/** What is refused rests, at first for the shorter time in ms, and twice as long after every time. But a new price is a new case. */
const REST = { urgent: [SLOT, 4_000], other: [1_000, 60_000], late: [30_000, 30_000] } as const;
/** After a look that has failed the next one comes no later than this, in ms, or an outage would take longer than the node does. */
const SOON = 1_000;
const MINUTE = 60_000;
const HOUR = 3_600_000;

/** Everything there is, with lists that cost ten times as much as another request. For one look, and to compare. */
export async function lookAround({ rpc, at, key }: Options, since = 0): Promise<Look> {
  const [coins, folios, keeper, config] = await Promise.all([
    listCoins(rpc, at, since),
    listPortfolios(rpc, at, since),
    readTrader(rpc, at, key.publicKey, since),
    readConfig(rpc, at),
  ]);
  const mints = coins.flatMap(({ coin }) => (hasMoved(coin) ? [coin.mint] : []));
  const [all, held] = await Promise.all([readRaydium(rpc, at, mints, since), readHoldings(rpc, at, key.publicKey, mints)]);
  const pools = all.flatMap((raydium, n): [string, Pool][] => (raydium ? [[`${mints[n]}`, { raydium, coins: held[n] ?? null }]] : []));
  return { at, coins, folios, keeper, config, pools: new Map(pools) };
}

const accountsOf = (deed: Deed) => deed.instructions.flatMap((one) => one.keys.map((key) => key.pubkey.toBase58()));
const rankOf = ({ isUrgent, isLate }: Deed) => (isUrgent ? "urgent" : isLate ? "late" : "other");

type Running = { readonly began: number; readonly end: Promise<void> };
type Rest = { readonly of: string; readonly began: number; readonly ms: number };

/** One keeper with all that he remembers. He can stop and go on with it later. */
export class Keeper {
  readonly #o: Options;
  readonly #watch: Watch;
  readonly #sender: Sender;
  readonly #running = new Map<Deed, Running>();
  /** What has failed, by its name. */
  readonly #rests = new Map<string, Rest>();
  /** See `Memory`. When somebody was refused the last time, and since when somebody waits. */
  readonly #refused = new Map<string, number>();
  #waits: ReadonlyMap<string, number> = new Map();
  readonly #done = new Map<string, bigint>();
  /** The lines for the operator, by their key: since when it is so, when that was found the last time, and when it was in the log. */
  readonly #said = new Map<string, { readonly since: number; readonly last: number; readonly logged: number }>();
  /** The slot of the last transaction that is through. */
  #since = 0;
  /** What was due in the last look, and the slot of each price in it, by the mint. */
  #due: readonly Deed[] = [];
  #prices: ReadonlyMap<string, bigint> = new Map();

  constructor(o: Options) {
    this.#o = o;
    this.#watch = new Watch(o.rpc, o.at, o.key.publicKey, this.#say);
    this.#sender = new Sender(o.rpc, o.key);
  }

  /** Works until `stop`, and says how many looks there were. What is on its way then is still there, see `end`. */
  async run(stop: AbortSignal): Promise<number> {
    const until = (time: number) => setTimeout(Math.max(0, time - Date.now()), undefined, { signal: stop }).catch(() => {});
    let [looks, failed] = [0, 0];
    while (!stop.aborted) {
      const began = Date.now();
      let next: number;
      try {
        next = await this.#look(began);
        [looks, failed] = [looks + 1, 0];
      } catch (problem) {
        // a node that has once named a slot of the future would stop everything
        this.#since = 0;
        this.#say("no look", String(problem), 0, MINUTE);
        next = began + Math.min(SOON, QUICK * 2 ** failed++);
      }
      const ends = this.#ends();
      await until(began + QUICK);
      await Promise.race([until(next), ...ends]);
    }
    return looks;
  }

  /** One look at everything, and what it shows is done. */
  async once(): Promise<void> {
    const look = await lookAround(this.#o);
    warn(look, this.#say);
    for (const deed of apart(deeds(look, this.#memory(), this.#say), [], look)) {
      while (!this.#hasRoom(deed)) await Promise.race(this.#ends());
      this.#start(deed);
    }
    await Promise.all(this.#ends());
  }

  /** Waits for what is on its way, but no longer than this. */
  async end(ms: number): Promise<void> {
    await Promise.race([Promise.all(this.#ends()), setTimeout(ms, undefined, { ref: false })]);
  }

  /** Looks, and starts what is due. Gives the time of the next look. */
  async #look(began: number): Promise<number> {
    const names = [...this.#due, ...this.#running.keys()].flatMap((deed) => [deed.mint, ...accountsOf(deed)]);
    const look = await this.#watch.look(this.#since, new Set(names));
    warn(look, this.#say);
    const all = deeds(look, this.#memory(), this.#say);
    this.#due = all;
    this.#prices = new Map(look.coins.map(({ coin, market }) => [coin.mint.toBase58(), market?.lastOracleSlot ?? 0n]));
    const now = Date.now();
    this.#waits = whoWaits(this.#waits, [...all, ...this.#running.keys()], look.at, now);
    // A look that has begun before something came through shows it as due once more. Only a price is a step further then.
    const seen = look.keeper.slot - BigInt(LATER);
    const isThrough = ({ name, goesOn }: Deed) => goesOn === undefined && (this.#done.get(name) ?? 0n) > seen;
    const due = all.filter((deed) => this.#readyAt(deed) <= now && !isThrough(deed));
    const running = [...this.#running.keys()].filter((deed) => this.#holds(deed));
    for (const deed of apart(due, running, look)) if (this.#hasRoom(deed)) this.#start(deed);
    const steps = [...this.#running].flatMap(([deed, one]) => (deed.goesOn && this.#holds(deed) ? [one.began + STEP] : []));
    const rested = all.map((deed) => this.#readyAt(deed)).filter((time) => time > now);
    return Math.min(began + CALM, began + (slotsLeft(look) * SLOT) / PART, ...steps, ...rested);
  }

  #ends(): Promise<void>[] {
    return [...this.#running.values()].map(({ end }) => end);
  }

  /** Whether the last look shows a newer price than the one that this goes on from. Then it is through, or another one came first. */
  #isOvertaken({ goesOn, mint, markSlot }: Deed): boolean {
    return goesOn !== undefined && (this.#prices.get(mint) ?? 0n) > markSlot;
  }

  /** Whether something on its way holds back what would do the same. */
  #holds(deed: Deed): boolean {
    const most = deed.isUrgent ? TOO_LONG : deed.goesOn ? STEP : Infinity;
    return !this.#isOvertaken(deed) && Date.now() < this.#running.get(deed)!.began + most;
  }

  #hasRoom(next: Deed): boolean {
    const [most, mostForOne] = MOST[rankOf(next)];
    const all = [...this.#running.keys()].filter((deed) => rankOf(deed) === rankOf(next) && !this.#isOvertaken(deed));
    const fits = (some: readonly Deed[], times: number) => {
      return some.length < times * most && some.filter((deed) => deed.mint === next.mint).length < times * mostForOne;
    };
    return fits(all.filter((deed) => this.#holds(deed)), 1) && fits(all, 2);
  }

  #memory(): Memory {
    const now = Date.now();
    for (const [address, time] of this.#refused) if (now > time + MINUTE) this.#refused.delete(address);
    for (const [name, slot] of this.#done) if (slot < this.#since - HOUR / SLOT) this.#done.delete(name);
    return {
      running: [...this.#running.keys()].filter((deed) => deed.isUrgent && this.#holds(deed)),
      refused: new Set(this.#refused.keys()),
      waited: new Set([...this.#waits].flatMap(([address, time]) => (now > time + PATIENCE ? [address] : []))),
      done: this.#done,
    };
  }

  #start(deed: Deed): void {
    const end = this.#act(deed)
      .catch((problem) => {
        // the network has failed and not the programs, so that says nothing about the next try
        this.#rests.set(deed.name, { of: "", began: Date.now(), ms: REST[rankOf(deed)][0] });
        return String(problem);
      })
      .then((result) => {
        this.#running.delete(deed);
        const line = `${deed.why}; ${result}`;
        // what is late can fail for days, so the same answer is there once an hour
        if (deed.isLate && this.#rests.has(deed.name)) this.#say(deed.name, line, 0, HOUR, `${deed.name}: ${result}`);
        else this.#o.log(`${deed.name}: ${line}`);
      });
    this.#running.set(deed, { began: Date.now(), end });
  }

  /** What came of it, for the log. */
  async #act(deed: Deed): Promise<string> {
    const { at, dryRun, priorityFee } = this.#o;
    if (dryRun) {
      this.#rest(deed);
      const { failure, units } = await this.#sender.simulate(deed.instructions);
      return failure ? `it would be refused: ${failure.sentence}` : `not sent, it would take ${units} compute units`;
    }
    const result = await this.#sender.send(deed.instructions, deed.isUrgent ? URGENT * priorityFee : priorityFee);
    if ("failure" in result) {
      const { code, sentence, logs } = result.failure;
      if (code === "BlockhashNotFound" || code === "NoAnswer") throw new Error(sentence);
      this.#rest(deed);
      for (const address of refusedIn(deed, at, logs)) this.#refused.set(address, Date.now());
      const answer = logs.findLast((line) => /^Program log: .*Error/.test(line));
      return `refused: ${sentence}${answer ? ` (${answer.slice("Program log: ".length)})` : ""}`;
    }
    this.#rests.delete(deed.name);
    this.#done.set(deed.name, BigInt(result.sent.slot));
    this.#since = Math.max(this.#since, result.sent.slot);
    return result.sent.signature;
  }

  /**
   * When it may be sent, if it has failed a short time ago. With other accounts or at another price it is a new try, or somebody could
   * stop a price by going from market to market. But it always waits the first time, and lets others go in front.
   */
  #readyAt(deed: Deed): number {
    const last = this.#rests.get(deed.name);
    if (!last) return 0;
    return last.began + (last.of === caseOf(deed) ? last.ms : REST[rankOf(deed)][0]);
  }

  #rest(deed: Deed): void {
    const now = Date.now();
    const [first, longest] = REST[rankOf(deed)];
    for (const [name, { began, ms }] of this.#rests) if (now > began + ms + MINUTE) this.#rests.delete(name);
    const last = this.#rests.get(deed.name);
    const of = caseOf(deed);
    this.#rests.set(deed.name, { of, began: now, ms: last?.of === of ? Math.min(longest, 2 * last.ms) : first });
  }

  /** A line that is there once in the time `every`, in ms, for all with this `key`, and only when it has been so for the time `lasting`. */
  readonly #say = (name: string, text: string, lasting = 0, every = HOUR, key = name): void => {
    const now = Date.now();
    const before = this.#said.get(key);
    const since = before && now < before.last + MINUTE ? before.since : now;
    const logged = before?.logged ?? 0;
    const isDue = now >= since + lasting && now >= logged + every;
    this.#said.set(key, { since, last: now, logged: isDue ? now : logged });
    if (!isDue) return;
    for (const [other, { last }] of this.#said) if (now > last + HOUR) this.#said.delete(other);
    this.#o.log(`${name}: ${text}`);
  };
}

const caseOf = (deed: Deed) => [deed.mark, ...accountsOf(deed)].join();
