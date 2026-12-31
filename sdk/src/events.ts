/**
 * What happened: the log lines of the pad as events, and the history of a coin or of a user from the chain's transactions.
 *
 * Any program can print the same line. So a line counts only if the pad itself was running when it was printed. The log shows it.
 */
import type { PublicKey } from "@solana/web3.js";
import type { Addresses } from "./addresses.ts";
import { CONTRACT, SU, price as priceAt } from "./math.ts";

/** Opening, or closing with the reduce flag. */
export type TradeKind = "buy" | "sell" | "long" | "short" | "close long" | "close short";

export type Launched = { readonly kind: "launch"; readonly number: bigint; readonly tier: number; readonly after: bigint };

export type Traded = {
  readonly kind: TradeKind;
  readonly who: PublicKey;
  /** Spot: what the curve got or gave, without the fee. Perp: what the contracts are worth at the price of the trade. */
  readonly money: bigint;
  readonly coins: bigint;
  /** The price of this trade. */
  readonly price: bigint;
  /** The price of the curve after it. */
  readonly after: bigint;
  /** This buy took the last coins of the curve and opened the pool. */
  readonly last: boolean;
};

/** A new price for Core, from a `tend`. */
export type Priced = { readonly kind: "price"; readonly mark: bigint; readonly after: bigint };

export type Claimed = { readonly kind: "claim"; readonly by: "creator" | "protocol"; readonly amount: bigint };

/** What the "sell" in front of it paid on top of the fee. */
export type Extra = { readonly kind: "extra"; readonly who: PublicKey; readonly amount: bigint };

export type PadEvent = Launched | Traded | Priced | Claimed | Extra;

/** An event with its place in the history. `coin` is the address of the coin account. */
export type Seen<E extends PadEvent = PadEvent> = E & {
  readonly coin: PublicKey;
  readonly signature: string;
  /** The place of the event in its transaction, from 0. */
  readonly index: number;
  readonly slot: number;
  /** Unix seconds, or null if the node does not know. */
  readonly time: number | null;
};

const TRADES = new Set<PadEvent["kind"]>(["buy", "sell", "long", "short", "close long", "close short"]);
export const isTrade = <E extends PadEvent>(event: E): event is E & Traded => TRADES.has(event.kind);

const PERPS: Readonly<Record<number, TradeKind>> = { 105: "long", 106: "short", 107: "close short", 108: "close long" };

/** The five numbers of a log line of the pad. `who` signed the instruction. */
export function eventOf(numbers: readonly bigint[], who: PublicKey): PadEvent | null {
  const [code = 0n, a = 0n, b = 0n, x = 0n, y = 0n] = numbers;
  const kind = Number(code);
  const after = y > 0n ? priceAt(x, y) : 0n;
  switch (kind) {
    case 101:
      return { kind: "launch", number: a, tier: Number(b), after };
    case 102:
    case 103:
    case 104:
      return { kind: kind === 103 ? "sell" : "buy", who, money: a, coins: b, price: priceAt(a, b), after, last: kind === 104 };
    case 105:
    case 106:
    case 107:
    case 108:
      return { kind: PERPS[kind]!, who, money: (a * b) / CONTRACT, coins: a * SU, price: b, after, last: false };
    case 109:
      return { kind: "price", mark: a, after };
    case 110:
    case 111:
      return { kind: "claim", by: kind === 110 ? "creator" : "protocol", amount: a };
    case 112:
      return { kind: "extra", who, amount: a };
    default:
      return null;
  }
}

/** The parts of web3.js's transaction answer that are read here. */
export type SentTransaction = {
  readonly slot: number;
  readonly blockTime?: number | null;
  readonly transaction: {
    readonly signatures: readonly string[];
    readonly message: {
      readonly staticAccountKeys: readonly PublicKey[];
      readonly compiledInstructions: readonly { readonly programIdIndex: number; readonly accountKeyIndexes: readonly number[] }[];
    };
  };
  readonly meta: {
    readonly err: unknown;
    readonly logMessages?: readonly string[] | null;
    readonly loadedAddresses?: { readonly writable: readonly PublicKey[]; readonly readonly: readonly PublicKey[] };
    readonly innerInstructions?:
      | readonly {
          readonly index: number;
          readonly instructions: readonly { readonly programIdIndex: number; readonly accounts: readonly number[] }[];
        }[]
      | null;
  } | null;
};

type Call = { readonly program: PublicKey; readonly accounts: readonly PublicKey[] };

/** All instructions in the order in which they ran, each before those that it called. */
function callsOf({ transaction: { message }, meta }: SentTransaction): Call[] {
  const loaded = meta?.loadedAddresses;
  const keys = [...message.staticAccountKeys, ...(loaded?.writable ?? []), ...(loaded?.readonly ?? [])];
  const call = (program: number, accounts: readonly number[]): Call => {
    return { program: keys[program]!, accounts: accounts.map((n) => keys[n]!) };
  };
  return message.compiledInstructions.flatMap((top, index) => {
    const inner = meta?.innerInstructions?.find((group) => group.index === index)?.instructions ?? [];
    return [call(top.programIdIndex, top.accountKeyIndexes), ...inner.map((one) => call(one.programIdIndex, one.accounts))];
  });
}

const NUMBERS = /^Program log: (0x[0-9a-f]+(?:, 0x[0-9a-f]+){4})$/;

/** Everything that the pad logged in a transaction. Nothing if the transaction failed. */
export function eventsIn(tx: SentTransaction, at: Addresses): Seen[] {
  if (!tx.meta || tx.meta.err !== null) return [];
  const calls = callsOf(tx);
  const running: Call[] = [];
  const events: Seen[] = [];
  let next = 0;
  for (const line of tx.meta.logMessages ?? []) {
    const started = /^Program (\w+) invoke \[\d+\]$/.exec(line)?.[1];
    if (started) {
      // the programs that are built into the validator run without a line in the log
      while (next < calls.length && calls[next]!.program.toBase58() !== started) next++;
      const call = calls[next++];
      if (!call) break;
      running.push(call);
      continue;
    }
    if (/^Program \w+ (success|failed)/.test(line)) {
      running.pop();
      continue;
    }
    const call = running.at(-1);
    const numbers = NUMBERS.exec(line)?.[1]?.split(", ").map(BigInt);
    if (!numbers || !call?.program.equals(at.pad)) continue;
    // in a perp trade Core calls the pad with the coin first, and the trader is account 2 of Core's own instruction
    const isPerp = Number(numbers[0]) in PERPS;
    const who = isPerp ? running.at(-2)?.accounts[2] : call.accounts[0];
    const event = eventOf(numbers, who!);
    if (!event) continue;
    const coin = event.kind === "launch" ? 3 : event.kind === "price" || isPerp ? 0 : 1;
    const place = { signature: tx.transaction.signatures[0]!, index: events.length, slot: tx.slot, time: tx.blockTime ?? null };
    events.push({ ...event, coin: call.accounts[coin]!, ...place });
  }
  return events;
}

/** The part of a web3.js Connection that is used to read the history. */
export type HistoryRpc = {
  getSignaturesForAddress(
    address: PublicKey,
    options: { limit?: number; before?: string; until?: string },
    commitment: "confirmed",
  ): Promise<readonly { readonly signature: string; readonly err: unknown }[]>;
  getTransaction(
    signature: string,
    config: { commitment: "confirmed"; maxSupportedTransactionVersion: number },
  ): Promise<SentTransaction | null>;
};

export type History<E extends PadEvent = PadEvent> = {
  /** Oldest first. */
  readonly events: readonly Seen<E>[];
  /** The newest transaction that was looked at: `until` for the next question. */
  readonly newest: string | undefined;
  /** `before` for the page with older transactions. undefined: there are none. */
  readonly older: string | undefined;
};

/** Up to `limit` transactions, 100 if it is left out, older than `before` and newer than `until`. Each costs one request. */
export type Page = { readonly limit?: number; readonly before?: string; readonly until?: string };

/** What happened to a coin: its launch, every trade, every price, every claim. */
export async function readCoinHistory(rpc: HistoryRpc, at: Addresses, mint: PublicKey, page: Page = {}): Promise<History> {
  const { coin } = at.of(mint);
  const { events, ...ends } = await readHistory(rpc, at, coin, page);
  return { events: events.filter((event) => event.coin.equals(coin)), ...ends };
}

/** The longs and shorts of a user in all coins, by the transactions of his portfolio. */
export async function readTraderHistory(
  rpc: HistoryRpc,
  at: Addresses,
  user: PublicKey,
  page: Page = {},
): Promise<History<Traded>> {
  const { events, ...ends } = await readHistory(rpc, at, at.portfolio(user), page);
  const own = events.filter(isTrade).filter((event) => event.who.equals(user) && event.kind !== "buy" && event.kind !== "sell");
  return { events: own, ...ends };
}

/** How many transactions are asked for at the same time. */
const AT_ONCE = 8;

/** A node can list a transaction some seconds before it can show it. null: this one it cannot show at all. */
async function shown(rpc: HistoryRpc, signature: string): Promise<SentTransaction | null> {
  for (let tries = 1; ; tries++) {
    const tx = await rpc.getTransaction(signature, { commitment: "confirmed", maxSupportedTransactionVersion: 1 });
    if (tx || tries === 10) return tx;
    await new Promise((done) => setTimeout(done, 300));
  }
}

/**
 * The transactions of an address. One that the node cannot show is left out. If it is the newest, the page ends in front of it, and
 * the next question with `until` begins there.
 */
async function readHistory(rpc: HistoryRpc, at: Addresses, address: PublicKey, page: Page): Promise<History> {
  const { limit = 100, ...span } = page;
  const found = await rpc.getSignaturesForAddress(address, { limit, ...span }, "confirmed");
  const pages: { signature: string; events: Seen[] | null }[] = [];
  for (let n = 0; n < found.length; n += AT_ONCE) {
    const answers = found.slice(n, n + AT_ONCE).map(async ({ signature, err }) => {
      if (err !== null) return { signature, events: [] };
      const tx = await shown(rpc, signature);
      return { signature, events: tx && eventsIn(tx, at) };
    });
    pages.push(...(await Promise.all(answers)));
  }
  return {
    events: pages.flatMap((one) => (one.events ?? []).toReversed()).reverse(),
    newest: pages.find((one) => one.events !== null)?.signature ?? page.until,
    older: found.length === limit ? found.at(-1)?.signature : undefined,
  };
}
