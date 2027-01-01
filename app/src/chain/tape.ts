import { type History, isTrade, type Page } from "percolean-sdk";

/// The history of a coin on its page: the newest part first, then what is new, and older parts on demand.
export interface Tape extends History {
  /// The trades that the coin has counted itself, as the page knew it when this read began, and when the one before it began.
  count: bigint;
  due: bigint;
}

type Read = (page: Page) => Promise<History>;

/// Two parts that follow each other, the older one first.
export const join = (a: History, b: History): History => ({
  events: [...a.events, ...b.events],
  newest: b.newest,
  older: a.older,
  cut: a.cut + b.cut,
});

const tradesIn = ({ events }: History): number => events.filter(isTrade).length;

/// So many trades fill the list, and so many pages are read for it at most.
export const ENOUGH = 20;
const PAGES = 5;

/// The part of the history that ends in front of the transaction `before`, or the newest part. Most transactions can be new prices for
/// Core, so this goes back until it has found as many trades as are wanted.
export async function readBack(read: Read, wanted: number, before?: string): Promise<History> {
  let part = await read({ before });
  for (let pages = 1; part.older && pages < PAGES && tradesIn(part) < wanted; pages++) {
    part = join(await read({ before: part.older }), part);
  }
  return part;
}

/// What came after the transaction `until`. Each transaction costs a request, so a page that has slept for an hour does not read them all:
/// with `older` in the answer there is more between it and `until`.
export async function readNew(read: Read, until: string): Promise<History> {
  let part = await read({ until });
  for (let pages = 1; part.older && pages < PAGES; pages++) part = join(await read({ until, before: part.older }), part);
  return part;
}

/// Whether trades are missing that no older part will bring. With the whole history the coin's own count tells it. A node lists a trade a
/// moment after the coin has counted it, so this takes the count from the read before. Without the whole history only a cut log can tell.
export const isIncomplete = (tape: Tape): boolean => (tape.older ? tape.cut > 0 : BigInt(tradesIn(tape)) < tape.due);
