/** What the command line and the site need alike: the node, the key, and a log that shows neither. */
import { Connection, Keypair } from "../sdk/src/index.ts";

/**
 * Micro lamports for one compute unit. Most transactions on mainnet pay nothing, and nine of ten less than 15,000. With this one a
 * price costs about 7,000 lamports. Whoever wants to keep the prices of a coin away has to fill what every block allows for one
 * account with something that pays more, which costs him at least 10 SOL an hour.
 */
export const PRIORITY_FEE = 50_000n;

/** In ms. While a request hangs the keeper sees nothing, and in this time a price goes three steps. Lists are large and take longer. */
const TIMEOUT = 2_500;
const LIST_TIMEOUT = 20_000;

export function connect(url: string): Connection {
  return new Connection(url, {
    commitment: "confirmed",
    // the keeper waits by himself after a failure, and then he wants to know what is there now
    disableRetryOnRateLimit: true,
    fetch: (input, init) => {
      const isList = String(init?.body).includes('"getProgramAccounts"');
      const signal = AbortSignal.timeout(isList ? LIST_TIMEOUT : TIMEOUT);
      return fetch(input as string, { ...(init as RequestInit), cache: "no-store", signal });
    },
  });
}

/** A part of an address as it is meant. */
function decoded(part: string): string {
  try {
    return decodeURIComponent(part);
  } catch {
    return part;
  }
}

/**
 * The address of a node often has a key in it, and a node can repeat that in an answer, as it is written there or as it is meant. This
 * takes every part of it out of a text.
 */
export function hider(url: string): (text: string) => string {
  // the error that URL throws has the text in it
  if (!URL.canParse(url)) throw new Error("the address of the node is no URL");
  const { host, hostname, pathname, search, searchParams, username, password } = new URL(url);
  const written = [url, host, hostname, username, password, ...pathname.split("/"), ...search.slice(1).split(/[&=]/)];
  const parts = [...written, ...written.map(decoded), ...searchParams.values()].filter((part) => part.length > 5);
  // the longest first, or something would be left of it
  const secret = parts.sort((a, b) => b.length - a.length).map((part) => part.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"));
  return (text) => text.replace(new RegExp(secret.join("|"), "gi"), "(node)");
}

/** `text`: 64 numbers as JSON, as solana-keygen writes them. */
export function keyFrom(text: string): Keypair {
  try {
    return Keypair.fromSecretKey(Uint8Array.from(JSON.parse(text)));
  } catch {
    // the message of JSON.parse shows a part of the text
    throw new Error("this is no key file");
  }
}
