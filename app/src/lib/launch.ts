/// The rules for what a creator types in. The form and the server use the same ones.

export const NAME_BYTES = 32;
export const SYMBOL_BYTES = 10;
export const DESCRIPTION_LETTERS = 280;
export const LINK_LETTERS = 200;
export const PICTURE_BYTES = 1_000_000;

export interface CoinText {
  name: string;
  symbol: string;
  description: string;
  website: string;
  x: string;
  telegram: string;
}
export type Links = Pick<CoinText, "website" | "x" | "telegram">;

export const EMPTY: CoinText = { name: "", symbol: "", description: "", website: "", x: "", telegram: "" };

const bytes = (text: string) => new TextEncoder().encode(text).length;
/// Control characters, and those that turn or hide text.
const HIDDEN = /[\u0000-\u001f\u007f-\u009f\u200b-\u200f\u2028-\u202e\u2060-\u206f\ufeff]/;

/// Text that somebody else wrote, on one line and without such characters.
export const readable = (text: string): string => text.replace(/\s+/g, " ").replace(new RegExp(HIDDEN, "g"), "").trim();

/// `@name`, `x.com/name` or a full address, as a full address. Undefined if it is none of them.
export function linkOf(kind: keyof Links, text: string): string | undefined {
  const typed = text.trim();
  const host = kind === "x" ? "x.com" : kind === "telegram" ? "t.me" : undefined;
  if (host && /^@?[A-Za-z0-9_]{2,32}$/.test(typed)) return `https://${host}/${typed.replace("@", "")}`;
  let url: URL;
  try {
    url = new URL(/^https?:\/\//i.test(typed) ? typed : `https://${typed}`);
  } catch {
    return undefined;
  }
  if (url.protocol !== "https:" && url.protocol !== "http:") return undefined;
  if (url.username || url.password || !url.hostname.includes(".") || url.href.length > LINK_LETTERS) return undefined;
  const name = url.hostname.toLowerCase().replace(/^www\./, "");
  if (kind === "x" && name !== "x.com" && name !== "twitter.com") return undefined;
  if (kind === "telegram" && name !== "t.me" && name !== "telegram.me") return undefined;
  url.protocol = "https:";
  return url.href;
}

/// The text in the form that is stored, or the first thing that is wrong with it.
export function checkText(input: CoinText): { text: CoinText } | { problem: string; field: keyof CoinText } {
  const name = input.name.trim().replace(/\s+/g, " ");
  const symbol = input.symbol.trim().toUpperCase();
  const description = input.description.trim();
  if (!name) return { field: "name", problem: "Enter a name" };
  if (bytes(name) > NAME_BYTES) return { field: "name", problem: "The name is too long" };
  if (HIDDEN.test(name)) return { field: "name", problem: "The name has characters that cannot be shown" };
  if (!symbol) return { field: "symbol", problem: "Enter a symbol" };
  if (bytes(symbol) > SYMBOL_BYTES) return { field: "symbol", problem: "The symbol is too long" };
  if (/\s/.test(symbol) || HIDDEN.test(symbol)) return { field: "symbol", problem: "The symbol has a space or a character that cannot be shown" };
  if (description.length > DESCRIPTION_LETTERS) return { field: "description", problem: "The description is too long" };
  const text: CoinText = { ...EMPTY, name, symbol, description };
  for (const kind of ["website", "x", "telegram"] as const) {
    if (!input[kind].trim()) continue;
    const link = linkOf(kind, input[kind]);
    if (!link) return { field: kind, problem: { website: "The website is not an address", x: "That is not an account on X", telegram: "That is not a Telegram link" }[kind] };
    text[kind] = link;
  }
  return { text };
}

/// The document behind the coin's Metaplex account, with the names that wallets and explorers read.
export function documentOf(text: CoinText, picture: string, site: string): Record<string, unknown> {
  const { name, symbol, description, website, x, telegram } = text;
  return {
    name,
    symbol,
    description,
    image: picture,
    ...(website && { external_url: website, website }),
    ...(x && { twitter: x }),
    ...(telegram && { telegram }),
    createdOn: site,
  };
}
