"use client";

/// All reads of the chain, each as a query that several components can share. Keys are strings, values come from the SDK.
import "@/lib/buffer";
import { useConnection, useWallet } from "@solana/wallet-adapter-react";
import { type QueryClient, queryOptions, useMutation, useQueries, useQuery, useQueryClient } from "@tanstack/react-query";
import {
  type AccountRpc,
  type Addresses,
  type CoinState,
  type Desk,
  listCoins,
  NOBODY,
  openLaunchpad,
  PublicKey,
  readCoinHistory,
  readCoins,
  readDesk,
  readHoldings,
  readNames,
  readTrader,
  readTraderHistory,
  type Seen,
  sizeIn,
  type Traded,
  type Trader,
} from "percolean-sdk";
import { useMemo } from "react";
import type { CoinName } from "@/components/types";
import { type Document, readDocument } from "@/lib/document";
import { entryOf, fillsNeeded } from "@/lib/entry";
import { shortAddress } from "@/lib/format";
import { readable } from "@/lib/launch";
import { ADDRESSES, IS_OPEN } from "@/lib/network";
import { fillsOf } from "@/lib/rows";

const [PAD, CORE] = IS_OPEN ? [new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core)] : [NOBODY, NOBODY];

/// The slot of the last transaction that this page has sent. Every later read has to know it.
let latest: number | undefined;
export function sawSlot(slot: number): void {
  latest = Math.max(latest ?? 0, slot);
}

// the launchpad

const launchpad = (rpc: AccountRpc) =>
  queryOptions({
    queryKey: ["launchpad"],
    enabled: IS_OPEN,
    queryFn: () => openLaunchpad(rpc, PAD, CORE),
    staleTime: 600_000,
    refetchInterval: 600_000,
  });

const placesOf = async (client: QueryClient, rpc: AccountRpc): Promise<Addresses> => (await client.ensureQueryData(launchpad(rpc))).at;

export function useLaunchpad() {
  const { connection } = useConnection();
  return useQuery(launchpad(connection));
}

// coins

export function useCoins() {
  const { connection } = useConnection();
  const client = useQueryClient();
  return useQuery({
    queryKey: ["coins"],
    queryFn: async () => (IS_OPEN ? listCoins(connection, await placesOf(client, connection), latest) : []),
    refetchInterval: IS_OPEN && 8_000,
  });
}

/// A name with everything that its creator wrote.
export interface About extends CoinName, Omit<Document, "picture"> {}

type Names = Record<string, { name: string; symbol: string; uri: string } | null>;
const names = new Map<string, NonNullable<Names[string]>>();

const nothing: Record<string, Document> = {};
const byUri = (results: { data?: Document & { uri: string } }[]): Record<string, Document> => {
  const found = results.flatMap(({ data }) => (data ? [[data.uri, data] as const] : []));
  return found.length > 0 ? Object.fromEntries(found) : nothing;
};

/// Names, pictures and links of these coins. They never change, so each is read once. Undefined until the names are there; the
/// pictures come later.
export function useAbout(mints: readonly string[] | undefined): ((mint: string) => About) | undefined {
  const { connection } = useConnection();
  const client = useQueryClient();
  const read = useQuery({
    queryKey: ["names", mints?.join() ?? ""],
    enabled: mints !== undefined,
    queryFn: async (): Promise<Names> => {
      const missing = mints!.filter((mint) => !names.has(mint));
      const found = missing.length ? await readNames(connection, await placesOf(client, connection), missing.map((mint) => new PublicKey(mint))) : [];
      found.forEach((one, n) => one && names.set(missing[n], { name: readable(one.name), symbol: readable(one.symbol), uri: one.uri }));
      return Object.fromEntries(mints!.map((mint) => [mint, names.get(mint) ?? null]));
    },
    placeholderData: (before) => before,
    staleTime: Infinity,
    refetchInterval: ({ state }) => (state.data && Object.values(state.data).includes(null) ? 20_000 : false),
  });
  const uris = useMemo(() => [...new Set(Object.values(read.data ?? {}).flatMap((one) => (one?.uri ? [one.uri] : [])))], [read.data]);
  const documents = useQueries({
    queries: uris.map((uri) => ({
      queryKey: ["document", uri],
      queryFn: async () => ({ ...(await readDocument(uri)), uri }),
      staleTime: Infinity,
      gcTime: Infinity,
      retry: 1,
    })),
    combine: byUri,
  });
  const ready = mints !== undefined && (read.data !== undefined || read.isError);
  return useMemo(() => {
    if (!ready) return undefined;
    return (mint) => {
      const one = read.data?.[mint];
      const document = documents[one?.uri ?? ""] ?? { links: {} };
      return { ...document, mint, name: one?.name || shortAddress(mint), symbol: one?.symbol || mint.slice(0, 4) };
    };
  }, [ready, read.data, documents]);
}

/// Unix seconds of a slot between the oldest of `slots` and now. Two block times are enough, because slots come evenly.
export function useTimes(slots: readonly bigint[] | undefined): (slot: bigint) => number | undefined {
  const { connection } = useConnection();
  const oldest = slots?.length ? slots.reduce((a, b) => (b < a ? b : a)) : undefined;
  const { data } = useQuery({
    queryKey: ["times", String(oldest)],
    enabled: oldest !== undefined,
    queryFn: async () => {
      const slot = Number(oldest);
      const last = await connection.getSlot("confirmed");
      const [then, now] = await Promise.all([slot, last].map((one) => connection.getBlockTime(one).catch(() => null)));
      const end = now ?? Date.now() / 1_000;
      const pace = then !== null && last > slot ? (end - then) / (last - slot) : SLOT;
      return { last, end, pace };
    },
    staleTime: 600_000,
    refetchInterval: 600_000,
  });
  return useMemo(() => (slot) => data && Math.round(data.end - (data.last - Number(slot)) * data.pace), [data]);
}
/// Seconds in a slot, if a node has forgotten the first block of the oldest coin.
const SLOT = 0.22;

// one coin

/// A coin, and with a wallet everything that its orders depend on.
export interface Seat {
  state: CoinState;
  desk?: Desk;
}

/// `data` is null if this address is not a coin of the launchpad.
export function useSeat(mint: string) {
  const { connection } = useConnection();
  const client = useQueryClient();
  const user = useWallet().publicKey;
  return useQuery({
    queryKey: ["seat", mint, user?.toBase58() ?? ""],
    queryFn: async (): Promise<Seat | null> => {
      const at = await placesOf(client, connection);
      const key = new PublicKey(mint);
      if (user) {
        try {
          const desk = await readDesk(connection, at, key, user, latest);
          return { state: desk.state, desk };
        } catch (problem) {
          if (!String(problem).includes("there is no coin")) throw problem;
          return null;
        }
      }
      const [state] = await readCoins(connection, at, [key], latest);
      return state ? { state } : null;
    },
    placeholderData: (before) => (before?.state.coin.mint.toBase58() === mint ? { state: before.state } : undefined),
    refetchInterval: 3_000,
  });
}

interface Tape {
  /// Oldest first.
  events: Seen[];
  newest?: string;
  older?: string;
}
const PAGE = 100;

/// Everything that happened to a coin: the newest hundred transactions, then what is new, and older ones on demand.
export function useTape(mint: string) {
  const { connection } = useConnection();
  const client = useQueryClient();
  const queryKey = ["tape", mint];
  const read = async (page: { before?: string; until?: string }) =>
    readCoinHistory(connection, await placesOf(client, connection), new PublicKey(mint), { limit: PAGE, ...page });

  const tape = useQuery({
    queryKey,
    queryFn: async (): Promise<Tape> => {
      const until = client.getQueryData<Tape>(queryKey)?.newest;
      const first = await read({ until });
      const events = [...first.events];
      for (let before = first.older; until && before; ) {
        const page = await read({ until, before });
        events.unshift(...page.events);
        before = page.older;
      }
      // Older ones may have come in the meantime.
      const now = client.getQueryData<Tape>(queryKey);
      return { events: [...(now?.events ?? []), ...events], newest: first.newest, older: now ? now.older : first.older };
    },
    refetchInterval: 5_000,
  });
  const more = useMutation({
    mutationFn: async () => {
      const page = await read({ before: client.getQueryData<Tape>(queryKey)?.older });
      client.setQueryData<Tape>(queryKey, (now) => now && { ...now, events: [...page.events, ...now.events], older: page.older });
    },
  });
  return { ...tape, more: tape.data?.older ? () => more.mutate() : undefined, loading: more.isPending };
}

// one user

/// The connected wallet with its portfolio.
export function useTrader() {
  const { connection } = useConnection();
  const client = useQueryClient();
  const user = useWallet().publicKey;
  return useQuery({
    queryKey: ["trader", user?.toBase58() ?? ""],
    enabled: IS_OPEN && user !== null,
    queryFn: async () => readTrader(connection, await placesOf(client, connection), user!, latest),
    refetchInterval: 4_000,
  });
}

/// How many of each of these coins the wallet has.
export function useHoldings(mints: readonly string[] | undefined) {
  const { connection } = useConnection();
  const client = useQueryClient();
  const user = useWallet().publicKey;
  return useQuery({
    queryKey: ["holdings", user?.toBase58() ?? "", mints?.length ?? 0],
    enabled: user !== null && mints !== undefined,
    queryFn: async (): Promise<Record<string, bigint>> => {
      const found = await readHoldings(connection, await placesOf(client, connection), user!, mints!.map((mint) => new PublicKey(mint)));
      return Object.fromEntries(mints!.map((mint, n) => [mint, found[n] ?? 0n]));
    },
    refetchInterval: 8_000,
  });
}

const PAGES = 10;

/// The price at which each open position was opened, by the number of its market. Core does not keep it, so it comes from the
/// user's own trades. Undefined for one that they do not explain.
export function useEntries(trader: Trader | undefined): Readonly<Record<string, bigint | undefined>> {
  const { connection } = useConnection();
  const client = useQueryClient();
  const open = [...(trader?.mints ?? [])].map(([id, mint]) => ({ id: String(id), mint, size: sizeIn(trader!.account, id) })).filter((one) => one.size !== 0n);
  const { data } = useQuery({
    queryKey: ["entries", trader?.user.toBase58() ?? "", open.map((one) => `${one.id}:${one.size}`).join()],
    enabled: open.length > 0,
    queryFn: async (): Promise<Record<string, bigint | undefined>> => {
      const at = await placesOf(client, connection);
      let events: Seen<Traded>[] = [];
      const fills = (mint: PublicKey) => fillsOf(events, at.of(mint).coin.toBase58());
      for (let n = 0, before: string | undefined; n < PAGES; n++) {
        const page = await readTraderHistory(connection, at, trader!.user, { limit: 50, before });
        events = [...page.events, ...events];
        before = page.older;
        if (!before || open.every(({ mint, size }) => fillsNeeded(size, fills(mint)) !== undefined)) break;
      }
      return Object.fromEntries(open.map(({ id, mint, size }) => [id, entryOf(size, fills(mint))]));
    },
    placeholderData: (before) => before,
    staleTime: Infinity,
    // Right after a trade a node can show the new size before it lists the trade.
    refetchInterval: ({ state }) => (state.data && Object.values(state.data).includes(undefined) && state.dataUpdateCount < 4 ? 4_000 : false),
  });
  return data ?? NONE;
}
const NONE = {};
