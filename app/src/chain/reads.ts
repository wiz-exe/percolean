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
  type Page,
  PublicKey,
  type raydium,
  readCoinHistory,
  readCoins,
  readDesk,
  readHoldings,
  readNames,
  readRaydium,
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
import { ADDRESSES, IS_OPEN } from "@/lib/network";
import { fillsOf } from "@/lib/rows";
import { latestSlot } from "./latest";
import { lasts, namesOf } from "./names";
import { ENOUGH, join, readBack, readNew, type Tape } from "./tape";

const [PAD, CORE] = IS_OPEN ? [new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core)] : [NOBODY, NOBODY];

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
const keysOf = (mints: readonly string[]) => mints.map((mint) => new PublicKey(mint));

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
    queryFn: async () => (IS_OPEN ? listCoins(connection, await placesOf(client, connection), latestSlot()) : []),
    refetchInterval: IS_OPEN && 8_000,
  });
}

/// A name with everything that its creator wrote.
export interface About extends CoinName, Omit<Document, "picture"> {
  /// The creator can still change the name and the picture.
  mutable: boolean;
}

const nothing: Record<string, Document> = {};
const byUri = (results: { data?: Document & { uri: string } }[]): Record<string, Document> => {
  const found = results.flatMap(({ data }) => (data ? [[data.uri, data] as const] : []));
  return found.length > 0 ? Object.fromEntries(found) : nothing;
};

/// Names, pictures and links of these coins. Undefined until the names are there; the pictures come later.
export function useAbout(mints: readonly string[] | undefined): ((mint: string) => About) | undefined {
  const { connection } = useConnection();
  const client = useQueryClient();
  const read = useQuery({
    queryKey: ["names", mints?.join() ?? ""],
    enabled: mints !== undefined,
    queryFn: () => {
      return namesOf(mints!, async (missing) => readNames(connection, await placesOf(client, connection), keysOf(missing)));
    },
    placeholderData: (before) => before,
    staleTime: ({ state }) => (state.data ? lasts(state.data) : 0),
    refetchInterval: ({ state }) => (state.data ? lasts(state.data) : false),
  });
  const uris = useMemo(() => [...new Set(Object.values(read.data ?? {}).flatMap((one) => (one?.uri ? [one.uri] : [])))], [read.data]);
  const documents = useQueries({
    queries: uris.map((uri) =>
      queryOptions({
        queryKey: ["document", uri],
        queryFn: async () => ({ ...(await readDocument(uri)), uri }),
        staleTime: Infinity,
        gcTime: Infinity,
        retry: 1,
        // IPFS can lack the file of a new coin for some minutes
        refetchInterval: ({ state }) => (state.data || state.errorUpdateCount > 10 ? false : 60_000),
      }),
    ),
    combine: byUri,
  });
  const ready = mints !== undefined && (read.data !== undefined || read.isError);
  return useMemo(() => {
    if (!ready) return undefined;
    return (mint) => {
      const { name, symbol, uri = "", mutable = false } = read.data?.[mint] ?? {};
      const document = documents[uri] ?? { links: {} };
      return { ...document, mint, name: name || shortAddress(mint), symbol: symbol || mint.slice(0, 4), mutable };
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
  /// The coin's pool on Raydium, or null.
  raydium: raydium.RaydiumPool | null;
  desk?: Desk;
}

export const hasMoved = ({ coin }: CoinState): boolean => !coin.pool.equals(NOBODY);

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
          const desk = await readDesk(connection, at, key, user, latestSlot());
          return { state: desk.state, raydium: desk.raydium, desk };
        } catch (problem) {
          if (!String(problem).includes("there is no coin")) throw problem;
          return null;
        }
      }
      const [state] = await readCoins(connection, at, [key], latestSlot());
      if (!state) return null;
      const [raydium] = hasMoved(state) ? await readRaydium(connection, at, [key], latestSlot()) : [null];
      return { state, raydium };
    },
    placeholderData: (before) => (before?.state.coin.mint.toBase58() === mint ? { ...before, desk: undefined } : undefined),
    refetchInterval: 3_000,
  });
}

const PAGE = 100;

/// Everything that happened to a coin: the newest trades, then what is new, and older ones on demand. `count`: the trades that the coin has
/// counted itself, if the page knows it.
export function useTape(mint: string, count = 0n) {
  const { connection } = useConnection();
  const client = useQueryClient();
  const queryKey = ["tape", mint];
  const read = async (page: Page) => {
    return readCoinHistory(connection, await placesOf(client, connection), new PublicKey(mint), { limit: PAGE, ...page });
  };

  const tape = useQuery({
    queryKey,
    queryFn: async (): Promise<Tape> => {
      const known = client.getQueryData<Tape>(queryKey);
      const counts = { count, due: known?.count ?? 0n };
      if (!known?.newest) return { ...(await readBack(read, ENOUGH)), ...counts };
      const news = await readNew(read, known.newest);
      // After a long time in the background something is missing between the two, and the list begins again.
      if (news.older) return { ...news, ...counts };
      // Older ones may have come in the meantime.
      return { ...join(client.getQueryData<Tape>(queryKey) ?? known, news), ...counts };
    },
    refetchInterval: 5_000,
  });
  const more = useMutation({
    mutationFn: async () => {
      const older = client.getQueryData<Tape>(queryKey)?.older;
      const page = await readBack(read, 1, older);
      // not if the list has begun again in the meantime
      client.setQueryData<Tape>(queryKey, (now) => (now && now.older === older ? { ...now, ...join(page, now) } : now));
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
    queryFn: async () => readTrader(connection, await placesOf(client, connection), user!, latestSlot()),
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
      const found = await readHoldings(connection, await placesOf(client, connection), user!, keysOf(mints!));
      return Object.fromEntries(mints!.map((mint, n) => [mint, found[n] ?? 0n]));
    },
    refetchInterval: 8_000,
  });
}

/// The pools on Raydium of these coins, which have moved there.
export function usePools(mints: readonly string[]): Readonly<Record<string, raydium.RaydiumPool | null>> {
  const { connection } = useConnection();
  const client = useQueryClient();
  const { data } = useQuery({
    queryKey: ["pools", mints.join()],
    enabled: mints.length > 0,
    queryFn: async (): Promise<Record<string, raydium.RaydiumPool | null>> => {
      const found = await readRaydium(connection, await placesOf(client, connection), keysOf(mints), latestSlot());
      return Object.fromEntries(mints.map((mint, n) => [mint, found[n]]));
    },
    placeholderData: (before) => before,
    refetchInterval: 8_000,
  });
  return data ?? NONE;
}

const PAGES = 10;

/// The price at which each open position was opened, by the number of its market. Core does not keep it, so it comes from the
/// user's own trades. Undefined for one that they do not explain.
export function useEntries(trader: Trader | undefined): Readonly<Record<string, bigint | undefined>> {
  const { connection } = useConnection();
  const client = useQueryClient();
  const open = [...(trader?.mints ?? [])]
    .map(([id, mint]) => ({ id: String(id), mint, size: sizeIn(trader!.account, id) }))
    .filter((one) => one.size !== 0n);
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
    refetchInterval: ({ state: { data, dataUpdateCount } }) => {
      return data && Object.values(data).includes(undefined) && dataUpdateCount < 4 ? 4_000 : false;
    },
  });
  return data ?? NONE;
}
const NONE = {};

// dollars

const MINUTE = 60_000;

/// What one SOL costs in dollars, if this site knows it. It only stands beside what the chain says.
export function useUsd(): number | undefined {
  const { data } = useQuery({
    queryKey: ["usd"],
    queryFn: async () => {
      const answer = await fetch("/api/sol", { signal: AbortSignal.timeout(10_000) });
      return ((await answer.json()) as { usd: number | null }).usd;
    },
    staleTime: MINUTE,
    refetchInterval: MINUTE,
  });
  return data ?? undefined;
}
