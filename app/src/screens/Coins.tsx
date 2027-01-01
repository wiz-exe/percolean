"use client";

import { useMemo } from "react";
import { useAbout, useCoins, useLaunchpad, useTimes, useUsd } from "@/chain/reads";
import { Board } from "@/components/Board";
import { IS_OPEN } from "@/lib/network";
import { rowOf } from "@/lib/rows";

export function Coins() {
  const pad = useLaunchpad();
  const coins = useCoins();
  const usd = useUsd();
  const mints = useMemo(() => coins.data?.map(({ coin }) => coin.mint.toBase58()), [coins.data]);
  const about = useAbout(mints);
  const timeOf = useTimes(useMemo(() => coins.data?.map(({ coin }) => coin.createdSlot), [coins.data]));
  const rows = useMemo(() => {
    if (!IS_OPEN) return [];
    if (!pad.data || !coins.data || !about) return undefined;
    return coins.data.map((state) => rowOf(state, about(state.coin.mint.toBase58()), pad.data.config, timeOf(state.coin.createdSlot)));
  }, [pad.data, coins.data, about, timeOf]);
  return <Board coins={rows} usd={usd} failed={coins.isError} onRetry={() => void coins.refetch()} retrying={coins.isFetching} />;
}
