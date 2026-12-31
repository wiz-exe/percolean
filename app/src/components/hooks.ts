"use client";

import { useEffect, useRef, useState, useSyncExternalStore, type RefObject } from "react";

/// The width of an element in CSS pixels, so that a drawing has one unit per pixel at every size.
export function useWidth<T extends HTMLElement>(): [RefObject<T | null>, number] {
  const ref = useRef<T | null>(null);
  const [width, setWidth] = useState(0);
  useEffect(() => {
    if (!ref.current) return;
    const observer = new ResizeObserver(([entry]) => setWidth(Math.round(entry?.contentRect.width ?? 0)));
    observer.observe(ref.current);
    return () => observer.disconnect();
  }, []);
  return [ref, width];
}

/// `value` once it has not changed for `ms`.
export function useSettled<T>(value: T, ms: number): T {
  const [settled, setSettled] = useState(value);
  useEffect(() => {
    const timer = setTimeout(() => setSettled(value), ms);
    return () => clearTimeout(timer);
  }, [value, ms]);
  return settled;
}

// One clock for all "12s" labels. 0 on the server and in the first render, so that both render the same text.
let now = 0;
const listeners = new Set<() => void>();
let timer: ReturnType<typeof setInterval> | undefined;

function listen(callback: () => void): () => void {
  listeners.add(callback);
  if (!timer) {
    now = Math.floor(Date.now() / 1000);
    timer = setInterval(() => {
      now = Math.floor(Date.now() / 1000);
      for (const l of listeners) l();
    }, 5_000);
  }
  return () => {
    listeners.delete(callback);
    if (listeners.size === 0) {
      clearInterval(timer);
      timer = undefined;
    }
  };
}

/// Unix seconds, new every five seconds. 0 while unknown.
export function useNow(): number {
  return useSyncExternalStore(listen, () => now, () => 0);
}

/// A number that this browser remembers.
export function useStored(key: string, start: number): [number, (value: number) => void] {
  const read = () => {
    try {
      const kept = Number(localStorage.getItem(key));
      return Number.isFinite(kept) && kept > 0 ? kept : start;
    } catch {
      return start;
    }
  };
  const value = useSyncExternalStore(
    (callback) => {
      stored.add(callback);
      return () => stored.delete(callback);
    },
    read,
    () => start,
  );
  const set = (next: number) => {
    try {
      localStorage.setItem(key, String(next));
    } catch {
      // A browser that keeps nothing uses the start value.
    }
    for (const callback of stored) callback();
  };
  return [value, set];
}
const stored = new Set<() => void>();
