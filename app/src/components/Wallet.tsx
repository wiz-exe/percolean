"use client";

/// The wallet. No wallet is listed by name: every installed one that follows the Wallet Standard (Phantom, Solflare, Backpack
/// and others) is found by itself.
import type { Adapter, WalletError } from "@solana/wallet-adapter-base";
import { ConnectionProvider, useWallet, WalletProvider as AdapterProvider } from "@solana/wallet-adapter-react";
import { useWalletModal, WalletModalProvider } from "@solana/wallet-adapter-react-ui";
import { createContext, useCallback, useContext, useEffect, useMemo, useRef, useState, type ReactNode } from "react";
import { shortAddress } from "@/lib/format";
import { explorerAddress, NETWORK } from "@/lib/network";
import { ask, RPC_URL } from "@/lib/rpc";
import { TestWallet } from "@/lib/testWallet";
import { BUTTON } from "./ui";

const Problem = createContext<{ problem?: string; clear: () => void }>({ clear: () => undefined });
const CONFIG = { commitment: "confirmed", fetch: ask } as const;
const EXTRA: Adapter[] = NETWORK === "local" ? [new TestWallet()] : [];

function sentence(error: WalletError, adapter?: Adapter): string {
  const wallet = adapter?.name ?? "The wallet";
  const text = (error.message || (error.error as Error | undefined)?.message || "").toString();
  if (/reject|denied|declin|cancel|closed/i.test(text)) return `${wallet} declined.`;
  if (error.name === "WalletNotReadyError") return `${wallet} is not installed in this browser.`;
  return text ? `${wallet} could not connect: ${text.slice(0, 160)}` : `${wallet} could not connect.`;
}

export function WalletProvider({ children }: { children: ReactNode }) {
  const [problem, setProblem] = useState<string>();
  // A page that opens only looks whether the wallet is still there. Nobody has to hear that it is locked before he has asked for it.
  const asked = useRef(false);
  // A signature that was refused is told beside its button, and a wallet that is gone by the button to connect one.
  const onError = useCallback((error: WalletError, adapter?: Adapter) => {
    if (asked.current && !/^Wallet(Sign|Disconnect)/.test(error.name)) setProblem(sentence(error, adapter));
  }, []);
  const clear = useCallback(() => {
    asked.current = true;
    setProblem(undefined);
  }, []);
  const shared = useMemo(() => ({ problem, clear }), [problem, clear]);
  return (
    <ConnectionProvider endpoint={RPC_URL} config={CONFIG}>
      <AdapterProvider wallets={EXTRA} autoConnect onError={onError} localStorageKey="percolean:wallet">
        <WalletModalProvider>
          <Problem.Provider value={shared}>{children}</Problem.Provider>
        </WalletModalProvider>
      </AdapterProvider>
    </ConnectionProvider>
  );
}

/// What the pages need to know about the wallet.
export function useAccount(): { address?: string; busy: boolean; connect: () => void } {
  const { publicKey, connecting, disconnecting } = useWallet();
  const { setVisible } = useWalletModal();
  const { clear } = useContext(Problem);
  const connect = useCallback(() => {
    clear();
    setVisible(true);
  }, [clear, setVisible]);
  return { address: publicKey?.toBase58(), busy: connecting || disconnecting, connect };
}

export function WalletButton() {
  const { address, busy, connect } = useAccount();
  const { wallet, disconnect } = useWallet();
  const { problem, clear } = useContext(Problem);
  const [open, setOpen] = useState(false);
  const [copied, setCopied] = useState(false);
  const box = useRef<HTMLDivElement>(null);

  useEffect(() => {
    if (!open) return;
    const outside = (e: PointerEvent) => !box.current?.contains(e.target as Node) && setOpen(false);
    const escape = (e: KeyboardEvent) => e.key === "Escape" && setOpen(false);
    window.addEventListener("pointerdown", outside);
    window.addEventListener("keydown", escape);
    return () => {
      window.removeEventListener("pointerdown", outside);
      window.removeEventListener("keydown", escape);
    };
  }, [open]);

  if (!address) {
    return (
      <>
        <button type="button" onClick={connect} disabled={busy} className={`${BUTTON.small} !h-9 px-4`}>
          {busy ? "Connecting" : "Connect wallet"}
        </button>
        {problem && (
          <div role="alert" className="absolute inset-x-0 top-full flex gap-4 bg-wall-2 px-5 py-2.5 text-[0.9375rem] text-ink-2 md:px-8">
            <p className="min-w-0 flex-1">{problem}</p>
            <button type="button" onClick={clear} className="font-semibold underline underline-offset-4">
              Close
            </button>
          </div>
        )}
      </>
    );
  }

  const item = "block w-full px-1.5 py-1.5 text-left text-ink-2 transition-colors hover:text-cobalt-bright";
  return (
    <div ref={box} className="relative">
      <button
        type="button"
        aria-haspopup="menu"
        aria-expanded={open}
        aria-label={`Wallet ${address}`}
        onClick={() => {
          setCopied(false);
          setOpen(!open);
        }}
        className={`${BUTTON.small} num !h-9 gap-2`}
      >
        {wallet?.adapter.icon && (
          // eslint-disable-next-line @next/next/no-img-element
          <img src={wallet.adapter.icon} alt="" width={16} height={16} />
        )}
        {shortAddress(address)}
      </button>
      {open && (
        <div role="menu" aria-label="Wallet" className="tile absolute right-0 top-[calc(100%+8px)] z-50 w-56">
          <button
            type="button"
            role="menuitem"
            className={item}
            onClick={() => void navigator.clipboard?.writeText(address).then(() => setCopied(true), () => undefined)}
          >
            {copied ? "Copied" : "Copy address"}
          </button>
          <a role="menuitem" href={explorerAddress(address)} target="_blank" rel="noreferrer noopener" className={item}>
            Open in the explorer
          </a>
          <button
            type="button"
            role="menuitem"
            className={item}
            onClick={() => {
              setOpen(false);
              connect();
            }}
          >
            Change wallet
          </button>
          <button
            type="button"
            role="menuitem"
            className={item}
            onClick={() => {
              setOpen(false);
              void disconnect().catch(() => undefined);
            }}
          >
            Disconnect
          </button>
        </div>
      )}
    </div>
  );
}
