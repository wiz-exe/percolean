import { BaseSignerWalletAdapter, WalletNotConnectedError, WalletReadyState, type WalletName } from "@solana/wallet-adapter-base";
import { Keypair, type PublicKey, type Transaction, type VersionedTransaction } from "@solana/web3.js";

const PLACE = "percolean:test-wallet";
const ICON =
  "data:image/svg+xml;base64," +
  "PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAzMiAzMiI+PHBhdGggZmlsbD0iI2ZmYTk0ZCIgZD0i" +
  "TTAgMGgzMnYzMkgweiIvPjxwYXRoIGZpbGw9IiMwYTBiMGMiIGQ9Ik03IDloMTh2NEgxOHYxMWgtNFYxM0g3eiIvPjwvc3ZnPg==";

/// A wallet inside the page, listed on the local chain only: nobody needs an extension to try the site. The key is made in this
/// browser, stays in it, and signs without asking. It must never hold real money.
export class TestWallet extends BaseSignerWalletAdapter<"Test wallet"> {
  readonly name = "Test wallet" as WalletName<"Test wallet">;
  readonly url = "https://github.com/anza-xyz/wallet-adapter";
  readonly icon = ICON;
  readonly supportedTransactionVersions = new Set(["legacy", 0] as const);
  readonly connecting = false;
  readonly readyState = typeof window === "undefined" ? WalletReadyState.Unsupported : WalletReadyState.Installed;
  #key: Keypair | null = null;

  get publicKey(): PublicKey | null {
    return this.#key?.publicKey ?? null;
  }

  async connect(): Promise<void> {
    // The adapter library misses an event that comes before its own set-up is over (React runs that twice in development).
    await null;
    if (this.#key) return;
    const kept = localStorage.getItem(PLACE);
    this.#key = kept ? Keypair.fromSecretKey(Uint8Array.from(JSON.parse(kept) as number[])) : Keypair.generate();
    if (!kept) localStorage.setItem(PLACE, JSON.stringify([...this.#key.secretKey]));
    this.emit("connect", this.#key.publicKey);
  }

  async disconnect(): Promise<void> {
    this.#key = null;
    this.emit("disconnect");
  }

  async signTransaction<T extends Transaction | VersionedTransaction>(transaction: T): Promise<T> {
    if (!this.#key) throw new WalletNotConnectedError();
    if ("version" in transaction) transaction.sign([this.#key]);
    else transaction.partialSign(this.#key);
    return transaction;
  }
}
