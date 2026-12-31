/// Which chain this build talks to. NEXT_PUBLIC_NETWORK is `local`, `devnet` or `mainnet`; anything else stops the build, so
/// that a typing error never points a site at the wrong money. Next replaces the names of the variables in the text, so they
/// must be written out.
import local from "../../../networks/local.json" with { type: "json" };

const NETWORKS = { local } as const;
export type NetworkName = keyof typeof NETWORKS;

const wanted = process.env.NEXT_PUBLIC_NETWORK || "local";
if (!(wanted in NETWORKS)) throw new Error(`NEXT_PUBLIC_NETWORK is "${wanted}". Known: ${Object.keys(NETWORKS).join(", ")}.`);

export const NETWORK = wanted as NetworkName;
export const ADDRESSES = NETWORKS[NETWORK];
export const IS_MAINNET = (NETWORK as string) === "mainnet";

/// The address of the RPC node. It is part of the page, so a secret key does not belong in it.
export const RPC_URL = (process.env.NEXT_PUBLIC_RPC_URL || ADDRESSES.rpc).replace(/\/+$/, "");

/// What the strip under the header says. Empty on mainnet.
export const NETWORK_NOTE = IS_MAINNET ? "" : NETWORK === "local" ? "Local chain. Coins and dollars here are not real." : "Devnet. Coins and dollars here are not real.";

const EXPLORER = "https://explorer.solana.com";
const cluster = IS_MAINNET ? "" : NETWORK === "local" ? `?cluster=custom&customUrl=${encodeURIComponent(RPC_URL)}` : `?cluster=${NETWORK}`;

export const explorerTransaction = (signature: string): string => `${EXPLORER}/tx/${signature}${cluster}`;
export const explorerAddress = (address: string): string => `${EXPLORER}/address/${address}${cluster}`;
