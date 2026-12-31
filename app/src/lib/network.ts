/// Which chain this build talks to. NEXT_PUBLIC_NETWORK is the name of a file in `networks`; anything else stops the build, so
/// that a typing error never points a site at the wrong money. Next replaces the names of the variables in the text, so they
/// must be written out.
import local from "../../../networks/local.json" with { type: "json" };
import mainnet from "../../../networks/mainnet.json" with { type: "json" };

const NETWORKS = { local, mainnet } as const;
export type NetworkName = keyof typeof NETWORKS;

const wanted = process.env.NEXT_PUBLIC_NETWORK || "local";
if (!(wanted in NETWORKS)) throw new Error(`NEXT_PUBLIC_NETWORK is "${wanted}". Known: ${Object.keys(NETWORKS).join(", ")}.`);

export const NETWORK = wanted as NetworkName;
export const ADDRESSES: { rpc: string; pad: string; core: string; table: string } = NETWORKS[NETWORK];
export const IS_MAINNET = NETWORK === "mainnet";
/// False until the programs are deployed. The lookup table is the last thing that a deployment makes. Until then the pages are
/// there, but nothing is read from the chain and nothing can be sent.
export const IS_OPEN = ADDRESSES.table !== "";

/// The address of the RPC node. It is part of the page, so a secret key does not belong in it.
export const RPC_URL = (process.env.NEXT_PUBLIC_RPC_URL || ADDRESSES.rpc).replace(/\/+$/, "");

export const NOT_OPEN = "Not on mainnet yet";
/// What the strip under the header says. Empty on mainnet.
export const NETWORK_NOTE = !IS_OPEN ? `${NOT_OPEN}.` : IS_MAINNET ? "" : "Local chain. Coins and dollars here are not real.";

const EXPLORER = "https://explorer.solana.com";
const cluster = IS_MAINNET ? "" : `?cluster=custom&customUrl=${encodeURIComponent(RPC_URL)}`;

export const explorerTransaction = (signature: string): string => `${EXPLORER}/tx/${signature}${cluster}`;
export const explorerAddress = (address: string): string => `${EXPLORER}/address/${address}${cluster}`;
