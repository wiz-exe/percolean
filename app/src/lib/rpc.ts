/// How a page asks the chain: through `/api/rpc` of this site. The address of the node stays on the server, and what many visitors ask at the same
/// time is asked once.

/// What a page reads, and for how many seconds an answer may be used again. These go out as GET, so that the CDN can answer them.
export const READS = {
  getMultipleAccounts: 1,
  getProgramAccounts: 2,
  getSignaturesForAddress: 2,
  getSlot: 2,
  getAccountInfo: 600,
  getTransaction: 86_400,
  getBlockTime: 86_400,
  getMinimumBalanceForRentExemption: 86_400,
};
export const isRead = (method: string): method is keyof typeof READS => Object.hasOwn(READS, method);

/// The part of this site that answers. While a page is made on the server nothing is asked.
export const RPC_URL = `${typeof window === "undefined" ? "http://localhost" : window.location.origin}/api/rpc`;

/// web3.js waits for ever if nobody answers.
const PATIENCE = 20_000;

/// `fetch` for the Connection of web3.js, which writes every question as POST.
export const ask: typeof fetch = (input, init) => {
  const signal = AbortSignal.timeout(PATIENCE);
  const { method, params = [] } = JSON.parse(init!.body as string) as { method: string; params?: unknown[] };
  if (!isRead(method)) return fetch(input, { ...init, signal });
  return fetch(`${input}?${new URLSearchParams({ method, params: JSON.stringify(params) })}`, { signal });
};
