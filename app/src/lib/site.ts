/// Who this site says it is. Every page title, link preview and wallet prompt reads the name from here.
export const SITE_NAME = "percolean";
export const SITE_TAGLINE = "Launch a coin. Long it or short it from the first minute.";
export const SOURCE = "https://github.com/wiz-exe/percolean";

/// Where everybody trades a coin that has moved to Raydium.
export const raydiumSwap = (mint: string): string => `https://raydium.io/swap/?inputMint=sol&outputMint=${mint}`;

/// The origin of absolute links: the domain, else the production address that Vercel gives, else this computer.
export const SITE_URL = (
  process.env.NEXT_PUBLIC_SITE_URL ||
  (process.env.NEXT_PUBLIC_VERCEL_PROJECT_PRODUCTION_URL && `https://${process.env.NEXT_PUBLIC_VERCEL_PROJECT_PRODUCTION_URL}`) ||
  "http://localhost:3000"
).replace(/\/$/, "");
