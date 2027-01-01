import type { NextConfig } from "next";
import { fileURLToPath } from "node:url";

/// Nobody may put a page into his own frame, where he could lay something over the buttons.
const HEADERS = {
  "Content-Security-Policy": "frame-ancestors 'none'",
  "X-Frame-Options": "DENY",
  "X-Content-Type-Options": "nosniff",
  "Referrer-Policy": "strict-origin-when-cross-origin",
  "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
};

const headers = Object.entries(HEADERS).map(([key, value]) => ({ key, value }));

const config: NextConfig = {
  // The SDK and the network files stand beside this folder.
  turbopack: { root: fileURLToPath(new URL("..", import.meta.url)) },
  transpilePackages: ["percolean-sdk", "percolean-keeper"],
  poweredByHeader: false,
  devIndicators: false,
  // Next writes no texts of its own into this folder.
  agentRules: false,
  experimental: { agentUpgrade: false },
  images: { unoptimized: true },
  // Not for the files of coins. They have a stricter policy of their own, and outside of Vercel this one would replace it.
  headers: async () => [{ source: "/((?!api/(?:file|ipfs)/).*)", headers }],
};

export default config;
