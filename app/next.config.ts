import type { NextConfig } from "next";
import { fileURLToPath } from "node:url";

const config: NextConfig = {
  // The SDK and the network files stand beside this folder.
  turbopack: { root: fileURLToPath(new URL("..", import.meta.url)) },
  transpilePackages: ["percolean-sdk"],
  poweredByHeader: false,
  devIndicators: false,
};

export default config;
