"use client";

import "@/lib/buffer";
import { QueryClient, QueryClientProvider } from "@tanstack/react-query";
import { useState, type ReactNode } from "react";
import { WalletProvider } from "@/components/Wallet";

export function Providers({ children }: { children: ReactNode }) {
  const [client] = useState(() => {
    return new QueryClient({ defaultOptions: { queries: { staleTime: 3_000, refetchOnWindowFocus: false, retry: 1 } } });
  });
  return (
    <QueryClientProvider client={client}>
      <WalletProvider>{children}</WalletProvider>
    </QueryClientProvider>
  );
}
