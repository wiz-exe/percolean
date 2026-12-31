"use client";

import { Notice } from "@/components/ui";

export default function PageError({ error, retry }: { error: Error; retry: () => void }) {
  return (
    <div className="max-w-xl py-16">
      <Notice tone="error" onRetry={retry}>
        This page broke: {error.message.slice(0, 200)}
      </Notice>
    </div>
  );
}
