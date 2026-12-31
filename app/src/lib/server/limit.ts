/// False for whoever comes more than `most` times within `window` ms. Every instance of the server counts for itself.
export function limit(most: number, window: number): (who: string, now?: number) => boolean {
  const visits = new Map<string, { since: number; count: number }>();
  return (who, now = Date.now()) => {
    let visit = visits.get(who);
    if (!visit || now - visit.since >= window) {
      if (visits.size > 5_000) visits.clear();
      visits.set(who, (visit = { since: now, count: 0 }));
    }
    return ++visit.count <= most;
  };
}

/// Who asks. The host writes this header itself.
export const visitorOf = (request: Request): string => (request.headers.get("x-forwarded-for") ?? "").split(",")[0].trim() || "unknown";
