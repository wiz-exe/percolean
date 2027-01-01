/// So many visitors are remembered. One more pushes out the one whose time began first. To forget all of them would free everybody at once.
const MOST = 5_000;

/// False for whoever comes more than `most` times within `window` ms. Every instance of the server counts for itself.
export function limit(most: number, window: number): (who: string, now?: number) => boolean {
  // In the order in which their times began, so the first one is over, or it is the next that will be.
  const visits = new Map<string, { since: number; count: number }>();
  return (who, now = Date.now()) => {
    let visit = visits.get(who);
    if (!visit || now - visit.since >= window) {
      visits.delete(who);
      visits.set(who, (visit = { since: now, count: 0 }));
      if (visits.size > MOST) visits.delete(visits.keys().next().value!);
    }
    return ++visit.count <= most;
  };
}

/// Who asks. The host writes this header itself. With IPv6 everybody has 2^64 addresses or more, which begin with the same four groups.
export function visitorOf({ headers }: { headers: Pick<Headers, "get"> }): string {
  const address = (headers.get("x-forwarded-for") ?? "").split(",")[0].trim();
  if (!address.includes(":") || address.includes(".")) return address || "unknown";
  const [start, end] = address.split("::").map((part) => part.split(":").filter(Boolean));
  const groups = end ? [...start, ...Array<string>(Math.max(8 - start.length - end.length, 0)).fill("0"), ...end] : start;
  return groups.slice(0, 4).join(":");
}

/// Does a page of another site ask, through the browser of a visitor? Only the browser writes this header. Without one it is no page at
/// all.
export const isForeign = (request: Request): boolean => (request.headers.get("sec-fetch-site") ?? "same-origin") !== "same-origin";
