const SOURCE = "https://api.coinbase.com/v2/prices/SOL-USD/spot";
const PATIENCE = 5_000; // ms
const MINUTE = 60_000;

/// The answer of this minute, which can still be on its way.
let asked: { since: number; usd: Promise<number | null> } | undefined;

/// What one SOL costs in dollars. null: nobody says it now.
export function priceOfSol(now = Date.now()): Promise<number | null> {
  if (!asked || now - asked.since >= MINUTE) asked = { since: now, usd: ask() };
  return asked.usd;
}

async function ask(): Promise<number | null> {
  try {
    const answer = await fetch(SOURCE, { signal: AbortSignal.timeout(PATIENCE) });
    const { data } = (await answer.json()) as { data: { amount: string } };
    const usd = Number(data.amount);
    return usd > 0 && usd < Infinity ? usd : null;
  } catch {
    return null;
  }
}
