import { INTERVALS, type Candle, type Interval, type PricePoint } from "../components/types.ts";

/// Candles from prices after trades, oldest first. A candle opens where the one before it closed, and an interval without a
/// trade gets a flat one, so that the time axis is even. `start` is the price at the launch, `until` the present (unix seconds).
/// At most `most` candles, the newest ones.
export function candlesOf(points: readonly PricePoint[], interval: Interval, start: PricePoint, until: number, most = 200): Candle[] {
  const seconds = INTERVALS[interval];
  const slot = (time: number) => Math.floor(time / seconds) * seconds;
  const last = slot(Math.max(until, points.at(-1)?.time ?? 0, start.time));
  const first = Math.max(slot(start.time), last - (most - 1) * seconds);

  const candles: Candle[] = [];
  let price = start.value;
  let next = 0;
  for (; next < points.length && points[next].time < first; next++) price = points[next].value;
  for (let time = first; time <= last; time += seconds) {
    const candle: Candle = { time, open: price, high: price, low: price, close: price, volume: 0 };
    for (; next < points.length && points[next].time < time + seconds; next++) {
      const point = points[next];
      price = point.value;
      candle.high = Math.max(candle.high, price);
      candle.low = Math.min(candle.low, price);
      candle.close = price;
      candle.volume += point.volume;
    }
    candles.push(candle);
  }
  return candles;
}

/// Round numbers for a price axis: about `count` of them between `low` and `high`.
export function ticks(low: number, high: number, count = 4): number[] {
  if (!(high > low)) return [];
  const rough = (high - low) / count;
  const power = 10 ** Math.floor(Math.log10(rough));
  const step = [1, 2, 2.5, 5, 10].map((m) => m * power).find((s) => s >= rough) ?? rough;
  const out: number[] = [];
  for (let n = Math.ceil(low / step); n * step <= high; n++) out.push(Number((n * step).toPrecision(12)));
  return out;
}
