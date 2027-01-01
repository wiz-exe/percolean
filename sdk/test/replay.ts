/** Applies instructions to a bank with the functions of the SDK, as the programs would do it. */
import assert from "node:assert/strict";
import * as engine from "../src/engine.ts";
import * as sdk from "../src/index.ts";
import { type Bank, at } from "./vectors.ts";

function ok<T extends object>(result: T | sdk.Refused): T {
  if ("error" in result) throw new engine.Refusal(result.error);
  return result;
}

const coinOf = (mint: sdk.PublicKey) => at.of(mint).coin.toBase58();

export type Program = "pad" | "core";

/** What the SDK does not compute: the set-up of accounts, roles, the start of a wind-down, and closing a portfolio. */
const NOT_COMPUTED: Record<Program, readonly number[]> = { pad: [0, 1, 3, 4, 5, 12, 13], core: [14, 19, 27] };
export const isComputed = (program: Program, op: number) => !NOT_COMPUTED[program].includes(op);

/** What a pool on Raydium costs the coin: Raydium's price, the rent of six accounts, and 0.01 SOL for the one who sends it. */
const POOL_COST = 150_000_000n + (5_929n + 128n) * 2_575n + 10_000_000n;

/** An order, and the coin and the user in front of it. */
type Ordered = { order: sdk.Trade; coin: sdk.CoinState; user: sdk.Account };

export class Replay {
  bank: Bank;
  events: bigint[][] = [];
  /** Every order for a long or a short, and those of them that were filled. */
  readonly orders: Ordered[] = [];
  readonly fills: (Ordered & { quote: sdk.TradeQuote })[] = [];
  /** What each `tend` did, and the coin in front of it. */
  readonly tends: (sdk.Tended & { before: sdk.CoinState; asksBack: boolean })[] = [];
  /** The address of each portfolio in `bank.folios`. */
  readonly #folios: readonly string[];

  constructor(folios: readonly string[], before: Bank) {
    this.#folios = folios;
    this.bank = before;
  }

  #setCoin(n: number, coin: sdk.CoinState): void {
    this.bank = { ...this.bank, coins: this.bank.coins.with(n, coin) };
  }

  #markets(): engine.Markets {
    return new Map(this.bank.coins.flatMap((c) => (c.market ? [[c.market.marketId, c.market]] : [])));
  }

  #setMarkets(markets: engine.Markets): void {
    const coins = this.bank.coins.map((c) => ({ ...c, market: c.market && (markets.get(c.market.marketId) ?? c.market) }));
    this.bank = { ...this.bank, coins };
  }

  /** A portfolio is that of a user or of the vault of a coin. */
  #folio(address: string): sdk.Portfolio {
    const user = this.#folios.indexOf(address);
    const found = user < 0 ? this.bank.coins.find((c) => c.coin.maker.toBase58() === address)?.maker : this.bank.folios[user];
    assert.ok(found, address);
    return found;
  }

  /** The coin whose market this is. */
  #ofMarket(address: string): number {
    return this.bank.coins.findIndex((c) => c.coin.market.toBase58() === address);
  }

  #setFolio(address: string, portfolio: sdk.Portfolio): void {
    const user = this.#folios.indexOf(address);
    const coin = this.bank.coins.findIndex((c) => c.coin.maker.toBase58() === address);
    if (user < 0) this.#setCoin(coin, { ...this.bank.coins[coin]!, maker: portfolio });
    else this.bank = { ...this.bank, folios: this.bank.folios.with(user, portfolio) };
  }

  /** One instruction. What the program would refuse is thrown as a `Refusal`. */
  run(program: Program, data: Uint8Array, keys: readonly string[]): void {
    const key = (n: number) => keys[n]!;
    const u64 = (offset: number) => new DataView(data.buffer, data.byteOffset).getBigUint64(offset, true);
    const coinAt = (n: number) => this.bank.coins.findIndex((c) => coinOf(c.coin.mint) === key(n));
    const name = `${program} ${data[0]}`;
    switch (name) {
      case "pad 6": {
        const n = coinAt(1);
        const buy = ok(sdk.quoteBuy(this.bank.coins[n]!, u64(1), u64(9)));
        this.#setCoin(n, buy.state);
        this.events.push([buy.last ? 104n : 102n, buy.used, buy.out, buy.state.coin.x, buy.state.coin.y]);
        if (buy.kept > 0n) this.events.push([112n, 0n, buy.kept, 0n, 0n]);
        break;
      }
      case "pad 7": {
        const n = coinAt(1);
        const sell = ok(sdk.quoteSell(this.bank.coins[n]!, u64(1), u64(9)));
        this.#setCoin(n, sell.state);
        this.events.push([103n, sell.gross, u64(1), sell.state.coin.x, sell.state.coin.y]);
        if (sell.extra > 0n) this.events.push([112n, sell.extra, 0n, 0n, 0n]);
        break;
      }
      case "pad 8": {
        const n = coinAt(0);
        const before = this.bank.coins[n]!;
        const asksBack = data[1] === 1;
        const done = ok(sdk.tend(before, asksBack));
        const { state, price } = done;
        this.tends.push({ ...done, before, asksBack });
        this.#setCoin(n, state);
        if (price) this.events.push([109n, price.next, price.exact, state.coin.x, state.coin.y]);
        break;
      }
      case "pad 9":
        this.#setFolio(key(1), sdk.emptyPortfolio(at.dex, new sdk.PublicKey(key(0))));
        break;
      case "pad 10":
      case "pad 11": {
        const creator = data[0] === 10;
        const n = coinAt(1);
        const before = this.bank.coins[n]!;
        const after = ok(sdk.claim(before, creator ? "creator" : "protocol"));
        this.#setCoin(n, after);
        this.events.push([creator ? 110n : 111n, before.cash - after.cash, 0n, 0n, 0n]);
        break;
      }
      case "pad 14": {
        const n = coinAt(1);
        const before = this.bank.coins[n]!;
        this.#setCoin(n, ok(sdk.migrate(at, before)));
        this.events.push([113n, before.coin.aside - POOL_COST, before.coin.out, POOL_COST, 0n]);
        break;
      }
      case "pad 15": {
        const n = coinAt(0);
        const before = this.bank.coins[n]!;
        const amount = this.bank.waits[n]!;
        const after = ok(sdk.collect(before, amount));
        this.#setCoin(n, after);
        this.bank = { ...this.bank, waits: this.bank.waits.with(n, 0n) };
        this.events.push([114n, amount, after.coin.creatorOwed - before.coin.creatorOwed, 0n, 0n]);
        break;
      }
      case "pad 16": {
        const n = coinAt(0);
        const { coin: old } = this.bank.coins[n]!;
        const after = ok(sdk.keep(this.bank.coins[n]!));
        this.#setCoin(n, after);
        const { x, y, aside, out } = after.coin;
        this.events.push([115n, old.aside - aside, old.out - out, x, y]);
        break;
      }
      case "core 6":
        this.#setFolio(key(1), engine.withDeposit(this.#folio(key(1)), u64(1)));
        break;
      case "core 7":
        this.#setFolio(key(1), engine.withWithdrawal(this.#folio(key(1)), u64(1)));
        break;
      case "core 10":
      case "core 12": {
        const folio = this.#folio(key(1));
        const markets = this.#markets();
        const after = data[0] === 10 ? engine.refresh(folio, markets) : engine.liquidate(folio, markets, this.bank.slot);
        this.#setMarkets(after.markets);
        this.#setFolio(key(1), after.portfolio);
        break;
      }
      case "core 13": {
        const { market } = this.bank.coins[this.#ofMarket(key(0))]!;
        const after = engine.clearDeadLeg(this.#folio(key(1)), market!);
        this.#setMarkets(new Map([[market!.marketId, after.market]]));
        this.#setFolio(key(1), after.portfolio);
        break;
      }
      case "core 15": {
        const line = keys.slice(4).findIndex((_, n) => u64(1 + 8 * n) > 0n);
        const { marketId } = this.bank.coins[this.#ofMarket(key(4 + line))]!.market!;
        const order = { marketId, asked: u64(1 + 8 * line), slot: this.bank.slot };
        const after = engine.takeover(this.#folio(key(1)), this.#folio(key(2)), this.#markets(), order);
        this.#setMarkets(after.markets);
        this.#setFolio(key(1), after.loser);
        this.#setFolio(key(2), after.taker);
        break;
      }
      case "core 16": {
        const n = this.#ofMarket(key(0));
        const coin = this.bank.coins[n]!;
        this.#setCoin(n, { ...coin, market: engine.resolveMarket(coin.market!, this.bank.slot) });
        break;
      }
      case "core 17": {
        const { market } = this.bank.coins[this.#ofMarket(key(0))]!;
        const after = engine.claimResolved(this.#folio(key(1)), market!, data[1]!);
        this.#setMarkets(new Map([[market!.marketId, after.market]]));
        this.#setFolio(key(1), after.portfolio);
        break;
      }
      case "core 23": {
        const n = coinAt(5);
        const line = keys.slice(7).findIndex((_, k) => u64(1 + 18 * k + 2) > 0n);
        const [reduce, buys] = [data[1 + 18 * line] === 1, data[2 + 18 * line] === 1];
        const order = { reduce, buys, quantity: u64(3 + 18 * line), limit: u64(11 + 18 * line) };
        const ordered = { order, coin: this.bank.coins[n]!, user: { portfolio: this.#folio(key(1)), markets: this.#markets() } };
        this.orders.push(ordered);
        const quote = ok(sdk.quoteFill(ordered.coin, ordered.user, order));
        this.fills.push({ ...ordered, quote });
        this.#setCoin(n, quote.state);
        this.#setFolio(key(1), quote.account.portfolio);
        const { x, y } = quote.state.coin;
        this.events.push([105n + (buys ? 0n : 1n) + (reduce ? 2n : 0n), quote.quantity, quote.price, x, y]);
        break;
      }
      case "core 26": {
        const n = this.#ofMarket(key(0));
        const { status, totalPosPnl, realizedPool, crossMarginBuffer, bankruptcyBuffer, rewardAccrued } = this.bank.coins[n]!.market!;
        engine.need(status === sdk.RESOLVED, 101);
        engine.need(totalPosPnl + realizedPool + crossMarginBuffer + bankruptcyBuffer + rewardAccrued === 0n, 119);
        this.#setCoin(n, { ...this.bank.coins[n]!, market: null });
        break;
      }
      default:
        assert.fail(`${name} is not computed`);
    }
  }
}
