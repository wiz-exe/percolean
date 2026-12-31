/**
 * What a client sends for each action (SPEC 9), as a list of instructions with the exact result that it will have.
 *
 * Every function is pure: it computes from what `read.ts` has read, and asks nobody. What the programs would refuse comes back as
 * `{ error }`, with a number or name for `explain`. `slippageBps` is how much worse than the quote the result may be.
 */
import type { PublicKey, TransactionInstruction } from "@solana/web3.js";
import { type Addresses, NOBODY } from "./addresses.ts";
import * as core from "./core.ts";
import { need, refresh, withWithdrawal } from "./engine.ts";
import { ACTIVE, type Config } from "./layout.ts";
import {
  type Account,
  BPS,
  type BuyQuote,
  type CoinState,
  type Refused,
  type SellQuote,
  type Trade,
  type TradeQuote,
  attempt,
  bringBack,
  claimable,
  isYoung,
  newCoin,
  quoteBuy,
  quoteSell,
  quoteTrade,
  sizeIn,
  worstPrice,
} from "./math.ts";
import * as pad from "./pad.ts";
import type { Desk, Trader } from "./read.ts";
import { type Names, createMetadata, createTokens } from "./tokens.ts";

export type Action = { readonly instructions: TransactionInstruction[] };

/** What Token answers if there is not enough in an account. */
const NOT_ENOUGH = 1;
/** What Core answers if there is no position. */
const NO_POSITION = 125;

/** The result, or the refusal as an exception for the `attempt` around it. */
function sure<T>(result: T | Refused): T {
  if (typeof result === "object" && result !== null && "error" in result) need(false, result.error);
  return result as T;
}

const less = (n: bigint, slippageBps: bigint) => (n * (BPS - slippageBps)) / BPS;
const hasMarket = (state: CoinState) => !state.coin.market.equals(NOBODY) && !state.coin.maker.equals(NOBODY);

// launch

/** `salt`: 32 random bytes, from which the address of the mint follows. `firstBuy`: money for the curve, the fee comes on top. */
export type LaunchOrder = { creator: PublicKey; salt: Uint8Array; tier: number; firstBuy?: bigint } & Names;
export type Launch = Action & { readonly mint: PublicKey; readonly quote: BuyQuote | null };

/** Mint, name, coin and market in one transaction. Nobody can buy before the creator's own first buy, so it has no slippage. */
export function launch(at: Addresses, config: Config, order: LaunchOrder): Launch | Refused {
  return attempt(() => {
    const { creator, salt, tier, firstBuy = 0n } = order;
    const mint = at.mint(creator, salt);
    const state = newCoin(at, config, tier, { mint, creator });
    const quote = firstBuy > 0n ? sure(quoteBuy(state, firstBuy)) : null;
    const instructions = [
      pad.newMint(at, { creator, salt }),
      createMetadata(at, { creator, mint, name: order.name, symbol: order.symbol, uri: order.uri }),
      pad.launch(at, { creator, mint, tier }),
      pad.open(at, { payer: creator, mint }),
    ];
    if (quote) {
      const [usdc, coins] = [at.tokens(creator, at.quoteMint), at.tokens(creator, mint)];
      instructions.push(createTokens(at, { owner: creator, mint }));
      instructions.push(pad.buy(at, { user: creator, mint, usdc, coins, amount: firstBuy, least: quote.out }));
    }
    return { instructions, mint, quote };
  });
}

// spot

export type SpotOrder = { readonly amount: bigint; readonly slippageBps: bigint };

/** `amount` is the money for the curve: `amountFor` finds it for a sum with the fee. `least` coins come out, or nothing happens. */
export function buy(at: Addresses, desk: Desk, order: SpotOrder): (Action & { quote: BuyQuote; least: bigint }) | Refused {
  return attempt(() => {
    const { state, trader } = desk;
    const { user, usdc } = trader;
    const mint = state.coin.mint;
    const quote = sure(quoteBuy(state, order.amount));
    need((usdc ?? 0n) >= quote.pays, NOT_ENOUGH);
    const least = less(quote.out, order.slippageBps);
    const accounts = { usdc: at.tokens(user, at.quoteMint), coins: at.tokens(user, mint) };
    const instructions = desk.coins === null ? [createTokens(at, { owner: user, mint })] : [];
    instructions.push(pad.buy(at, { user, mint, ...accounts, amount: order.amount, least }));
    if (hasMarket(state)) instructions.push(pad.tend(at, { mint }));
    return { instructions, quote, least };
  });
}

/** The vault's money back out of Core, in front of what it could not pay else. */
function broughtBack(at: Addresses, before: CoinState): Action & { state: CoinState } {
  const { state, tends } = sure(bringBack(before));
  return { state, instructions: tends.map((back) => pad.tend(at, { mint: state.coin.mint, back })) };
}

/** `amount` coins. If the vault's money is out as collateral, a `tend` in front brings it back. `least` is what is paid out. */
export function sell(at: Addresses, desk: Desk, order: SpotOrder): (Action & { quote: SellQuote; least: bigint }) | Refused {
  return attempt(() => {
    const { state, trader } = desk;
    const { user, usdc } = trader;
    const mint = state.coin.mint;
    need((desk.coins ?? 0n) >= order.amount, NOT_ENOUGH);
    const instructions = usdc === null ? [createTokens(at, { owner: user, mint: at.quoteMint })] : [];
    let quote = quoteSell(state, order.amount);
    if ("error" in quote && hasMarket(state)) {
      const brought = broughtBack(at, state);
      quote = quoteSell(brought.state, order.amount);
      instructions.push(...brought.instructions);
    }
    const sold = sure(quote);
    const least = less(sold.paid, order.slippageBps);
    const accounts = { usdc: at.tokens(user, at.quoteMint), coins: at.tokens(user, mint) };
    instructions.push(pad.sell(at, { user, mint, ...accounts, amount: order.amount, least }));
    if (hasMarket(state)) instructions.push(pad.tend(at, { mint }));
    return { instructions, quote: sold, least };
  });
}

// longs and shorts

/**
 * Core takes no price that is older than maxStaleness, days. Such a market of the user gets a new one in the same transaction. It
 * is the same as before if nobody has traded the coin since, and so the quote assumes it.
 */
function awake(at: Addresses, trader: Trader, traded?: bigint): { account: Account; tends: TransactionInstruction[] } {
  const markets = new Map(trader.account.markets);
  const tends: TransactionInstruction[] = [];
  for (const m of trader.account.markets.values()) {
    if (m.status !== ACTIVE || m.marketId === traded || isYoung(m, trader.slot)) continue;
    markets.set(m.marketId, { ...m, lastOracleSlot: trader.slot });
    tends.push(pad.tend(at, { mint: trader.mints.get(m.marketId)! }));
  }
  return { account: { portfolio: trader.account.portfolio, markets }, tends };
}

function payIn(at: Addresses, trader: Trader, amount: bigint): TransactionInstruction[] {
  const { user, usdc, exists } = trader;
  need((usdc ?? 0n) >= amount, NOT_ENOUGH);
  const pay = core.deposit(at, { portfolio: at.portfolio(user), signer: user, from: at.tokens(user, at.quoteMint), amount });
  return exists ? [pay] : [pad.openPortfolio(at, { user }), pay];
}

export type TradeOrder = Omit<Trade, "limit"> & { readonly slippageBps: bigint };

/**
 * A long, a short, or with `reduce` the close of one. `deposit` goes from the wallet into the portfolio first. The vault may fill
 * less than `quantity`: `quote.quantity` is what it fills, and what is ordered. `limit` is the worst price.
 */
export function trade(at: Addresses, desk: Desk, order: TradeOrder): (Action & { quote: TradeQuote; limit: bigint }) | Refused {
  return attempt(() => {
    const { state, trader } = desk;
    const { user } = trader;
    const { market, marketId, mint } = state.coin;
    const { buys, reduce = false, deposit = 0n } = order;
    const { account, tends } = awake(at, trader, marketId);
    const quote = sure(quoteTrade(state, account, order));
    const limit = worstPrice(quote.price, buys, order.slippageBps);
    const markets = core.marketsOf([account.portfolio], { marketId, market });
    const instructions = deposit > 0n ? payIn(at, trader, deposit) : [];
    instructions.push(...tends, pad.tend(at, { mint }));
    if (account.portfolio.positions.some((p) => p.marketId !== marketId)) {
      instructions.push(core.refresh(at, { portfolio: at.portfolio(user), markets: core.marketsOf([account.portfolio]) }));
    }
    instructions.push(core.trade(at, { user, mint, order: { buys, reduce, limit, quantity: quote.quantity }, markets }));
    return { instructions, quote, limit };
  });
}

/** Closes `quantity` size units of the user's position in this coin, or all of it. The money stays in the portfolio. */
export function close(at: Addresses, desk: Desk, order: { quantity?: bigint; slippageBps: bigint }): ReturnType<typeof trade> {
  const size = sizeIn(desk.trader.account, desk.state.coin.marketId);
  if (size === 0n) return { error: NO_POSITION };
  const { quantity = size > 0n ? size : -size, slippageBps } = order;
  return trade(at, desk, { buys: size < 0n, reduce: true, quantity, slippageBps });
}

// money

export function deposit(at: Addresses, trader: Trader, amount: bigint): Action | Refused {
  return attempt(() => ({ instructions: payIn(at, trader, amount) }));
}

/** Pays free money back into the wallet: at most `withdrawableOf(trader.account)`. */
export function withdraw(at: Addresses, trader: Trader, amount: bigint): Action | Refused {
  return attempt(() => {
    const { user, usdc } = trader;
    const { account, tends } = awake(at, trader);
    withWithdrawal(refresh(account.portfolio, account.markets).portfolio, amount);
    const portfolio = at.portfolio(user);
    const markets = core.marketsOf([account.portfolio]);
    const to = at.tokens(user, at.quoteMint);
    const instructions = usdc === null ? [createTokens(at, { owner: user, mint: at.quoteMint })] : [];
    if (markets.length > 0) instructions.push(...tends, core.refresh(at, { portfolio, markets }));
    instructions.push(core.withdraw(at, { portfolio, owner: user, to, amount, markets }));
    return { instructions };
  });
}

// fees

export type Claim = Action & { readonly amount: bigint };

function claim(at: Addresses, state: CoinState, who: "creator" | "protocol", pay: TransactionInstruction): Claim | Refused {
  return attempt(() => {
    const owed = who === "creator" ? state.coin.creatorOwed : state.coin.protocolOwed;
    const now = claimable(state)[who];
    // the money can be out as collateral
    const brought = now < owed && hasMarket(state) ? broughtBack(at, state) : null;
    const then = brought ? claimable(brought.state)[who] : now;
    const helps = brought !== null && then > now;
    need(helps || now > 0n, 1007);
    return helps ? { instructions: [...brought.instructions, pay], amount: then } : { instructions: [pay], amount: now };
  });
}

/** The creator's share of all fees, into his wallet. It can be less than what he is owed while the vault's money is needed. */
export function claimCreator(at: Addresses, state: CoinState, trader: Trader): Claim | Refused {
  const { user, usdc } = trader;
  const { creator, mint } = state.coin;
  if (!creator.equals(user)) return { error: 1005 };
  const claimed = claim(at, state, "creator", pad.claimCreator(at, { creator, mint, to: at.tokens(user, at.quoteMint) }));
  if (usdc === null && !("error" in claimed)) claimed.instructions.unshift(createTokens(at, { owner: user, mint: at.quoteMint }));
  return claimed;
}

/** The protocol's share, into the treasury of the config. Anybody may send it. */
export function claimProtocol(at: Addresses, state: CoinState, treasury: PublicKey): Claim | Refused {
  return claim(at, state, "protocol", pad.claimProtocol(at, { mint: state.coin.mint, treasury }));
}
