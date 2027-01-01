/**
 * What a client sends for each action (SPEC 9), as a list of instructions with the exact result that it will have.
 *
 * Every function is pure: it computes from what `read.ts` has read, and asks nobody. What the programs would refuse comes back as
 * `{ error }`, with a number or name for `explain`. `slippageBps` is how much worse than the quote the result may be.
 */
import type { PublicKey, TransactionInstruction } from "@solana/web3.js";
import { type Addresses, NOBODY, SOL_MINT } from "./addresses.ts";
import * as core from "./core.ts";
import { max, min, need, refresh, under, withWithdrawal } from "./engine.ts";
import { ACTIVE, type Config, PORTFOLIO_SIZE, TOKEN_ACCOUNT_SIZE } from "./layout.ts";
import * as math from "./math.ts";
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
  quoteSale,
  quoteTrade,
  sizeIn,
  withBack,
  worstPrice,
} from "./math.ts";
import * as pad from "./pad.ts";
import { type RaydiumPool, collectFees } from "./raydium.ts";
import type { Desk, Trader } from "./read.ts";
import { type Names, createMetadata, createTokens, unwrap, wrap } from "./tokens.ts";
import { MOST_BYTES, bytesOf } from "./transaction.ts";

export type Action = {
  readonly instructions: TransactionInstruction[];
  /**
   * Transactions that have to be confirmed one after the other before `instructions` are sent, as `sendAction` does it. Only somebody
   * in many coins has them, if several of these had no price for days: all new prices together do not fit into one transaction.
   */
  readonly first?: readonly TransactionInstruction[][];
};

/** What Token answers if there is not enough in an account. */
export const NOT_ENOUGH = 1;
/** The pad takes no mint whose address is not above the one of SOL: only then SOL is the first token on Raydium. */
const BAD_MINT = 1009;
/** What Core answers if there is no position. */
const NO_POSITION = 125;
/** The programs would pay into the token account at the user's address, whoever owns it by now. */
export const FOREIGN = "ForeignAccount";
export const isForeign = ({ foreign }: Desk | Trader, mint: PublicKey) => foreign.some((one) => one.equals(mint));

/** The result, or the refusal as an exception for the `attempt` around it. */
function sure<T>(result: T | Refused): T {
  if (typeof result === "object" && result !== null && "error" in result) need(false, result.error);
  return result as T;
}

export const less = (n: bigint, slippageBps: bigint) => (n * (BPS - slippageBps)) / BPS;
const hasMarket = (state: CoinState) => !state.coin.market.equals(NOBODY) && !state.coin.maker.equals(NOBODY);

/** What an account of this size must hold on mainnet, in lamports. */
export const rentOf = (size: number) => (BigInt(size) + 128n) * 2_575n;
/** 0.001 SOL stays in the wallet: for the fee of the network, and because an account with less than `rentOf(0)` cannot pay one. */
const FOR_NETWORK = 1_000_000n;

/**
 * Refused if the wallet has not enough for `pays` lamports, for the accounts that are made on the way, or for the network, with the names
 * that Solana has for it. An account for SOL counts too, although it is closed again.
 */
export function afford({ lamports }: Trader, pays: bigint, sizes: readonly number[]): void {
  const rent = sizes.reduce((sum, size) => sum + rentOf(size), 0n);
  need(lamports >= pays, "InsufficientFunds");
  need(lamports >= pays + rent, "InsufficientFundsForRent");
  need(lamports >= pays + rent + FOR_NETWORK, "InsufficientFundsForFee");
}

/** How much can leave the wallet when accounts of these sizes are made. */
export function spendable({ lamports }: Trader, sizes: readonly number[]): bigint {
  return sizes.reduce((left, size) => under(left, rentOf(size)), under(lamports, FOR_NETWORK));
}

/** What a token account adds to these sizes: nothing if it is there already. */
const ifNew = (held: bigint | null) => (held === null ? [TOKEN_ACCOUNT_SIZE] : []);
const sizesToDeposit = ({ wrapped, exists }: Trader) => [...ifNew(wrapped), ...(exists ? [] : [PORTFOLIO_SIZE])];

/** What the wallet can spend at most on coins, with the fee. On Raydium the SOL needs an account of its own for a moment. */
export function mostToBuy({ trader, coins, raydium }: Desk): bigint {
  return spendable(trader, [...ifNew(coins), ...(raydium ? ifNew(trader.wrapped) : [])]);
}
export const mostToDeposit = (trader: Trader) => spendable(trader, sizesToDeposit(trader));

// launch

/** `salt`: as from `freshSalt`, the address of the mint follows from it. `firstBuy`: money for the curve, the fee comes on top. */
export type LaunchOrder = { creator: PublicKey; salt: Uint8Array; tier: number; firstBuy?: bigint } & Names;
export type Launch = Action & { readonly mint: PublicKey; readonly quote: BuyQuote | null };

const canLaunch = (mint: PublicKey) => mint.toBytes()[0]! > SOL_MINT.toBytes()[0]!;

/** 32 random bytes with which the creator can launch. One of 37 is no good. */
export function freshSalt(at: Addresses, creator: PublicKey, random = (bytes: Uint8Array) => crypto.getRandomValues(bytes)): Uint8Array {
  for (;;) {
    const salt = random(new Uint8Array(32));
    if (canLaunch(at.mint(creator, salt))) return salt;
  }
}

/** Mint, name, coin and market in one transaction. Nobody can buy before the creator's own first buy, so it has no slippage. */
export function launch(at: Addresses, config: Config, order: LaunchOrder): Launch | Refused {
  return attempt(() => {
    const { creator, salt, tier, firstBuy = 0n } = order;
    const mint = at.mint(creator, salt);
    need(canLaunch(mint), BAD_MINT);
    const state = newCoin(at, config, tier, { mint, creator });
    const quote = firstBuy > 0n ? sure(quoteBuy(state, firstBuy)) : null;
    const instructions = [
      pad.newMint(at, { creator, salt }),
      createMetadata(at, { creator, mint, name: order.name, symbol: order.symbol, uri: order.uri }),
      pad.launch(at, { creator, mint, tier }),
      pad.open(at, { payer: creator, mint }),
    ];
    if (quote) {
      instructions.push(createTokens(at, { owner: creator, mint }));
      instructions.push(pad.buy(at, { user: creator, mint, coins: at.tokens(creator, mint), amount: firstBuy, least: quote.out }));
    }
    return { instructions, mint, quote };
  });
}

// spot

export type SpotOrder = { readonly amount: bigint; readonly slippageBps: bigint };
/**
 * `move`: the config, if the buy that ends the sale is to take the coin to Raydium in the same transaction. If the network refuses that,
 * for whatever reason, send the buy without it: it can have too many steps if somebody has sent lamports to the new addresses.
 */
export type BuyOrder = SpotOrder & { readonly move?: Config };

/** The pool on Raydium. `payer` pays for two accounts of the coin's mover first, and gets more than that back. */
function moving(at: Addresses, { ammConfig }: Config, mint: PublicKey, payer: PublicKey): TransactionInstruction[] {
  const owner = at.of(mint).mover;
  const made = [SOL_MINT, mint].map((one) => createTokens(at, { owner, mint: one, payer }));
  return [...made, pad.migrate(at, { payer, mint, ammConfig })];
}

/**
 * `amount` is the money for the curve: `amountFor` finds it for a sum with the fee. `least` coins come out, or nothing happens. `moves`:
 * the coin goes to Raydium behind this buy. Then there is no room for a `tend`, and the next one comes from somebody else.
 */
export function buy(at: Addresses, desk: Desk, order: BuyOrder): (Action & { quote: BuyQuote; least: bigint; moves: boolean }) | Refused {
  return attempt(() => {
    const { state, trader } = desk;
    const { user } = trader;
    const mint = state.coin.mint;
    need(!isForeign(desk, mint), FOREIGN);
    const quote = sure(quoteBuy(state, order.amount));
    afford(trader, quote.pays, ifNew(desk.coins));
    const least = less(quote.out, order.slippageBps);
    // the sale can end before this buy comes, and then the rest of `amount` would go into the pool
    const amount = quote.last ? min(order.amount, (quote.used * (BPS + order.slippageBps)) / BPS) : order.amount;
    const instructions = desk.coins === null ? [createTokens(at, { owner: user, mint })] : [];
    instructions.push(pad.buy(at, { user, mint, coins: at.tokens(user, mint), amount, least }));
    const sizes = [...ifNew(desk.coins), TOKEN_ACCOUNT_SIZE, TOKEN_ACCOUNT_SIZE];
    const moves = quote.last && order.move !== undefined && spendable(trader, sizes) >= quote.pays;
    if (moves) instructions.push(...moving(at, order.move, mint, user));
    else if (hasMarket(state)) instructions.push(pad.tend(at, { mint }));
    return { instructions, quote, least, moves };
  });
}

/** The vault's money back out of Core, in front of what it could not pay else. */
const broughtBack = (at: Addresses, { coin: { mint } }: CoinState, tends: readonly boolean[]) => {
  return tends.map((back) => pad.tend(at, { mint, back }));
};

/** `amount` coins. If the vault's money is out as collateral, a `tend` in front brings it back. `least` is what is paid out. */
export function sell(at: Addresses, desk: Desk, order: SpotOrder): (Action & { quote: SellQuote; least: bigint }) | Refused {
  return attempt(() => {
    const { state, trader } = desk;
    const { user } = trader;
    const mint = state.coin.mint;
    need((desk.coins ?? 0n) >= order.amount, NOT_ENOUGH);
    const { quote, tends } = sure(quoteSale(state, order.amount));
    const least = less(quote.paid, order.slippageBps);
    const instructions = broughtBack(at, state, tends);
    instructions.push(pad.sell(at, { user, mint, coins: at.tokens(user, mint), amount: order.amount, least }));
    if (hasMarket(state)) instructions.push(pad.tend(at, { mint }));
    return { instructions, quote, least };
  });
}

// longs and shorts

/**
 * Core takes no price that is older than maxStaleness, days. Such a market of the user gets a new one in the same transaction, or just
 * before it. It is the same as before if nobody has traded the coin since, and so the quote assumes it.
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

/** The `tends` in the same transaction, or in front of it if that is too large. It has to fit without a lookup table. */
function behind(user: PublicKey, tends: TransactionInstruction[], instructions: TransactionInstruction[]): Action {
  const fits = (some: TransactionInstruction[]) => bytesOf(some, user) <= MOST_BYTES;
  const all = [...tends, ...instructions];
  if (fits(all)) return { instructions: all };
  const first: TransactionInstruction[][] = [];
  for (const one of tends) {
    const last = first.at(-1);
    if (last && fits([...last, one])) last.push(one);
    else first.push([one]);
  }
  return { first, instructions };
}

function payIn(at: Addresses, trader: Trader, amount: bigint): TransactionInstruction[] {
  const { user, wrapped, exists } = trader;
  need(!isForeign(trader, SOL_MINT), FOREIGN);
  afford(trader, amount, sizesToDeposit(trader));
  const pay = core.deposit(at, { portfolio: at.portfolio(user), signer: user, from: at.tokens(user, SOL_MINT), amount });
  const instructions = [...wrap(at, { user, wrapped, amount }), pay, ...unwrap(at, { user, wrapped, amount: 0n })];
  return exists ? instructions : [pad.openPortfolio(at, { user }), ...instructions];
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
    instructions.push(pad.tend(at, { mint }));
    if (account.portfolio.positions.some((p) => p.marketId !== marketId)) {
      instructions.push(core.refresh(at, { portfolio: at.portfolio(user), markets: core.marketsOf([account.portfolio]) }));
    }
    instructions.push(core.trade(at, { user, mint, order: { buys, reduce, limit, quantity: quote.quantity }, markets }));
    return { ...behind(user, tends, instructions), quote, limit };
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

/**
 * Pays free money back into the wallet: at most `withdrawableOf(trader.account)`. If there is no token account for SOL, the wallet has to
 * have the rent of one for a moment.
 */
export function withdraw(at: Addresses, trader: Trader, amount: bigint): Action | Refused {
  return attempt(() => {
    const { user, wrapped } = trader;
    need(!isForeign(trader, SOL_MINT), FOREIGN);
    need(wrapped !== null || trader.lamports >= rentOf(TOKEN_ACCOUNT_SIZE), "InsufficientFundsForRent");
    const { account, tends } = awake(at, trader);
    withWithdrawal(refresh(account.portfolio, account.markets).portfolio, amount);
    const portfolio = at.portfolio(user);
    const markets = core.marketsOf([account.portfolio]);
    const instructions = wrap(at, { user, wrapped, amount: 0n });
    if (markets.length > 0) instructions.push(core.refresh(at, { portfolio, markets }));
    instructions.push(core.withdraw(at, { portfolio, owner: user, to: at.tokens(user, SOL_MINT), amount, markets }));
    instructions.push(...unwrap(at, { user, wrapped, amount }));
    return behind(user, tends, instructions);
  });
}

// fees

export type Claim = Action & { readonly amount: bigint };

/**
 * What waits on Raydium comes into the vault: first Raydium pays the coin's mover, then the pad takes it from him. The first time `payer`
 * pays for the mover's token account.
 */
function collected(at: Addresses, before: CoinState, pool: RaydiumPool | null, payer: PublicKey): Action & { state: CoinState } {
  const amount = pool ? pool.creatorFees + pool.collected : 0n;
  if (!pool || amount === 0n) return { state: before, instructions: [] };
  const { mint, ammConfig } = pool;
  const paid = pool.creatorFees > 0n ? [collectFees(at, { payer, mint, ammConfig })] : [];
  return { state: sure(math.collect(before, amount)), instructions: [...paid, pad.collect(at, { mint })] };
}

/** Everything that the creator or the protocol can get now, in one transaction that `payer` signs. */
function claim(
  at: Addresses,
  before: CoinState,
  who: "creator" | "protocol",
  raydium: RaydiumPool | null,
  payer: PublicKey,
  pay: TransactionInstruction,
): Claim | Refused {
  return attempt(() => {
    const { state, instructions } = collected(at, before, raydium, payer);
    const owed = who === "creator" ? state.coin.creatorOwed : state.coin.protocolOwed;
    const now = claimable(state)[who];
    // the money can be out as collateral
    const brought = now < owed && hasMarket(state) ? sure(bringBack(state)) : null;
    const then = brought ? claimable(brought.state)[who] : now;
    const tends = brought && then > now ? broughtBack(at, state, brought.tends) : [];
    need(then > 0n || now > 0n, 1007);
    return { instructions: [...instructions, ...tends, pay], amount: max(now, then) };
  });
}

/**
 * The creator's share of all fees, into his wallet. Those that wait on Raydium come with it if his part of them is more than the rent of
 * the mover's token account, which he may have to pay, and if he has the SOL for it. It can be less than what he is owed while the vault's
 * money is needed.
 */
export function claimCreator(at: Addresses, state: CoinState, trader: Trader, raydium: RaydiumPool | null): Claim | Refused {
  const { creator, mint, feeCreatorBps } = state.coin;
  if (!creator.equals(trader.user)) return { error: 1005 };
  const part = raydium ? ((raydium.creatorFees + raydium.collected) * feeCreatorBps) / BPS : 0n;
  const pool = part > rentOf(TOKEN_ACCOUNT_SIZE) && spendable(trader, [TOKEN_ACCOUNT_SIZE]) > 0n ? raydium : null;
  return claim(at, state, "creator", pool, creator, pad.claimCreator(at, { creator, mint }));
}

/** The protocol's share, into the treasury of the config. Anybody may send it. */
export function claimProtocol(
  at: Addresses,
  state: CoinState,
  { treasury }: Config,
  raydium: RaydiumPool | null,
  payer: PublicKey,
): Claim | Refused {
  return claim(at, state, "protocol", raydium, payer, pad.claimProtocol(at, { mint: state.coin.mint, treasury }));
}

// the way to Raydium

/** After the sale: the pool on Raydium. Anybody may send it, and the vault pays him 0.01 SOL more than it costs. */
export function migrate(at: Addresses, config: Config, state: CoinState, payer: PublicKey): Action | Refused {
  return attempt(() => {
    const { tends } = sure(withBack(state, (now) => math.migrate(at, now)));
    return { instructions: [...broughtBack(at, state, tends), ...moving(at, config, state.coin.mint, payer)] };
  });
}

/** If Raydium takes no pool for a week: a part of what waits for it goes into the coin's own pool. Anybody may send it. */
export function keep(at: Addresses, state: CoinState): Action | Refused {
  return attempt(() => {
    sure(math.keep(state));
    return { instructions: [pad.keep(at, { mint: state.coin.mint })] };
  });
}
