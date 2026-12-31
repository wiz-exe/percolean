# percolean-sdk

What a client of percolean needs: addresses, records, one builder for each instruction, the exact result of every action before it
is sent, and all reads. TypeScript as ES modules, for Node (22.18 or later) and the browser. The only dependency is
`@solana/web3.js` 1.99.0. There is no build step: `"percolean-sdk": "file:../sdk"`, and in Next.js
`transpilePackages: ["percolean-sdk"]`.

```ts
import { Connection, PublicKey, actions, explain, openLaunchpad, readDesk, send } from "percolean-sdk";

const rpc = new Connection(network.rpc, "confirmed");
const { at, config } = await openLaunchpad(rpc, new PublicKey(network.pad), new PublicKey(network.core));

const desk = await readDesk(rpc, at, mint, user); // a coin and a user, from one moment
const order = actions.trade(at, desk, { buys: true, quantity, deposit, slippageBps: 200n });
if ("error" in order) return explain(order.error); // refused before anything is sent
order.quote; // what the programs will do, to the last unit

const result = await send(rpc, order.instructions, { payer: user, sign: wallet.signTransaction });
if ("failure" in result) return result.failure.sentence;
await readDesk(rpc, at, mint, user, result.sent.slot); // an answer that knows the trade
```

## Numbers

All are `bigint` and whole. Money is in USDC base units (10^-6 dollars), coins in coin base units (10^-6 coins). The size of a
long or short (`quantity`) is in size units of 0.01 coins (`SU` coin base units), and `CONTRACT` of them make a contract. A price
is money for one contract. `valueOfAll(price)` is what all coins together are worth, `SUPPLY` is their number. Shares are in bps.

Whatever a program could refuse returns `{ error }` instead of a result. `explain(error)` is one plain sentence for it.

## Read (`read.ts`, `events.ts`)

| | |
|---|---|
| `openLaunchpad(rpc, pad, core)` | `{ at, config }`. `at` is an `Addresses`: `of(mint)` has the accounts of a coin, `mint(creator, salt)`, `portfolio(user)`, `tokens(owner, mint)` |
| `listCoins(rpc, at)` | every coin as a `CoinState { coin, market, maker, cash, slot }`, the newest first |
| `walkCoins(rpc, at, config.newest, most)` | the same without `getProgramAccounts`, one request for each coin |
| `readCoins(rpc, at, mints)`, `readNames(rpc, at, mints)` | these coins, and their name, symbol and uri |
| `readDesk(rpc, at, mint, user)` | `{ state, trader, coins }`: the coin, the user, his coins. Every action on a coin takes it |
| `readTrader(rpc, at, user)` | wallet, and portfolio with all its markets: `account` for the math below, `mints` for the coin of each market |
| `readHoldings(rpc, at, user, mints)` | how many of these coins a wallet has |
| `readCoinHistory(rpc, at, mint, page)` | launch, trades, the `extra` of a sale, prices, claims. `readTraderHistory(rpc, at, user, page)`: his longs and shorts |

`page` is `{ limit, before, until }`: go on with `older` of the answer as `before`, or with `newest` as `until`. For raw accounts
there are `decodeCoin`, `decodeMarket` and so on in `layout.ts`, and `eventsIn(transaction, at)` for a transaction.

## Compute (`math.ts`)

| | |
|---|---|
| `priceOf(coin)`, `startPrice(config)`, `valueOfAll(price)`, `sold(coin)`, `leverageOf(coin)` | |
| `quoteBuy(state, amount)`, `quoteSell(state, amount)` | spot: `amount` is USDC for the curve, or coins. A sale brings `paid`: `gross` less `fee` and `extra` |
| `amountFor(coin, budget)`, `largestSale(state)` | the `amount` that costs this budget with its fee, the most coins that the vault can pay for at once |
| `newCoin(at, config, tier)` | a coin before its first trade, to quote the first buy |
| `room(state, buys)` | what the vault can still give: `{ quantity, limit }` with `limit` `"side"`, `"money"` or `"coins"` |
| `largestTrade(state, account, buys, deposit)`, `depositFor(state, account, trade)` | the largest size for a deposit, the least deposit for a size |
| `quoteTrade(state, account, trade)` | `quantity`, `price`, `spread`, `impactBps`, `limit` if the vault gives less than asked for, and `account` and `state` after it |
| `equityOf`, `marginsOf`, `withdrawableOf` of an `account`, `sizeIn(account, marketId)`, `liquidationPrice(account, marketId)`, `gainOf(size, entry, price)` | |
| `tend(state)`, `claimable(state)` | the next price for Core, `waits` if it cannot go on, and the money that moves, the fees that can be claimed |

## Act (`actions.ts`, `transaction.ts`)

Each action returns `{ instructions }` with all steps of SPEC 9: the token account, the portfolio, `tend` and the refresh where
they are needed. What else it returns is in the table.

| | |
|---|---|
| `actions.launch(at, config, { creator, salt, tier, name, symbol, uri, firstBuy })` | `mint`, `quote`. `salt` is 32 random bytes, `firstBuy` is optional |
| `actions.buy(at, desk, { amount, slippageBps })`, `actions.sell(at, desk, { amount, slippageBps })` | `quote`, `least`: what comes out at least |
| `actions.trade(at, desk, { buys, quantity, deposit, slippageBps })` | `quote`, `limit`: the worst price. `deposit` goes from the wallet into the portfolio first |
| `actions.close(at, desk, { quantity, slippageBps })` | the same. Without `quantity` it closes everything |
| `actions.deposit(at, trader, amount)`, `actions.withdraw(at, trader, amount)` | |
| `actions.claimCreator(at, state, trader)`, `actions.claimProtocol(at, state, config.treasury)` | `amount` |

`send(rpc, instructions, { payer, sign, tables, priorityFee, onStep })` simulates, asks the wallet, sends, and waits for the
confirmation. What is refused is simulated once more two slots later, because the price for Core moves with the slots. Below it
are `simulate`, `buildTransaction` (v0 with compute limit, priority fee and lookup tables), `bytesOf` (at most `MOST_BYTES`) and
`unitsFor`. A lookup table with `sharedAddresses(at)` makes a transaction 90 to 150 bytes smaller. `pad.*`, `core.*`,
`createTokens` and `createMetadata` build single instructions.

## Good to know

- The first price comes a slot after the launch. The vault carries longs and shorts with money from spot buys: before them 1035.
- Core's price follows the curve in steps. After a sudden move `impactBps` of a long or short is large, or the answer is 130 for a
  while. In between only a part of `room` fits, however large the deposit is: `largestTrade` knows how much.
- The price can also wait where it is. Then `tend(state).waits` has the reason: `"size"` if the longs would be worth more than 12% of
  the curve's money, until some of them close; `"losers"` if the vault has won and nobody has settled the losers in Core, which a
  keeper does; `"money"` if the vault has too little for the next step. Longs, shorts and `liquidationPrice` go by the price that
  waits.
- A large sale costs `extra` on top of the fee if it takes the curve far below the price at which open longs are paid. It is
  mostly 0. With longs at their limit it is at most about 6%, and more if they are old and have won a lot. `paid` is what arrives.
- With an open position ask for a little less than `withdrawableOf`, because the price moves until the withdrawal runs.
- A user can have positions in eight coins. If more than four of them had no price for days, a withdrawal does not fit into one
  transaction. The keeper prevents it.
- The history costs one request for each transaction. A site with many visitors keeps the events in a database.
- web3.js waits for ever if a node does not answer. Give its `Connection` a `fetch` with a timeout, as `keeper/main.ts` does.

## The keeper

`node keeper/main.ts --network local [--once] [--dry-run] [--priority-fee <micro lamports for a compute unit>]` with the path of a
key file in `KEEPER_KEY`, and another node in `KEEPER_RPC`. What it does, the most urgent first:

- It closes broke positions.
- It takes over positions under the maintenance margin and closes them against the vault, in pieces if the whole does not pay.
- It sends prices. In front of a `tend` it settles the largest losers, so that the price does not have to wait for them. A price that
  waits for something else costs nothing: a `tend` is only sent if it changes something.
- It books the other losses that winners wait for, clears positions that are worth nothing, takes a market in wind-down to its end
  and opens a new one.

Transactions that do not get in each other's way go out together, also the parts of a long list of losers. The log has one line for
each. `keeper/decide.ts` decides all of it from the accounts alone.

The key needs SOL, and USDC for the margin of what it takes over for a moment. It should be used for nothing else. What it earns
is in its trading balance. One key takes over one position at a time, and several keepers can run side by side.

## Tests

`npm test` here and in `keeper/`, `npm run typecheck` here for both. `test/vectors.json` is what the built programs did in
LiteSVM, written by `.venv/Scripts/python.exe tests/vectors.py`. After a change of a program write it again, and the tests name
the first number that differs. `tests/vectors.py 7 other.json` records other random histories, `VECTORS=other.json npm test`
compares them. `test/bank.py` is a small node with both programs for the tests that send transactions.

`wire.ts`, `core.ts` and `transaction.ts` take their shape from `src/next` of
[percolator-cli](https://github.com/aeyakovenko/percolator-cli), Apache License 2.0.
