# percolean-sdk

What a client of percolean needs: addresses, records, one builder for each instruction, the exact result of every action before it
is sent, and all reads. TypeScript as ES modules, for Node (22.18 or later) and the browser. The only dependency is
`@solana/web3.js` 1.99.0. There is no build step: `"percolean-sdk": "file:../sdk"`, and in Next.js
`transpilePackages: ["percolean-sdk"]`.

```ts
import { Connection, PublicKey, actions, explain, openLaunchpad, readDesk, sendAction } from "percolean-sdk";

const rpc = new Connection(network.rpc, "confirmed"); // network: a file of networks/
const { at, config } = await openLaunchpad(rpc, new PublicKey(network.pad), new PublicKey(network.core));

const desk = await readDesk(rpc, at, mint, user); // a coin and a user, from one moment
const order = actions.trade(at, desk, { buys: true, quantity, deposit, slippageBps: 200n });
if ("error" in order) return explain(order.error); // refused before anything is sent
order.quote; // what the programs will do, to the last unit

const result = await sendAction(rpc, order, { payer: user, sign: wallet.signTransaction });
if ("failure" in result) return result.failure.sentence;
await readDesk(rpc, at, mint, user, result.sent.slot); // an answer that knows the trade
```

## Numbers

Amounts, sizes, prices and shares are `bigint` and whole. Money is in lamports (10^-9 SOL), coins in coin base units (10^-6
coins). The size of a long or short (`quantity`) is in size units of 0.01 coins (`SU` coin base units), and `CONTRACT` of them make a
contract. A price is money for one contract. `valueOfAll(price)` is what all coins together are worth, `SUPPLY` is their number. Shares are
in bps.

A wallet holds plain SOL, and the pad takes and pays plain SOL. Core and Raydium count with SOL as a token (`SOL_MINT`). The actions wrap
and unwrap it inside of the transaction, and a token account for SOL that the wallet has already keeps what was in it.

Whatever a program could refuse returns `{ error }` instead of a result. So does a payment into a token account that belongs to
somebody else by now, and an action for which the wallet has too little SOL. `explain(error)` is one plain sentence for it.

## Read (`read.ts`, `events.ts`)

| | |
|---|---|
| `openLaunchpad(rpc, pad, core)` | `{ at, config }`. `at` is an `Addresses`: `of(mint)` has the accounts of a coin, `mint(creator, salt)`, `portfolio(user)`, `tokens(owner, mint)` |
| `listCoins(rpc, at)` | every coin as a `CoinState { coin, market, maker, cash, slot }`, the newest first |
| `walkCoins(rpc, at, config.newest, most)` | the same without `getProgramAccounts`, one request for each coin |
| `readCoins(rpc, at, mints)`, `readNames(rpc, at, mints)` | these coins, and their name, symbol, uri, and whether somebody can still change them (`mutable`) |
| `readDesk(rpc, at, mint, user)` | `{ state, trader, coins, foreign, raydium }`: the coin, the user, his coins, the coin's pool on Raydium or null. Every action on a coin takes it. `foreign`: the mints whose token account belongs to somebody else by now, and no action pays into these |
| `readTrader(rpc, at, user)` | wallet, and portfolio with all its markets: `lamports`, `account` for the math below, `mints` for the coin of each market |
| `readRaydium(rpc, at, mints)` | the pools of these coins on Raydium: what is in them, their fees, and `creatorFees` and `collected`, which wait for the vault. null before the move |
| `readHoldings(rpc, at, user, mints)` | how many of these coins a wallet has: null without a token account, 0 if the account belongs to somebody else by now |
| `readCoinHistory(rpc, at, mint, page)` | launch, trades, the `extra` of a sale, prices, claims, the move to Raydium and the fees from there. `readTraderHistory(rpc, at, user, page)`: his longs and shorts |

`page` is `{ limit, before, until }`: go on with `older` of the answer as `before`, or with `newest` as `until`. `cut` counts the
transactions whose log the node has cut off or does not have: what happened in them can be missing. For raw accounts there are
`decodeCoin`, `decodeMarket` and so on in `layout.ts`, and `eventsIn(transaction, at)` for a transaction.

## Compute (`math.ts`)

| | |
|---|---|
| `priceOf(coin)`, `startPrice(config)`, `valueOfAll(price)` | the price on the curve or in the pool, the first price of every coin, what all coins are worth at a price |
| `sold(coin)`, `leverageOf(coin)` | how much of the sale is sold, the highest leverage as a number: 2, 3 or 5 |
| `exitPrice(coin)`, `isTooFar(coin, buys)` | where the price for longs and shorts goes, and whether it is too far from there for a new long or short |
| `quoteBuy(state, amount)`, `quoteSell(state, amount)` | spot in the coin's own pool: `amount` is SOL for the curve, or coins. A buy brings `out`, and `kept` stays with the vault. `last`: it ends the sale. A sale brings `paid`: `gross` less `fee` and `extra` |
| `quoteSale(state, amount)` | `{ quote, tends }`: a sale for which the vault's money may have to come back first |
| `venues.buyAt(state, raydium, budget)`, `venues.sellAt(state, raydium, coins)` | the same where it gives more, and the `venue`: `"curve"` or `"raydium"`. For a wallet `raydium` is `venues.poolFor(desk, buys)`: null if it can only trade in the coin's own pool |
| `amountFor(coin, budget)`, `largestSale(state)` | the `amount` that costs this budget with its fee, the most coins that the vault can pay for at once |
| `newCoin(at, config, tier)` | a coin before its first trade, to quote the first buy |
| `room(state, buys)` | what the vault can still give: `{ quantity, limit }`. `limit` is what stops it: the limit of that `"side"`, its `"money"` in Core, the `"coins"`, or the `"other"` side |
| `largestTrade(state, account, buys, deposit)`, `depositFor(state, account, trade)` | the largest size for a deposit, where `limit` can also be `"margin"`, and the least deposit for a size |
| `quoteTrade(state, account, trade)` | `quantity`, `price` with the `spread`, `loss`: what the account is worth less right after it, `impactBps` on the curve, `limit` if the vault gives less than asked for, and `account` and `state` after it |
| `equityOf`, `marginsOf`, `withdrawableOf` of an `account` | all money and gains in it, the `initial` and `maintenance` margin of all positions, what can leave it |
| `sizeIn(account, marketId)`, `liquidationPrice(account, marketId)`, `gainOf(size, entry, price)` | a position, below 0 for a short, the first price at which anybody may take it over, or null, and what it has gained since `entry` |
| `tend(state)`, `claimable(state)` | the next price for Core, `waits` if it cannot go on, and the money that moves, the fees that can be claimed |
| `migrate(at, state)`, `collect(state, amount)`, `keep(state)` | the coin after its move, after fees from Raydium, and after a part of what waits has gone into its own pool |

## Act (`actions.ts`, `transaction.ts`)

Each action returns `{ instructions }` with all steps of SPEC 9: the token account, the portfolio, `tend` and the refresh where
they are needed. `first` is there as well if something has to be confirmed before them. What else it returns is in the table.

| | |
|---|---|
| `actions.launch(at, config, { creator, salt, tier, name, symbol, uri, firstBuy })` | `mint`, `quote`. `salt` is from `actions.freshSalt(at, creator)`, `tier` 0, 1 or 2 for 2x, 3x or 5x, `firstBuy` is optional |
| `venues.bestBuy(at, desk, { budget, slippageBps, move })`, `venues.bestSell(at, desk, { amount, slippageBps })` | `venue`, `pays` and `out`, or `paid`, and `least`: what comes out at least. `move: config` is for the buy that ends the sale: if `moves` is true, it takes the coin to Raydium as well |
| `actions.buy(at, desk, { amount, slippageBps, move })`, `actions.sell(at, desk, { amount, slippageBps })` | the same in the coin's own pool, with `quote` |
| `actions.trade(at, desk, { buys, quantity, deposit, slippageBps })` | `quote`, `limit`: the worst price. `deposit` goes from the wallet into the portfolio first |
| `actions.close(at, desk, { quantity, slippageBps })` | the same. Without `quantity` it closes everything |
| `actions.deposit(at, trader, amount)`, `actions.withdraw(at, trader, amount)` | nothing else |
| `actions.claimCreator(at, state, trader, raydium)`, `actions.claimProtocol(at, state, config, raydium, payer)` | `amount`. What waits on Raydium comes into the vault first, for the creator only if his part is more than the rent of a token account |
| `actions.migrate(at, config, state, payer)`, `actions.keep(at, state)`, `venues.level(at, desk, costs)` | the move for somebody else's last buy, a part of what waits after a week without it, and the trade between the two pools, with its `gain`. The keeper sends them |
| `actions.mostToBuy(desk)`, `actions.mostToDeposit(trader)` | no instructions, but lamports: what the wallet can spend, without the rent of the accounts that it needs and 0.001 SOL for the network |

`sendAction(rpc, action, { payer, sign, tables, priorityFee, onStep })` simulates, asks the wallet, sends, and waits for the
confirmation. What is refused is simulated once more two slots later, because the price for Core moves with the slots. An error of
the network is thrown only as long as nothing has been sent. After that it is the failure `NoAnswer`: the transaction can still go
through, so nobody should send the order again before he has looked. Below it are `send` for instructions of your own, `simulate`,
`buildTransaction` (v0 with compute limit, priority fee and lookup tables), `bytesOf` (at most `MOST_BYTES`) and `unitsFor`. A
lookup table with `sharedAddresses(at, config)` makes most transactions 60 to 150 bytes smaller, and the move 214. All of them fit without
it. `pad.*`, `core.*`, `raydium.*`, `wrap`, `unwrap`, `createTokens` and `createMetadata` build single instructions.

## Good to know

- The first price comes a slot after the launch. The vault carries longs and shorts with money from spot buys: before them 1035.
- A side has room for 1.47 million coins until the sell-out, which is 0.04 SOL after the launch and 0.6 SOL at the end, and later for 3%
  of the coins in the coin's own pool.
- The sale ends with the buy that takes the last coins. Three quarters of its 80 SOL go to Raydium, and with the rest the coin's own pool
  opens, where longs and shorts stay. If the simulation refuses a buy with `moves`, for whatever reason, build it again without `move`. In
  a new pool Raydium takes the first trade a second later.
- Core's price goes to `exitPrice(coin)`, not to the curve's own price: to the average at which the vault could end all its contracts
  on the curve. While users are net long it is below the curve, by 3% with longs at their limit in a new pool and by 11% once old ones
  have grown to 12% of the coins. While they are net short it is above. The value of a position, `liquidationPrice` and
  `withdrawableOf` go by Core's price.
- A new long pays the average of its coins on the curve and the spread, and is worth Core's price. The difference is `loss`, and it is
  below 0 if the trade begins with a gain. A close gets the average of the curve again, so that a round trip costs the two spreads. A
  close in the same moment costs more, because Core's price has not followed yet. Where the average is better for the trader than Core's
  price the vault pays the difference, and if it has less than that above its margins the trade is at Core's price.
- While somebody holds a position, Core's price follows by at most 0.5%, 0.375% or 0.25% in a slot at 2x, 3x or 5x. After a sudden fall
  a new long is refused with 1036, and after a sudden rise a new short, until the price is four steps from where it goes: the position
  would lose the rest. A new long after a rise, or a new short after a fall, gets 130 while the curve is too far from Core's price, and
  so does a close, unless it only makes the vault's own position smaller. After a tenth up or down it takes up to 6 seconds, after a
  doubling 27 seconds at 2x and nearly a minute at 5x. In between only a part of `room` fits, however large the deposit is:
  `largestTrade` knows how much.
- The price can also wait where it is. Then `tend(state).waits` has the reason: `"size"` if the longs would be more than 12% of the
  coins that the curve has at the next price, until some of them close; `"losers"` if the vault has won and nobody has settled the
  losers in Core, which a keeper does; `"money"` if the vault has too little for the next step. Longs, shorts and `liquidationPrice`
  go by the price that waits.
- Core trades only within 25%, 15% or 8% of its price at 2x, 3x or 5x. A short is closed about as far from it as the net longs are a part of
  the coins, and a long the same with the net shorts. So nobody gets a new position while the other side has more than 18.75%, 11.5% or 6%
  of the coins (`"other"`). Later a close on the small side can be beyond the band. Then it gets the last price of it, and the coin's
  `relief`, which is a part of its fees, pays the rest. If there is too little of it the answer is 130: a smaller part fits, and more when
  new fees have come.
- A large sale costs `extra` on top of the fee if it takes `exitPrice` far below the price at which open longs are paid. It is
  mostly 0. With longs at their limit it is up to 6%, and while one old long is a large part of the pool up to 18%. In several parts it
  is less, if the price for Core follows in between. `paid` is what arrives. A large buy costs coins in the same way while users are net
  short: `kept` stays with the vault if it takes `exitPrice` far above the price at which open shorts are paid. `out` is what arrives.
- After Core has closed broke positions the next `tend` moves the curve too: the vault sells the coins that it held for the longs, or buys
  back those that it had sold for the shorts. `tend(state).state` is the coin after that.
- After the move a coin has two prices. Only trades hold them together, and up to 2% apart nobody earns by that.
- With an open position ask for a little less than `withdrawableOf`, because the price moves until the withdrawal runs.
- A user can have positions in eight coins. If several of them had no price for days, their new prices do not fit into the transaction
  of a trade or a withdrawal. They are in `first` then, and the wallet signs more than once. The keeper prevents it.
- The history costs one request for each transaction.
- web3.js waits for ever if a node does not answer. Give its `Connection` a `fetch` with a timeout, as `scripts/mainnet/common.ts` does.

## The keeper

`node keeper/main.ts --network local [--once] [--dry-run] [--priority-fee <micro lamports for a compute unit>]` with the path of a
key file in `KEEPER_KEY`, and another node in `KEEPER_RPC`. What it does, the most urgent first:

- It closes broke positions.
- It takes over positions under the maintenance margin and closes them against the vault, in pieces if the whole does not pay.
- It sends prices. In front of a `tend` it settles the largest losers, so that the price does not have to wait for them. A price that
  waits for something else costs nothing: a `tend` is only sent if it changes something.
- It books the other losses that winners wait for, clears positions that are worth nothing, takes a market in wind-down to its end
  and opens a new one.
- It takes a coin to Raydium after its sale, or after a week without that puts what waits into the coin's own pool, part by part. It
  brings the fees from Raydium into the vault, and buys in one pool what it sells in the other when their prices are apart.

Transactions that do not get in each other's way go out together, also the parts of a long list of losers. The log has one line for
each. `keeper/decide.ts` decides all of it from the accounts alone.

The key needs SOL: for fees, for the margin of what it takes over for a moment, and for trades between the two pools. It should be used
for nothing else. What it earns with takeovers is in its trading balance. One key takes over one position at a time, and several keepers
can run side by side.

## Tests

`npm test` here and in `keeper/`, `npm run typecheck` here for both. `test/vectors.json` is what the built programs did in LiteSVM, written
by `python tests/vectors.py` of `.venv`. After a change of a program write it again, and the tests name the first number that differs.
`test/bank.py` is a small node with both programs for the tests that send transactions. Those on Raydium need its program in
`build/raydium`, which `scripts/raydium.ts` reads from mainnet, and are left out without it.
