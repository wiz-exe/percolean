# percolean, specification

Draft 6, 2027-01-01. This file is the source of truth. If code and SPEC disagree, one of them has a bug.
Percolator's records and operations are in `docs/CORE.md`, the attack search is in `docs/ATTACKS.md`. Decisions are numbered (section 14).

## 1. What it is

A launchpad on Solana. Whoever launches a coin launches a market for leveraged longs and shorts on it in the same transaction. There is room
for them after the first purchases of the coin (section 8). When the sale of the coin is over, a quarter of its money opens the coin's own
pool, where longs and shorts go on, and three quarters move to a pool on Raydium that nobody can empty (section 4.1).
Two programs, both written in Lean 4 and compiled to sBPF by lean-svm:

| Program | What it does | Source |
|---|---|---|
| **core** | Percolator, Toly's risk engine (percolator-lean `180dce3e`). Holds all collateral, positions, margins and liquidations. Four operations differ from upstream (section 5), nothing else is changed | `programs/core` |
| **pad** | percolean's own program: launch, spot curve and pool, price source, matcher, the vault that takes the other side of perp trades, and the move to Raydium | `programs/pad` |

One account per coin, the **coin account**, is at the same time curve state, price key of the Core market and matcher context of
the vault's Core portfolio. So a perp quote always reads the live curve.

- Quote and collateral: SOL. The pad takes plain SOL from a wallet and pays plain SOL into it. Wrapped SOL (classic SPL Token, 9 decimals)
  is in the vaults and in the pool on Raydium. In an account of the user it is only for the moment of a deposit, a withdrawal or a trade
  on Raydium.
- A user has one Core portfolio for all coins (cross margin, up to 8 markets). Each coin has its own market and its own vault, so a market
  that fails does not touch the others. But his loss in one coin can take the money that would have covered his position in another one.
- No instruction lets anybody withdraw reserves or change the terms of a launched coin. The admin of the config only sets the terms of later
  launches inside the borders of 6.2, names the treasury, and names the record of fees that the pools on Raydium get from then on. But both
  programs can be upgraded, and so can Raydium's: whoever holds that right can replace them, and with them every promise of this document
  (section 8).

## 2. Units and notation

| Thing | Unit |
|---|---|
| SOL | lamport, 10^-9 SOL |
| coin | base unit, 10^-6 coins. Supply 10^15 base units (one billion coins) |
| contract | 10,000 coins = 10^10 coin base units |
| size unit (**su**) | Core's size. 10^6 su = 1 contract, so **1 su = 10^4 coin base units** = 0.01 coin |
| price (**p**) | Core's price field: lamports for one contract. `p = floor(x * 10^10 / y)` |
| bps | 1/10,000 |

SOL per coin = p / 10^13. Value of all coins in SOL = p / 10^4. Largest p = 10^12.

`fl(a, b, d) = floor(a * b / d)` and `cl(a, b, d) = ceil(a * b / d)`, with a 128 bit product and a result that must fit in 64 bits
(else the instruction fails). `a -. b = max(0, a - b)`. `value(q, p) = cl(q, p, 10^6)`. `a / b` is floor division. Sums and
differences of amounts are checked: a wrap fails the instruction. The few that are not (`want + want / 2` and `target + target / 2` in
6.9, sums and products of terms in bps, `seq`, the new sides of a fill) cannot wrap with what a config allows.

## 3. Constants of the first configuration

They live in the config account and are copied into the coin at launch.

| Name | Value | Meaning |
|---|---|---|
| SUPPLY | 10^15 | fixed for ever, the mint authority is given up inside `launch` |
| x0 | 28,245,288,028 | virtual SOL at the start, `ceil(80 * 10^9 * (y0 - sale) / sale)` |
| y0 | 1,019,400,000 * 10^6 | virtual coins at the start |
| sale | 753,400,000 * 10^6 | coins sold on the curve |
| lp | 49,150,000 * 10^6 | coins kept for the coin's own pool |
| out | 147,450,000 * 10^6 | coins kept for the pool on Raydium |
| stock | 50,000,000 * 10^6 | 5% of the supply, the vault's own coins |
| fee_bps | 100 | spot fee, on top of a buy and out of a sell |
| fee_vault_bps, fee_creator_bps | 0, 5,000 | shares of the fee; the protocol gets the rest |
| min_fee | 10,000 | 0.00001 SOL |
| spread_bps | 50 | half spread of perp quotes, the only fee of a perp trade |
| spread_creator_bps, spread_protocol_bps | 0, 0 | shares of the spread; the vault keeps the rest |

`sale + lp + out + stock = SUPPLY`. All coins are worth 27.7 SOL at the start and 406.9 SOL at sell-out. The sale brings 80 SOL: 60 wait for
Raydium, and 20 open the coin's own pool.

The config also names Raydium's record with the fees of a pool (`amm_config`). In the first configuration that is the one with the index 13,
`9UQpPzgjju8DhHGcdnGDuXck4VGnHzGhRxT2NmEr6aS8`: a trade costs 0.03% for the pool and 0.97% for its creator, and a new pool costs 0.15 SOL.

These are the same for every config, because they are part of the program:

| Name | Value | Meaning |
|---|---|---|
| firstMoney | 10,000,000 | 0.01 SOL: `fund` at launch, the least buffer of a market, what the vault's portfolio gets on top of its margin, and what whoever calls `migrate` gets |
| leastMargin | 1,000,000 | 0.001 SOL: the least margin of a position in Core |
| leastMove | 500,000 | 0.0005 SOL: the vault moves no smaller amount into or out of Core |
| patience | 2,800,000 | slots, about 7 days: a coin that has waited for Raydium this long after its sell-out can keep its money |
| pause | 50 | slots, 11 seconds: the time between two parts of that money |

**Tiers.** The creator picks one at launch. All values in bps: im, mm and liq of what a position is worth, step of the price for longs and
shorts, the two limits of the coins that section 4 counts. Anybody can take over a position whose margin is below mm, and gets liq for it
from that margin.

| tier | im | mm | liq | step | max_long | max_short |
|---|---:|---:|---:|---:|---:|---:|
| 0: 2x | 5,000 | 2,500 | 400 | 200 | 300 | 300 |
| 1: 3x (default) | 3,334 | 1,800 | 400 | 150 | 300 | 300 |
| 2: 5x | 2,000 | 1,200 | 400 | 100 | 300 | 300 |

What follows from them (section 4). A slot is 0.217 s. While somebody holds a position, and with a `tend` at least every 4 slots:

| | 2x | 3x | 5x |
|---|---:|---:|---:|
| the mark moves in a slot by at most | 0.5% | 0.375% | 0.25% |
| it doubles or halves in no less than | 138 slots, 30 s | 184 slots, 40 s | 276 slots, 60 s |
| from the last price at which it has its maintenance margin to nothing it takes a long at least | 57 slots | 53 slots | 51 slots |
| and a short | 45 slots | 45 slots | 46 slots |
| Core's band around the mark, `im - mm` | 25% | 15.34% | 8% |
| a new position waits while the mark is on the wrong side of the exit price by more than | 8% | 6% | 4% |
| and it is refused while the other side has more of the curve's coins than | 18.75% | 11.5% | 6% |
| the market's buffer and the fund together have at most about, of x | 37.5 bps | 25 bps | 15 bps |

Core terms that are equal for all tiers: tradeFeeBps 0; maxOi 10^10 su (100 million coins); maxStaleness 1,512,000 slots; minMm
1,000,000 (0.001 SOL); fundingCfg 0 (no funding); maxFrontBps 0; rewardRecipient, rentTo and the key of the bankruptcy buffer = the coin
account; the key of the cross margin buffer 0 (nobody, and nothing is lent); minBankruptcyBufferBps 0.

## 4. The vault: who takes the other side

Every perp trade of a user is, in the same instruction, a trade of the vault on the curve. A user opens a long of 10,000 coins: the vault
buys 10,000 coins on the curve and holds them until the long ends. The user closes: the vault sells them. So the vault earns the spread and
does not bet on the price, and perp demand moves the chart like spot demand.

- The vault's coins are `stock`. It has no money account of its own: everything in `sol_vault` that is not owed to the creator or the
  protocol and does not wait for Raydium (`aside`, section 4.1) is its own. Buying on the curve needs no money, it only raises x. So the
  vault buys on credit, and its own coins back it.
- The vault never trades because the price moved. What longs have won is paid from that money, and the coins that the vault holds for them
  bring it back when they close.
- When users are net short, the coins were sold when the shorts opened, and that money pays the shorts. When they close, the vault buys the
  coins back. When Core ends one of them because it is broke, or all of them with their market, the next `tend` does that, for no more than
  what the mark has brought.
- What everybody who holds coins would get if all of them sold at once is the `claim`. `tend` pays into Core only what `sol_vault` has
  above three quarters of it (I7). Between two payments it can have less: a long raises the claim and brings no money, down to 74.7% in
  the worst case that was tried, and sales are paid from what is there.

**The price for longs and shorts** is the vault's exit price, not the price of the chart. It is the average price at which the vault could
end all its contracts together on the curve: it would sell the coins that it holds for net longs, or buy back those that it sold for net
shorts.

    exit = price(x, (y + net_long * 10^4) -. net_short * 10^4)

The price in Core is the **mark**, and `tend` lets it follow the exit price. When Core ends positions at a mark that has arrived there, the
vault's own trade on the curve brings what it has to pay, however large they are, if nobody trades in front of it (section 8). With the
price of the chart every large long that goes broke would cost the vault what its coins lose on their way down the curve.

- With nobody in a position, or as many longs as shorts, the exit price is the price of the chart. While users are net long it is lower, by
  about the part of the curve's coins that the vault holds for them: 3% with the limit full when the pool opens, and 11% if the same longs
  are still open at a value of 6,500 SOL. While they are net short it is higher in the same way.
- Whoever opens a position pays the average price of the coins that the vault trades on the curve for him, as in a spot trade of that size,
  and 0.5% of spread. From then on the mark says what the position is worth. With older longs at half of the limit a small new long is 2.0%
  down at once, and a small new short 1.0% up. In calm both get the average of the coins again when they close, and have paid the spread
  twice, 1.0%.
- Margins, takeovers and withdrawals follow the mark. So a price of liquidation is a price of the mark, not of the chart.

**While the mark is on its way** to the exit price nobody trades at the better one of the two. Who buys while the mark is still above it
pays as much more than the average of the coins as the mark is above the exit price. Who sells while it is still below gets as much less.
Else he would be paid a gain that nobody has collected from the losers yet. And no price is better for the trader than the edge of Core's
band around the mark, because Core refuses what is further away (section 7).

**Limits.** One person can move the price of a small curve. So the open longs of all users together may be at most `max_long` bps of the
pool's coins, and the shorts `max_short`. Until the pool opens the coins that are kept for it (`lp`) count, afterwards those in it, but no
more than its money buys at the mark (`coins(p)` in 6.1). In the first configuration a side is 1.47 million coins from the launch to
sell-out, worth 0.041 SOL at the first price and 0.60 SOL when the pool opens, and later 3% of the pool's coins: 0.94 SOL at a value of
1,000 SOL, 2.97 SOL at 10,000 SOL. A sale in front of an order makes room only as far as the mark is below the chart. What is open stays
open when the limit falls: purchases take coins out of the pool, so a side that had 3% of them has 6% at four times the price and 12% at
sixteen times.

**Nobody opens what nobody could close.** Core fills an order of the vault only within its band around the mark. When the smaller side
closes, its last contracts are away from the mark by about the part of the curve's coins that the larger side has. So a new position is
refused (1035) while the other side has more of them than three quarters of the band: 18.75%, 11.5% and 6% (2x, 3x, 5x). With all of the
early limit a side has that many when the coin is worth 15,900, 5,980 and 1,630 SOL, which is 39, 15 and 4 times its value at sell-out.

**Whoever crashes the price with a sale pays for it.** The vault holds the coins of every open long. It loses if a long ends and its coins
bring less than the mark that Core pays. That is the `exposure = value(net_long, mark -. exit)`, and it is 0 once the mark has arrived. A
sale that raises it pays the difference on top of the fee, except for a free part of 3 bps of x (6.8). With longs of 3% of the curve's coins
that is a sale of 0.5% of these coins, which moves the price by 1.0%. The mark follows with every `tend`, so a sale in parts pays less, and
nothing if each part stays within the free one and the mark has arrived behind it. A new short lowers the curve as well and pays nothing on
top. Only the limit for shorts bounds that (section 8).

**Whoever raises it with a purchase pays for that in coins.** While users are net short the vault has sold coins for them, and it buys them
back when they end. It loses what that costs more than the mark, which is all that Core brings it. A purchase that raises this loss by more
than the free part leaves coins with the vault, as many as the rest is worth at the price behind it (6.6). With shorts of 3% of the curve's
coins that begins with a purchase of 0.5% of x, which moves the price by 1.0%. Without this rule somebody with many coins could sell them
until the curve is at a low mark, open the largest short there and buy back in the same transaction. The vault would have sold its coins at
the bottom, and the short would go broke for its small margin. A new long raises the curve as well and leaves nothing.

**The pace.** While somebody holds a position the mark moves by at most a quarter of `step` for each slot since the last price, and by at
most one step at a time (6.9). So it needs at least 30, 40 and 60 seconds to double or to halve, however often somebody calls `tend` and
however far the curve has jumped. With nobody in a position the next `tend` brings it to the exit price at once. The pace is the time of a
keeper: from the last price at which it has its maintenance margin to nothing it takes a position at least 45 slots, about 10 seconds. And
it protects whoever opens a position: a new one that would lose the rest of the way is refused (1036) while the mark is on the wrong side of
the exit price by more than four steps. Who only reduces a position is never refused with that.

**The vault can carry every close.** When the smaller side closes, the vault's own position grows, at most to the size of the larger side,
and Core asks for the initial margin of what is added. So the vault's portfolio always has the initial margin of the larger side, and Core
refuses no close because the vault lacks money. While the smaller side is empty no closing makes the vault's position larger, and the
maintenance margin is enough (**I8**):

    margin(q, p, rate) = q == 0 ? 0 : max(1,000,000, cl(value(q, p), rate + 20, 10^4))
    must(p)            = margin(max(longs, shorts), p, longs == 0 or shorts == 0 ? mm : im)
    while the market is open:  equity of the vault's portfolio >= must(mark)

`quote` takes a new position only if the vault has the initial margin of the larger side afterwards. A price that is better for the trader
than the mark costs the vault the difference at once, and `quote` pays it only from what the vault has above `must`, else the trade is
priced at the mark. While the market is open `tend` never takes the initial margin of the larger side back out of Core. A trade that only
reduces is never cut. Core itself refuses to close outside its band around the mark (130). So in a crash a close has to wait for the next
prices, and it waits as long as the mark does (below, and section 8).

**When the price waits.** `tend` gives Core the old price again

1. for a rise, while the longs of the users would be more than 12% of the coins that the curve has at the price after it,
   `sqrt(x * y * 10^10 / next)`. So a long from the first minutes can be paid no more than 12% of the curve's money at a time, and with all
   of the early limit it stops the mark at a value of about 6,500 SOL, 16 times the one at sell-out. The price goes on when a part of it
   closes. Shorts do not count here: they are the ones who pay for a rise
2. for a fall with net longs and for a rise with net shorts, while the losers owe the vault more than 15 bps of x that nobody has collected
   in Core. Anybody may collect it (op 10, or 12 for a broke one), and then the price goes on
3. while the vault does not have the money that I8 asks for after the move. That happens to a small coin whose holders sell nearly
   everything in one transaction while many are short (section 8).

**Fees pay for broke positions.** A market in Core has a buffer, which pays the other side what a broke position cannot pay. `tend` fills
it from the `fund` and from nothing else. The fund is an account of fees, its money is in `sol_vault`: 0.01 SOL at launch, then half of the
vault's part of every spot fee and every spread. In the first configuration the vault has no part in the spot fee, so longs and shorts pay
for it alone, with a quarter of a percent of every trade. The buffer should have what six steps of the price cost the larger side, at least
0.01 SOL and at most `insured`, which is 25, 16.7 and 10 bps of x, and it is filled to one and a half times of that. What it has too much
comes back into the fund, and `tend` cuts the fund to what the buffer has less than `insured`. What is cut belongs to the vault for good.
So but for that 0.01 SOL no money of the curve goes into the buffer, no matter how often somebody tries. If the buffer is empty the market
ends, and the winners get less.

Behind broke shorts the vault pays too. It buys its coins back at the mark (6.9), also for the part of the mark that those shorts could not
pay. The price waits while losers owe it more than 15 bps of x (below), so that is about the most it can be. In a coin with 1.7 SOL in its
curve, shorts at the limit at 5x and a price that went to ten times at once it was 12.8 bps of x, 0.12 SOL, when nobody called Core's op 12,
and 0.0003 SOL when somebody did that every 16 slots. Section 8 says what somebody can win around the closing of a broke position.

A quarter of the same fees goes to `relief`, and `tend` cuts it to 10 bps of x. It pays for one thing. When the larger side has more of the
curve's coins than Core's band is wide, the last contracts of the smaller side cannot close inside the band, also in calm. Then the trader
gets the last price that Core takes, and `relief` pays the vault what that costs it. It pays as long as the exit price is not more than four
steps away from the mark on the side that is worse for him. Further away, or if `relief` has not enough, Core refuses the order (130,
section 8), and he has to wait for the next prices. The last quarter of the fees and more stays with the vault (I10).

**What an attacker can win.** One person can have many wallets, be the creator, move the price, hold both sides and let one of them go
broke. The limits, the pace, the free part, the two pots and the borders of 6.2 come from a search for the best attack of that kind on an
exact model. `docs/ATTACKS.md` has the method, what was found, and what still pays. Two things do not depend on the search: only fees fill
the market's buffer and pay for closings outside the band (I10), and what goes into Core leaves three quarters of the claim in the vault
(I7). No rule here prevents that somebody moves the price of a small coin against the positions of other people (section 8).

### 4.1 The sell-out and the move to Raydium

**The sell-out.** The purchase that takes the last coins of the sale ends it. In the same instruction the virtual SOL disappears, and what
the sale has brought is divided like the coins that were kept: `out` of `lp + out` of it is for Raydium (6.7). In the first configuration 60
of the 80 SOL wait in the vault with 147.4 million coins, and 20 SOL open the coin's own pool with 49.1 million. Both parts have the price
of the last purchase. Spot trades, longs and shorts go on with the next instruction, and they notice one thing: the curve had 108 SOL, 28 of
them virtual, and the pool has 20. So the same trade moves the price 5.4 times as far.

**Why two places.** Wallets, price services and other programs know the pools of Raydium and not this one, so most of the money goes there.
But the vault trades on a curve inside of Core's call to the matcher, and that call has three accounts, none of them from Raydium (section
7). So longs and shorts need a pool in the coin account for as long as the coin exists. It gets a quarter, and the limits of a side follow
from its coins: with less there would be less room for longs and shorts, with more the coin would be thinner on Raydium. Nobody can take the
money out of either place. The own pool has no LP tokens and no instruction that empties it, and the LP tokens of the other one are burned.

| | the coin's own pool | the pool on Raydium |
|---|---|---|
| opens with | 20 SOL and 49.1 million coins | 59.8 SOL and 147.4 million coins |
| who can trade | everybody: spot, longs and shorts | everybody: spot |
| a spot trade costs | 1%, at least 0.00001 SOL | 1% |
| of it the creator of the coin gets | 0.50% | 0.46% |
| the protocol | 0.50% | 0.46% |
| Raydium | | 0.05% |
| the pool | | 0.03% |

The 0.5% of spread that a long or short pays when it opens and when it closes stays in the vault, all of it.

**The move.** Anybody may call `migrate` (6.13), once. It makes the pool, puts the money and the coins in and burns all LP tokens. Raydium's
price for a pool and the rent of its accounts come out of the money that waits, 0.166 SOL with a rent of 2,575 lamports for a byte. The
caller gets 0.01 SOL more than he has paid. All of that makes the first price there 0.3% lower than the last one of the sale.

The creator of the pool is an address of the pad, the **mover**. Raydium owes it the creator's part of every fee and always pays that in
SOL. `collect` (6.14) brings it into the vault, where the creator of the coin and the protocol are owed their parts of it like those of any
fee. Anybody may call it, and the money can go nowhere else.

**Two prices.** Only people who trade hold the two pools together. Who buys in one and sells in the other pays 1% twice. So a gap of less
than 2% stays, and a larger one is an offer to everybody, which the keeper takes too (section 9). Longs and shorts follow the own pool
alone, and Raydium only as far as somebody levels the two.

What waits for the move has the price of the sell-out, wherever the own pool goes in the meantime. 8.4 SOL of purchases double its price.
If the move comes then, the pool on Raydium opens at half of that, and when somebody has levelled the two the price is 41% lower than
before. Had it halved, it would be 61% higher. Longs and shorts feel that as a jump of the curve. So the client puts the move behind the
last purchase, in the same transaction (section 9). If another client has not done that, the keeper or anybody sends it at once.

**What can fail.** `migrate` does everything or nothing. It fails while Raydium's record of fees is closed for new pools, while Raydium asks
for more than 1 SOL (1008), and if its program does not take the call any more. The own pool does not notice any of that. The admin can name
another record (op 1), and the next call uses that one.

**If Raydium takes no pool.** If a coin still waits `patience` slots after its sell-out, about seven days, anybody may call `keep` (6.15).
Each call brings a part of what waits into the own pool, no more than a 512th of the SOL and of the coins that are in it, and the next one
can follow after `pause` slots. That takes 711 calls and two hours or more if the own price is the one of the sell-out, 850 calls if it is
twice or half of that, and 2,005 calls and six hours if the holders have sold all their coins into the own pool. `migrate` can still come
in between and takes the rest. Whichever takes the last part leaves nothing for the other one (1014). If nothing moves to Raydium, the own
pool has four times the depth in the end. What waits has the price of the sell-out. So the own price comes closer to that one: if it was
twice as high, it is 40% lower in the end. Everybody can see that coming. One part moves the price by 0.2% at most, and trades around one
part cost more than they bring as long as the own price is below 39 times the one of the sell-out. Whoever trades in front of the first
part and back behind the last one can win up to 1.8 SOL at twice the price of the sell-out and 11.5 SOL at five times. All in one step
would give him that without a risk. In parts everybody else can trade against him for hours.

## 5. The core program

percolator-lean at `180dce3ece8ade85313d5607bf4f3f2172688afe`. Every operation runs the handler of upstream. Our `rows` differ in four
places. One lets the dex take SOL. The other three see to it that every market of our dex has the pad as its price source and every new
contract comes from a trade with the pad's vault (op 23). A takeover (op 15) only moves a contract that exists from one trader to another:

| Op | Upstream | Here |
|---|---|---|
| 0 InitDex | refuses wrapped SOL as the quote mint | **takes it**, and checks everything else as upstream does |
| 2 CreateMarket | anybody | the dex account must also **sign** |
| 11 Trade | two owners trade at any size | **not there** (InvalidInstructionData) |
| 22 SetPortfolioMatcher | accounts portfolio, owner, context | a fourth account: the **dex, which must sign** and must be the portfolio's dex |

The dex account is an address of the pad (5.1), so only the pad can sign for it. All other operations stay open to everybody: prices
come from the pad (op 4 needs the market's price key), deposits, withdrawals, refresh, takeover and every step at the end of a market
need nobody's permission.

Why: with op 11 open, two accounts of one person can put any size into a coin's market and end it with one broke side, for the price
of the fees. Why this revision: it contains the fixes for #457, #478 and #481.

Why upstream refuses wrapped SOL: the balance of a token account for SOL is what it has in lamports less the rent that Solana asks for it,
and anybody may have Token count it again (SyncNative). If the rent rises, the vault of the dex has fewer tokens than Core has in its
records, and the last one who withdraws lacks the difference. It is 293 lamports for every lamport that the rent of a byte rises. So 0.01
SOL more go into that vault after op 0. They cover a rise by 34,129 lamports for a byte. Until September 2026 the whole rent was 6,960 for a
byte, and since December 2026 it is 2,575. Core counts them as nobody's, and nobody can take them out. Anybody can send more.

Records, errors and operations of Core: `docs/CORE.md`.

### 5.1 Addresses

`["tag", key]` are the seeds, then the bump. All tags have 4 bytes. The bump is always the canonical one.

| Account | Seeds | Program | Owner | Size |
|---|---|---|---|---:|
| config | `"conf"` | pad | pad | 544 |
| dex | `"dexa"` | pad | Core | 80 |
| core vault | `"dvlt"`, dex | Core | Token | 165 |
| mint | `"mint"`, creator, salt (32 bytes) | pad | Token | 82 |
| coin | `"coin"`, mint | pad | pad | 752 |
| coin vault | `"cvlt"`, mint | pad | Token | 165 |
| sol vault | `"svlt"`, mint | pad | Token | 165 |
| hand | `"hand"`, mint | pad | no account, only signs: owner of the maker portfolio | |
| market | `"mrkt"`, mint | pad | Core | 472 |
| maker | `"make"`, mint | pad | Core | 904 |
| portfolio of a user | `"pfol"`, user | pad | Core | 904 |
| mover | `"move"`, mint | pad | System, has no data: makes the pool on Raydium and gets its creator's fees | |
| pool | `"pool"`, mint | pad | Raydium | 637 |

Core refuses a matcher context that is also the owner of the portfolio. That is why the hand exists. It signs Core ops 5, 7 and 22, and the
dex account signs 0, 2 and 22. A new market and a new portfolio sign the op that makes them. In the move the mover and the pool sign, and in
`collect` the mover. The coin account signs everything else: token transfers, what goes out in SOL, prices (4), deposits (6, 24), what comes
back from the two pots (25, 21).

Raydium takes any address for a pool if it signs. The one here is an address of the pad, so nobody can make that pool before the move or
with other terms. Anybody can make other pools for the same coin there, the client reads only this one.

New accounts are made with a System transfer of what is missing for the rent, then Allocate and Assign with the seeds. So money that
somebody sent to the address before does no harm. Rent comes from the Rent sysvar: `(128 + size) * lamports_per_byte * threshold`,
where the threshold is 2 or 1.

### 5.2 Config (544 bytes)

Little endian. Only the admin changes the terms, the treasury and amm_config, and `launch` writes newest and launches. Other terms only
affect later launches. Another treasury also gets the fees that older coins still owe the protocol, and another amm_config is the one of
every coin that has not moved yet.

| Offset | Type | Field |
|---:|---|---|
| 0 | u64 | magic `0x3130666e6f636c70` ("plconf01") |
| 8 | u64 | dex_bump |
| 16 | key | admin |
| 48 | key | pending_admin (0 = none) |
| 80 | key | dex |
| 112 | key | core_vault |
| 144 | key | quote_mint (wrapped SOL) |
| 176 | key | treasury (wallet of the protocol) |
| 208 | key | newest (mint of the coin that was launched last, 0 = none) |
| 240 | u64 | launches (counter) |
| 248 | 6 x u64 | x0, y0, sale, lp, out, stock |
| 296 | 7 x u64 | fee_bps, fee_vault_bps, fee_creator_bps, min_fee, spread_bps, spread_creator_bps, spread_protocol_bps |
| 352 | 6 x u64 | tier 0: im, mm, liq, step, max_long, max_short |
| 400 | 6 x u64 | tier 1 |
| 448 | 6 x u64 | tier 2 |
| 496 | key | amm_config (Raydium's record with the fees of the pools that coins move to) |
| 528 | 16 bytes | reserved, 0 |

### 5.3 Coin account (752 bytes)

The first 144 bytes are Core's matcher answer area. The rest is state.

| Offset | Type | Field |
|---:|---|---|
| 0 | u64 | answer header, 1,413,829,197 ("MRET", status 0) |
| 8 | u64 | answer number |
| 16 | u64 | answer price |
| 24 | u64 | answer quantity |
| 32 | 112 bytes | answer lines 1 to 7, never used |
| 144 | u64 | magic `0x31306e696f636c70` ("plcoin01") |
| 152 | u64 | status: 1 curve, 2 pool |
| 160 | key | mint |
| 192 | key | creator |
| 224 | key | pending_creator (0 = none) |
| 256 | key | coin_vault |
| 288 | key | sol_vault |
| 320 | key | market (0 = never opened) |
| 352 | key | maker (0 = never opened) |
| 384 | key | older (mint of the coin that was launched before this one, 0 = none) |
| 416 | u64 | x, quote reserve (contains x0 while status is 1) |
| 424 | u64 | y, coin reserve |
| 432 | u64 | x0 (0 in the pool) |
| 440 | u64 | y_end, the reserve at sell-out: `config.y0 - config.sale` (0 in the pool) |
| 448 | u64 | lp, coins kept for the own pool (0 in the pool) |
| 456 | u64 | stock, the vault's coins |
| 464 | u64 | net_long: contracts (su) that the vault is short. Users are net long |
| 472 | u64 | net_short: contracts that the vault is long, and 0 when the market has ended. One of the two is 0 |
| 480 | u64 | longs: open longs of all users (su) |
| 488 | u64 | shorts: open shorts of all users |
| 496 | u64 | creator_owed |
| 504 | u64 | protocol_owed |
| 512 | u64 | market_id |
| 520 | u64 | seq, counts spot and perp trades |
| 528 | u64 | tier |
| 536 | 7 x u64 | fee_bps, fee_vault_bps, fee_creator_bps, min_fee, spread_bps, spread_creator_bps, spread_protocol_bps |
| 592 | 6 x u64 | im, mm, liq, step, max_long, max_short |
| 640 | u64 | created_slot |
| 648 | u64 | number (n-th launch, from 1) |
| 656 | u64 | bump of the coin account |
| 664 | u64 | bump of the hand |
| 672 | u64 | mark: the last price that Core got, 0 for a new market |
| 680 | u64 | fund: what may still go from the vault into the market's buffer, an account of fees (section 4) |
| 688 | u64 | relief: what may still pay for closings outside of Core's band, another account of fees |
| 696 | u64 | out, coins for Raydium: kept for it during the sale, then those that wait for the move (0 after it) |
| 704 | u64 | aside, the lamports that wait with them (0 before the sell-out and after the move) |
| 712 | u64 | ended, the slot of the sell-out (0 before it). Each part of `keep` sets it so that the next one is possible `pause` slots later |
| 720 | key | pool (the one on Raydium, 0 before the move) |

All coins can be listed without an index: `config.newest`, then `older` from coin to coin.

### 5.4 Invariants

- **I1** coin vault balance = `(y - y_end) + lp + out + stock` in both states, plus donations.
- **I2** coins of other people = `10^15 - (y - y_end) - lp - out - stock`. After the move those in Raydium's pool are among them.
- **I3** `x * y` never falls while the status stays the same.
- **I4** `y >= y_end` always, and `y > y_end` while status is 1.
- **I5** after `tend`, while the market is open, `net_long`, `net_short` are the vault's position in Core, and
  `longs - shorts = net_long - net_short`. After its end `net_short` is 0.
- **I6** `net_long = 0` or `net_short = 0`.
- **I7** right after a payment into Core `sol_vault - owed - aside`, and right after a payment of claims `sol_vault - aside`, is at least
  `fl(claim, 3, 4)`.
- **I8** while the market is open and the vault's position is settled, the vault's equity in Core is at least `must(mark)` (section 4), also
  right after every fill. On a side that Core has cut after a bankruptcy it rounds more: when the price moves by `move`,
  `value(1, move) + cl(units, 1, 10^10)` lamports may be missing, with the `units` of the vault's place.
- **I9** after `tend`, `fund <= insured -. buffer` with the buffer of the coin's market, and `relief <= x / 1000`.
- **I10** from the launch on, what went from the vault into the buffers of the coin's markets, less what came back from them, is at most
  0.01 SOL and half of the vault's part of all fees and spreads. What `relief` has paid is at most a quarter of that part. So a quarter of
  it or more stays with the vault.
- **I11** `aside > 0` only between the sell-out and `migrate` or the last `keep`, and then `out > 0` and `pool = 0`. Nothing but these two
  changes `aside` and `out` after the sell-out. No sale, claim or `tend` pays anything out of `sol_vault` unless `aside` stays in it.

## 6. Instructions of the pad program

The first data byte is the op. Numbers are little endian and packed. `w` writable, `s` signer. Every instruction checks the owner, size and
magic of config and coin accounts, and compares keys with the ones stored there. The number of accounts must be exact, and the data length
too, and no account may be passed twice (1000). **2 is Core's matcher call.** "Belongs to Core" means: the owner is Core, and size and magic
are those of the record.

| Op | Name | Who | Calls |
|---:|---|---|---|
| 0 | init_config | the admin key of the build, once | System, Core 0 |
| 1 | set_config | admin | |
| 2 | quote | Core, inside its op 23 | |
| 3 | new_mint | creator | System, Token |
| 4 | launch | creator | System, Token |
| 5 | open | anybody pays | System, Core 2, 5, 22 |
| 6 | buy | anybody | System, Token |
| 7 | sell | anybody | Token |
| 8 | tend | anybody | Core 24, 6, 4, 10, 13, 7, 25, 21 |
| 9 | open_portfolio | the user | System, Core 5 |
| 10 | claim_creator | the creator | Token |
| 11 | claim_protocol | anybody | Token |
| 12 | offer | creator or admin | |
| 13 | accept | the one who was named | |
| 14 | migrate | anybody, once after the sell-out | Token, Raydium, System |
| 15 | collect | anybody | Token |
| 16 | keep | anybody, a part each time, if the coin has waited for 7 days | |

SOL comes in with a System transfer from the wallet to `sol_vault` and Token's SyncNative (17), which makes tokens of it. It goes out with
Token's UnwrapLamports (45), signed by the coin account: the tokens disappear, and the wallet gets plain SOL. Coins move with
TransferChecked.

### 6.1 Shared steps

```
price(x, y)     = min(10^12, max(1, x * 10^10 / y))            # on unbounded numbers, 10^12 if y is 0
exit(x, y)      = price(x, (y + net_long * 10^4) -. net_short * 10^4)

sell_coins(n)   the vault sells coins on the curve
    n = min(n, stock);  out = fl(x, n, y + n)
    x -= out;  y += n;  stock -= n

buy_coins(n)    the vault buys coins on the curve. Needs n < y - y_end
    cost = cl(x, n, y - n)
    x += cost;  y -= n;  stock += n

buy_back(gone)  the vault buys back what it sold for `gone` contracts of net shorts, for no more than the mark has brought for them
    money = fl(gone, coin.mark, 10^6);  if gone > 0:  buy_coins(min(gone * 10^4, fl(y, money, x + money), (y - y_end) -. 1))

split(fee)      to_vault = fl(fee, fee_vault_bps, 10^4);  to_creator = fl(fee, fee_creator_bps, 10^4)
                creator_owed += to_creator;  protocol_owed += fee - to_vault - to_creator;  save(to_vault)
save(n)         fund += n / 2;  relief += n / 4                 # accounts only, the money is in sol_vault

claim           others = 10^15 - (y - y_end) - lp - out - stock;  claim = fl(x, others, y + others)
stays(back)     = creator_owed + protocol_owed + aside + (back ? claim : fl(claim, 3, 4))
spare           = sol_vault.amount -. stays(0)                 # what may go to Core
missing         = stays(back) -. sol_vault.amount              # what the vault lacks
insured         = fl(x, im, 2,000,000)                          # the most that the market's buffer asks for (6.9)

coins(p)        = lp > 0 ? lp : fl(y, x, max(x, fl(y, p, 10^10)))               # the coins that the limits count, at the mark p
limit(p, bps)   = fl(coins(p), bps, 10^8)                       # contracts (su) that a side may have
margin(q, p, rate) = q == 0 ? 0 : max(1,000,000, cl(value(q, p), rate + 20, 10^4))
must(p)         = margin(max(longs, shorts), p, longs == 0 or shorts == 0 ? mm : im)
exposure(x, y)  = value(net_long, coin.mark -. price(x, y + net_long * 10^4))
exposure_up(x, y) = value(net_short, price(x, y -. net_short * 10^4) -. coin.mark)
```

### 6.2 `init_config` (0) and `set_config` (1)

Data after the op: the 31 numbers of config offsets 248 to 495 in their order (248 bytes).

`init_config` accounts: 0 admin `w s` (must be the key in the build), 1 config `w` (new), 2 dex `w` (new), 3 quote_mint, 4 core_vault `w`,
5 treasury, 6 Core, 7 Token, 8 System, 9 amm_config. Creates the config and the dex account, then calls Core op 0 with `allowFreeze = 0`.
`set_config` accounts: 0 admin `s`, 1 config `w`, 2 treasury, 3 amm_config.

Checks, else 1008 (keys: 1003; a sum beyond 64 bits: ArithmeticOverflow):
- `sale + lp + out + stock = 10^15`, sale and stock above 0, `lp >= 10^6`, `out >= 10^6`; `sale < y0 <= 10^16`; `10^6 <= x0 <= 10^15`
- `10^6 <= pools <= lp + out` and `9 (lp + out) <= 10 pools` with `raise = fl(x0, sale, y0 - sale)` and
  `pools = fl(raise, y0 - sale, x0 + raise)`: the coins are enough for two pools without a price step, and nine tenths of them or more go
  there, because the limits count with all of `lp`
- `price(x0, y0) >= 10^4`: one bps of it is one unit or more. A pool can go lower, so a new config needs steps that are large enough for its
  lowest price: with `mark * step >= 40,000` the mark can move after one slot. The program does not check that. In the first one that is a
  mark of 400 at 5x, and its own pool never goes below 9,829
- `fee_bps <= 500`; `fee_vault_bps + fee_creator_bps <= 10^4`; `fee_bps * (10^4 - fee_creator_bps) >= 500,000`: after his own share the
  creator still pays 50 bps for a trade, because he could be the one who attacks; `1 <= min_fee <= 100,000`
- `spread_bps <= 200`; `spread_creator_bps + spread_protocol_bps <= 10^4`
- each tier: `2,000 <= im <= 10^4`; `im <= 2 mm`; `5 mm <= 3 im`; `1 <= step`; `12 step <= mm`; `liq <= mm`;
  `five + liq + cl(liq, five, 10^4) <= mm` with `five = 5 step + cl(12 step, step, 10^4)` (Core's rule); `1 <= max_long <= 300`;
  `1 <= max_short <= 300`. So `mm <= im` and `step <= 500`, and Core's other rules hold too. The maintenance margin is between a half and
  three fifths of the initial one: with less a keeper has too little time, with more Core's band is too small for the trades of the vault.
  With twelve steps or more in it a long lasts 48 slots or more from there to nothing and a short 38, with a step of 200 or less 44
- quote_mint is wrapped SOL; treasury belongs to System, so it is a wallet, and it is another one than the admin who signs (1000);
  amm_config belongs to Raydium and has 236 bytes. What stands in that record is not checked: `migrate` reads the price of a pool in it,
  and Raydium the rest

Not checked either is that the part of `out` in the raise is more than a move costs, 0.18 SOL in the first configuration. Coins with a
smaller raise cannot move to Raydium (1020), and only `keep` works for them.

### 6.3 `new_mint` (3)

Data: salt (32). Accounts: 0 creator `w s`, 1 mint `w` (new), 2 Token, 3 System. Creates the mint account and calls InitializeMint2: 6
decimals, mint authority = creator, no freeze authority. After it the client itself, with the creator as the signer, creates the metadata
(Metaplex, not mutable), then calls `launch`, all in one transaction. `launch` does not care how the mint was made.

### 6.4 `launch` (4)

Data: tier u8. Accounts: 0 creator `w s`, 1 config `w`, 2 mint `w`, 3 coin `w` (new), 4 coin_vault `w` (new), 5 sol_vault `w` (new),
6 quote_mint, 7 Token, 8 System.

1. Tier 0 to 2 (1011). The first byte of the mint's key is above 6. The mint belongs to Token, is initialised, 82 bytes, 6 decimals, supply
   0, mint authority = creator, no freeze authority (1009).
2. Creates the coin account and both vaults, token accounts with the coin account as owner.
3. MintTo 10^15 into the coin vault, then SetAuthority: nobody can mint again.
4. Fills every field: status 1, x = x0, y = y0, y_end = y0 - sale, lp, out, stock, the fees, the tier, `number = launches + 1`,
   `older = config.newest`, created_slot, bumps, `fund = 10,000,000` (0.01 SOL for the market's buffer). `config.launches += 1`,
   `config.newest = mint`. log(101, number, tier, x, y)

Raydium sorts the two tokens of a pool by their keys, and the one of wrapped SOL begins with 6. So with this rule SOL is always the first.
2.7% of all salts give a mint that does not fit: the client takes another one.

### 6.5 `open` (5)

Data: none. Accounts: 0 payer `w s`, 1 coin `w`, 2 config, 3 dex `w`, 4 market `w`, 5 maker `w`, 6 hand, 7 quote_mint, 8 Core, 9 System.

Makes what is missing, and succeeds without doing anything if nothing is missing. An account that is not empty is not checked further. The
hand is only looked at for a new maker, and quote_mint only for a new market, by Core (112):

- **market** account empty (size 0): the coins that the vault still holds for longs of an ended market are sold
  (`sell_coins(net_long * 10^4)`), and those for its shorts are bought back (`buy_back(net_short)`);
  `net_long = net_short = longs = shorts = mark = 0`; creates the account; `market_id = dex.nextMarketId`; Core op 2 with the terms of
  section 3 and the tier's im, mm, liq, step; `coin.market` = its key. `fund` and `relief` stay as they are.
- **maker** account empty: account 6 must be the hand (1010: Core takes any signer as the owner, also a stranger who signs the transaction);
  creates it; Core op 5 (owner = hand); Core op 22 (context = the coin account); `coin.maker` = its key.

Anybody may open again a market that ended and was closed (Core op 26), and a maker that was closed after a bankruptcy (Core op 27).

### 6.6 `buy` (6)

Data: amount u64 (lamports that go to the curve, before the fee), least u64 (coins). Accounts: 0 user `w s`, 1 coin `w`, 2 user_coin `w`
(any account of the mint), 3 sol_vault `w`, 4 coin_vault `w`, 5 mint, 6 Token, 7 System.

```
require amount > 0                                                  1020
got = fl(y, amount, x + amount);  used = amount;  over = false
if status == 1 and got >= y - y_end:
    got = y - y_end;  used = cl(x, got, y_end);  over = true
x' = x + used;  y' = y - got
kept = net_short == 0 ? 0 : cl(exposure_up(x', y') -. max(exposure_up(x, y), fl(x, 3, 10^4)), y', x')
if over:  kept = min(kept, got - 1)
require kept < got                                                  1020
require got - kept >= least                                         1021
fee = max(fl(used, fee_bps, 10^4), min_fee);  split(fee)
x = x';  y = y';  stock += kept;  seq += 1
if over:  the sale ends, 6.7
System transfer used + fee   user -> sol_vault   (user);  SyncNative for sol_vault
TransferChecked got - kept   coin_vault -> user_coin   (coin account)
log(102, used, got - kept, x, y)                                    # 104 instead of 102 if over, with x and y of the own pool
if kept > 0:  log(112, 0, kept, 0, 0)
```

`used` in the last buy is never above `amount`. `kept` stays with the vault, as coins of its own. It is 0 while nobody is net short, and
while the exposure behind the purchase is within the free part. It is rounded up, so behind a quick rise it can be more than a tiny purchase
brings, and then that one is refused. The last one is not, because the sale must be able to end.

### 6.7 The sell-out

Inside of the `buy` that takes the last coins of the sale, with x and y behind it:

```
real  = x - x0                                                      # what the sale has brought
aside = fl(real, out, lp + out);  moved = min(out, fl(aside, y, x))
rest  = real - aside;             pooled = min(lp, fl(rest, y, x));  require pooled > 0
                                                                    # 1008, cannot happen with a config that passed 6.2
stock += (out - moved) + (lp - pooled)
x = rest;  y = pooled;  x0 = y_end = lp = 0;  out = moved;  ended = slot;  status = 2
```

The own pool is in the same account and the same vaults, at the same price, and it is locked: no instruction takes it out. In the first
configuration `aside` is 60 SOL with 147,442,907 coins, and the pool opens with 20 SOL and 49,147,635 coins. 9,456 coins that were kept and
do not fit the price go to the vault. Because the virtual money and `aside` leave the curve its depth falls to 18%.

### 6.8 `sell` (7)

Data: amount u64 (coins), least u64 (lamports). Accounts: 0 to 6 of `buy`.

```
require amount > 0                                                  1020
gross = fl(x, amount, y + amount)
fee   = max(fl(gross, fee_bps, 10^4), min_fee);  split(fee)
extra = net_long == 0 ? 0 : exposure(x - gross, y + amount) -. max(exposure(x, y), fl(x, 3, 10^4))
require gross > fee + extra                                         1020
paid = gross - fee - extra
require paid >= least                                               1021
require sol_vault.amount -. aside >= paid                           1022      (money is out as collateral: tend brings it back)
x -= gross;  y += amount;  seq += 1
TransferChecked amount  user_coin -> coin_vault   (user)
UnwrapLamports paid     sol_vault -> user   (coin account)
log(103, gross, amount, x, y);  if extra > 0:  log(112, extra, 0, 0, 0)
```

`extra` stays in the vault, all of it, and no part of it goes into the two pots. It is 0 while nobody is net long, and while the exposure
after the sale is within the free part.

### 6.9 `tend` (8)

Brings a coin's market up to date. Anybody may call it, and he decides nothing but whether the vault's spare money should come back. What
has nothing to do is skipped, and the instruction succeeds. A client puts it in front of every perp trade and behind every spot trade.

Data: back u8, 0 or 1. Accounts: 0 coin `w`, 1 market `w`, 2 maker `w`, 3 hand, 4 sol_vault `w`, 5 dex, 6 quote_mint, 7 core_vault `w`, 8
Token, 9 Core. `market`, `maker`, `sol_vault` must be the keys in the coin account (1003), so a coin needs `open` before its first `tend`.
With `back = 1` Core gets no new price and the vault's portfolio no money, and what can be missed in Core comes back until the whole claim
is in the vault. A client sends it in front of a sale that the vault cannot pay. It gives no price because one that waits for money would
use up the slot: whoever sent it first in every slot could hold the mark down.

```
there = market belongs to Core                  live  = there and market.status == 0
has   = maker belongs to Core                   taken = there and has and place 0 is in use
both  = max(longs, shorts)                      used  = oiLong, oiShort, rawLong or rawShort is above 0

1  what Core has
   (side, held) = taken ? (place.side, contracts(place)) : (0, 0)
        contracts = raw                     if units <= oi of its side
                  = fl(raw, oi, units)      else
   nl = side == 2 ? held : 0          ns = side == 1 ? held : 0
   oil, ois = there ? market.oiLong, market.oiShort : 0, 0
   if coin.net_long > nl:  sell_coins((coin.net_long - nl) * 10^4)          # Core closed broke longs
   still = live ? ns : 0;  buy_back(coin.net_short -. still)                # Core closed broke shorts, or the whole market has ended
   net_long = nl;  net_short = still;  longs = oil -. ns;  shorts = ois -. nl

2  the next price, if live
   if slot > market.last and back == 0:
       next = exit(x, y)
       if used:
           reach = fl(mark, market.step * min(slot - last, 4), 40,000);  next = min(max(next, mark -. reach), mark + reach)
   else:  next = mark, and steps 5 and 6 are left out
   top = max(mark, next)

3  money for the market's buffer, if live and (used or back == 0)
   want(p) = used ? max(10^7, min(cl(value(max(oil, ois), p), 6 * step, 10^4), insured)) : 10^7        # 0.01 SOL before the first trade
   w = want(top)
   if market.buffer < w:  a = min(w + w / 2 - buffer, fund, spare);  if a >= 500,000:  fund -= a;  Core op 24 with a

4  money for the vault's portfolio, if live and has and back == 0
   size   = value(max(both, limit(top, max(max_long, max_short))), top)
   target = cl(size + size / 4, im, 10^4) + 10^7
   lost   = taken ? cl(raw, entryK -. index, 10^10) -. place.pnl : 0        # not booked by Core yet. index = kLong or kShort
   equity = (capital + locked) -. lost
   if target -. equity > target / 16:  a = min(target - equity, spare);  if a >= 500,000:  Core op 6 with a

5  does the price wait, if has                                             # equity read again
   if next > mark and fl(value(longs, next), longs, x) > fl(y, 144, 10^8):  next = mark     # longs > 12% of the coins at `next`
   if next < mark and nl > 0 or next > mark and ns > 0:                    # the vault gains
       if min(place.pnl, totalPosPnl -. realizedPool) > fl(x, 15, 10^4):  next = mark
   need = value(nl + ns, nl > 0 ? next -. mark : mark -. next) + must(next)
   if need > must(mark) and equity < need:  next = mark

6  Core op 4 with next;  coin.mark = next;  log(109, next, price(x, y), x, y)

7  if taken:  Core op 10 for the vault's portfolio;  then, if its place has units that are worth no contract and the market is not resolved,
   Core op 13 for it                                                       # else Core refuses every new position on that side

8  money back, if has and nothing went in at step 4 (all numbers read again after step 7)
   if not live and not taken:  a = capital
   else:
       above = equity > target + target / 2 ? equity - target : 0           # target with top = the mark that Core has now
       a = min(max(missing, above), capital, equity -. max(total_im, margin(both, mark, im)));  if a < 500,000:  a = 0
   if a > 0:  Core op 7 with a (the market is passed if taken)

9  the market's buffer and its rewards, if there
   if the market is resolved:  b = buffer
   else:
       if not used:  b = min(buffer, missing)                               # missing after step 8
       else if live and no side has units without a contract:  w = want(mark);  b = buffer -. (w + w / 2)
       else:  b = 0
       if b < 500,000:  b = 0
   if b > 0:  Core op 25 with b;  fund += b
   if market.reward > 0:  Core op 21 with amount 0 (everything)

10 the two pots, always                                                     # buffer after step 9, 0 if not there
   fund = min(fund, insured -. buffer);  relief = min(relief, x / 1000)
```

### 6.10 `open_portfolio` (9)

Data: none. Accounts: 0 user `w s`, 1 portfolio `w` (new), 2 dex (the address of 5.1), 3 Core, 4 System. Creates the account and calls Core
op 5 with the user as owner. The portfolio belongs to the user alone, the pad has no power over it.

### 6.11 `claim_creator` (10), `claim_protocol` (11)

`claim_creator` accounts: 0 creator `w s`, 1 coin `w`, 2 sol_vault `w`, 3 Token.
`claim_protocol` accounts: 0 treasury `w` (the one in the config), 1 coin `w`, 2 sol_vault `w`, 3 Token, 4 config.
`a = min(owed, sol_vault.amount -. (fl(claim, 3, 4) + aside))`; `a > 0` else 1007; `owed -= a`; UnwrapLamports of a to account 0. Solana
refuses it if that account is empty and gets less than the rent of an account without data.
log(110 or 111, a, 0, 0, 0).

### 6.12 `offer` (12), `accept` (13)

`offer` data: the successor's key (32). Accounts: 0 creator or admin `s`, 1 coin or config `w` (told apart by the length). Writes `pending`.
`accept` accounts: 0 successor `s`, 1 coin or config `w`. Needs `pending` = the signer (1006). The role moves, `pending` becomes 0.

### 6.13 `migrate` (14)

The move to Raydium (4.1). Data: none. Accounts: 0 payer `w`, 1 coin `w`, 2 sol_vault `w`, 3 coin_vault `w`, 4 mover `w`, 5 pool `w`, 6 to 8
the mover's wrapped SOL, coins and LP tokens `w`, 9 config, 10 amm_config, 11 Raydium's authority, 12 quote_mint, 13 mint, 14 LP mint `w`,
15 and 16 the pool's SOL and coins `w`, 17 where Raydium gets its price for a pool `w`, 18 observations `w`, 19 Token, 20 Associated Token,
21 System, 22 Raydium (`CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C`).

6 to 8 are associated token accounts of the mover. 6 and 7 must exist: the client puts two CreateIdempotent in front of it, which the payer
pays. 8 is made by Raydium. These are addresses of Raydium's program: 11 `"vault_and_lp_mint_auth_seed"`, 14 `"pool_lp_mint"`, pool, 15 and
16 `"pool_vault"`, pool, and the mint of SOL or of the coin, 18 `"observation"`, pool. 17 is `DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8`.
Raydium itself checks 6 to 8, 11, 14 to 18 and 20. The payer need not sign this instruction.

```
require aside > 0                                                   1014
require sol_vault.amount >= aside                                   1022
require newPool <= 10^9                                             1008      (what Raydium asks for a pool: u64 at 36 of amm_config)
cost = newPool + rent(5,929) + 10^7;  require cost < aside          1020
money = aside - cost
UnwrapLamports cost     sol_vault -> mover   (coin account)
TransferChecked money   sol_vault -> 6       (coin account)
TransferChecked out     coin_vault -> 7      (coin account)
Raydium initialize_v2   with money, out, open time 0, a fee for the creator, always in SOL       (mover, pool)
Burn                    all LP tokens in 8   (mover)
CloseAccount            8 and 6, their rent to the payer   (mover)
System transfer         all that the mover still has -> payer   (mover)
log(113, money, out, cost, 0);  out = aside = 0;  pool = the key of 5
```

`rent(5,929)` is the rent of six accounts: 82, 637, 4,075 and three times 165 bytes, and 128 more for each but the first. The caller has
paid for 6 and 7. He gets back the rent of 6, the rent of 8, which the mover has paid, and 0.01 SOL. 7 stays open and is empty. Raydium
takes trades in the pool from the next second on.

### 6.14 `collect` (15)

Data: none. Accounts: 0 coin `w`, 1 sol_vault `w`, 2 mover, 3 the mover's wrapped SOL `w`, 4 quote_mint, 5 Token.

It stands behind Raydium's instruction `collect_creator_fee_permissionless` in the same transaction. That one pays the creator's fees of the
pool, less the part that Raydium keeps of them, into the associated token account of the mover, and makes it first if it is missing.

```
all = the tokens in 3;  require all > 0                             1007
part = fl(all, fee_creator_bps, 10^4);  creator_owed += part;  protocol_owed += all - part
TransferChecked all   3 -> sol_vault   (mover)
log(114, all, part, 0, 0)
```

The vault gets no part of these fees, whatever `fee_vault_bps` is. They are paid out by `claim_creator` and `claim_protocol`.

### 6.15 `keep` (16)

Data: none. Accounts: 0 coin `w`. For a coin that Raydium does not take (4.1).

```
all = aside;  require all > 0                                       1014
require ended + 2,800,000 <= slot                                   1015
part = min(all, x / 512, fl(y / 512, all, out));  coins = fl(out, part, all)
x += part;  y += coins;  aside -= part;  out -= coins
ended = slot - 2,800,000 + 50                                      # the next part is possible 50 slots later
log(115, part, coins, x, y)
```

A part is at most a 512th of each side of the pool, and the last one takes what is left. The price goes only towards the one of what waits,
and what the vault has to hold, the claim and `aside` together, does not grow.

## 7. `quote` (2): the matcher

Accounts, passed by Core: 0 coin `w`, 1 maker, 2 instructions sysvar. Data: 64 bytes, a head and one line
(`Percolator/MatcherRequest.lean`): 2, count, 6 zeros, number u64, then takerBuys u8, oldPrice u8, makerSide u8, 5 zeros, market number,
asked, mark, band, makerContracts (u64 each).

Checks in this order, each refuses the whole trade. The length of the data (1000) and the coin account (1002) come before them:

1. account 2 is the instructions sysvar, and the running top-level instruction is Core's op 23 with 1 to 16 markets, a quantity in one of
   them, `accounts[3]` = account 1 and `accounts[5]` = this coin account, else 1031. Without this anybody could move the curve for free
2. count 1, else 1030. Core sends one line for each order, so a call of it with no order or two already fails with 1000
3. account 1 is `coin.maker` and its owner is Core, the market number is `coin.market_id`, else 1032
4. `oldPrice = 0`, else 1033
5. the maker's side and contracts in the line are `net_long`, `net_short`, else 1034 (call `tend` first)

`reduce` = the flag `onlyReduce` of the one order with a quantity in the data of that op 23. Every byte but 0 sets it, as in Core. Core
itself refuses a fill beyond what the taker holds if it is set.

```
1  how many contracts
   money = maker.capital + maker.locked;  band = im - mm
   means = money < 1,000,000 ? 0 : fl(min(fl(money, 10^4, im + 20), 10^13), 10^6, mark)   # contracts whose initial margin is at most money
   other = buy ? shorts : longs
   if means < other or fl(y, 3 * band, 4 * 10^8) < other:  means = 0                    # the vault's money, and three quarters of the band
   cap   = limit(mark, buy ? max_long : max_short)
   buy:   q = reduce ? asked : min(asked, min(cap, means) -. longs, ((y - y_end) -. 1) / 10^4)
   sell:  q = reduce ? asked : min(asked, min(cap, means, (stock -. longs * 10^4) / 20,000 + shorts / 2) -. shorts)
   require q > 0                                                                                                1035

2  how far the mark is from the exit price, before the fill
   exit = exit(x, y)
   buy:   require reduce or mark <= fl(exit, 10^4 + 4 * step, 10^4)                                             1036
          near = reduce and exit <= fl(mark, 10^4 + 4 * step, 10^4)
   sell:  require reduce or exit <= fl(mark, 10^4 + 4 * step, 10^4)                                             1036
          near = reduce and mark <= fl(exit, 10^4 + 4 * step, 10^4)

3  the positions, and what the vault has in Core above I8 with them
   buy:   reduce ? shorts = shorts -. q : longs += q;   c = min(q, net_short);  net_short -= c;  net_long += q - c
   sell:  reduce ? longs = longs -. q : shorts += q;    c = min(q, net_long);   net_long -= c;   net_short += q - c
   above = money -. must(mark)

4  the vault's trade on the curve, and the price
   buy:   n = min(q * 10^4, (y - y_end) -. 1);  average = cl(x, 10^10, y - n);  buy_coins(n)
          fair = max(average, cl(average, mark, exit), cl(mark, 10^4 - band, 10^4))
          if value(q, mark -. fair) > above:  fair = mark
          p = cl(fair, 10^4 + spread_bps, 10^4);  gain = p - fair
          edge = mark + fl(mark, band, 10^4)
          if near and edge < p:
              cost = value(q, fair -. edge);  gain = 0
              if cost <= relief:  relief -= cost;  p = edge;  gain = edge -. fair
   sell:  n = min(q * 10^4, stock);  average = fl(x, 10^10, y + n);  sell_coins(n)
          fair = min(average, fl(average, mark, exit), fl(mark, 10^4 + band, 10^4))
          if value(q, fair -. mark) > above:  fair = mark
          p = fl(fair, 10^4 - spread_bps, 10^4);  gain = fair - p;  require p > 0                               1035
          edge = mark -. fl(mark, band, 10^4)
          if near and p < edge:
              cost = value(q, edge -. fair);  gain = 0
              if cost <= relief:  relief -= cost;  p = edge;  gain = fair -. edge

5  the spread, and the answer
   earned = fl(q, gain, 10^6);  a = fl(earned, spread_creator_bps, 10^4);  b = fl(earned, spread_protocol_bps, 10^4)
   creator_owed += a;  protocol_owed += b;  save(earned - a - b);  seq += 1
   answer: header, number, p, q
   log(105 buy, 106 sell, 107 buy that reduces, 108 sell that reduces;  q, p, x, y)
```

`x * 10^10 / (y - n)` is the average price of the coins that the vault buys, and `x * 10^10 / (y + n)` of those it sells, exact but for less
than one base unit of money. `fair` is this average, and as much worse for the trader as the mark is still on the wrong side of `exit`. It
is better for him than the mark by no more than the band, and by no more than the vault can pay from what is above I8.

`edge` is the last price that Core takes. In calm only the last contracts of the smaller side can be further away (section 4). If `cost` is
more than `relief`, or the order is not `near`, the price stays as it is, and Core refuses the order (130).

The third limit for shorts: after every long has closed, at least half of the vault's own coins stay. The client passes a limit price, which
Core enforces.

## 8. Risks that belong to the design

The numbers were measured on an exact model of both programs with the terms of section 3, and the move right behind the sell-out. Three
numbers in a row are for 2x, 3x and 5x. "At the limit" means a side with all of `max_long` or `max_short`.

**Who has power over it**

- **Both programs can be upgraded.** Whoever holds the upgrade right of a program can replace it, and with it every promise of this
  document, and take all money that is in it. `scripts/mainnet/authority.ts` moves the right to another wallet, best to one that needs
  several people, or ends it. The admin of the config is another role: he sets the terms of later launches inside the borders of 6.2. And he
  names two things that older coins use too: the treasury, also for fees that they still owe the protocol, and Raydium's record of fees for
  coins that have not moved yet. With the records there a trade costs from 0.3% to 4%, and with some of them nearly all of that stays in the
  pool.
- **There is no stop button.** Nobody can pause a coin, its market or a withdrawal, also not when something goes wrong. Only a new version
  of a program could do that.
- **Raydium is not ours.** Three of four key holders of its team can replace its program. Its documents promise a wait of 24 hours before
  that, the chain asks for none. Another address of theirs can change the fees in every record, also those of pools that exist, close a
  record for new pools, and close a single pool for trades. Before the move that can only stop it, and then the coin can keep its money
  after seven days (section 4.1). Behind the move it can change what a trade in that pool costs and how much of the creator's fee Raydium
  keeps. A new program could take what is in the pools, three quarters of each coin's money, and what every later move brings. It cannot
  touch the coin's own pool, the vaults, the collateral in Core, or a long or short, because no instruction but `migrate` calls Raydium.
- **Nobody checks who launches what.** Any name and any picture can be used, also those of another coin. The creator can buy in the
  transaction of the launch, before everybody else, his coins are not locked, and he gets half of the fees, also of his own trades.
- **Nothing here is audited.** Core calls itself research software, and so is the pad. The proofs in Lean cover the arithmetic (section 12),
  not the calls between programs.
- **SOL in a token account depends on the rent.** What such an account has is its lamports less the rent that Solana asks for it. If the
  rent rises, every vault has less, as soon as anybody calls SyncNative. For the vault of the dex, with the collateral of all coins in it,
  0.01 SOL is set aside (section 5). The vault of a coin has no such reserve before its sell-out but what it has earned. A rise back to the
  6,960 lamports for a byte of September 2026 would take 0.0013 SOL from it. Anybody can send that. Nobody can freeze an account for SOL.
  One for a coin can be frozen only by whoever made its mint outside `new_mint`, before the launch.

**What needs somebody at work**

- **A keeper must run from the first minute.** Prices reach Core only with `tend`, and positions below the maintenance margin have to be
  taken over (Core op 15) before they are worth nothing. Anybody may do both, nobody has to. At full speed of the mark he has at least 41
  slots, 8.9 seconds, for that, and 25 slots, 5.4 seconds, if a part of what the owner has is a gain in another coin that nobody has paid
  yet. If he sends a price in every slot it is 44 and 27. He gets 4% of what he takes over, and then he closes it at the vault's price. In
  calm, in a coin worth about 600 SOL, 0.2% to 6.6% of the piece were left for him, at most 0.0017 SOL for positions of 0.15 to 0.87 SOL. If
  no price comes for 3.8 days, anybody can end the market at the old one (section 9).
- **The move needs somebody too.** The client puts it behind the last purchase, in the same transaction, and the keeper sends it if that did
  not happen. While it waits, who trades in the coin's own pool sees a price that the pool on Raydium will not have (section 4.1). Whoever
  calls it late and trades the two pools against each other wins about `15 * (sqrt(g) - 1)^2` SOL when the own pool has moved by the factor
  `g`: 0.3 SOL at 1.3 and 2.6 at 2, less the fees. That is money of those who traded in the meantime.
- **A takeover does not always pay.** The vault's price for the smaller side is away from the mark by about the part of the curve's coins
  that the larger side has. So closing a piece of the smaller side at once costs more than the 4% when the larger side has more than about
  5% of these coins: 0.5% to 1.6% of the piece were lost with 6% to 7%, 5% to 6% with 10%, and 8% with 12%. While the mark is far behind the
  curve the closing costs up to several times the piece, or Core refuses it (130). Then nobody may want the position. It goes broke, and
  Core closes it (op 12), for which nobody is paid, together with as many contracts of the other side, at the mark.
- **A market can end.** What a broke position owes to the other side is paid by the market's buffer, and only the spread of longs and shorts
  fills that. At sell-out, with both sides at the limit, it had 0.013 SOL in every tier. If the debt is larger the perp market of that coin
  ends: everybody is closed at the last mark, the winners share what the losers had and what the buffer had, and anybody may open another
  market. The coin trades on.
- **A gain can end early.** Core closes as many contracts of the winning side as a broke position had, at the mark of that moment. With both
  sides at the limit after sell-out and the losers at their initial margin, a long ends at +50%, +34% and +20% and a short at -50%, -33% and
  -20%, if the price jumps further than that at once. When it jumps to four times, a long gets 17%, 11% and 7% of the full gain with a
  keeper at work, and 17%, 12% and 7% with nobody at work, when the market ends. In trades of 1% of the curve every 10 slots the keeper is
  in time, and 89% of the contracts or more stay open. In trades of 2% it is 89% at 2x, 43% at 3x and nothing at 5x, and in trades of 3%
  nothing at any leverage. What is won can be withdrawn only as far as the losers have paid. Anybody may collect it from them (Core op 10,
  or 12 for a broke one).

**What other people can do to a position**

- **Leverage on a small coin can be squeezed.** Somebody with money moves the curve, waits until the mark has followed and the positions of
  others are closed, and trades back. They lose their margin, and with an own position on the other side he gets a part of it. After
  sell-out the own pool has 20 SOL, and this is what it takes against shorts at the limit (0.60 SOL):

  | | 2x | 3x | 5x |
  |---|---:|---:|---:|
  | they have 1.1 times the initial margin, and lose it | 0.31 | 0.21 | 0.12 |
  | he moves the price to | 1.5 times | 1.3 times | 1.15 times |
  | holds it for | 18 s | 17 s | 16 s |
  | uses | 5.1 | 3.2 | 1.7 |
  | and wins | 0.22 | 0.14 | 0.08 |
  | they have 3 times the initial margin, and lose it | 0.88 | 0.59 | 0.35 |
  | he moves the price to | 2.5 times | 1.9 times | 1.6 times |
  | holds it for | 39 s | 39 s | 40 s |
  | uses | 12.5 | 8.2 | 5.7 |
  | and wins | 0.65 | 0.42 | 0.23 |

  Less money does it too: against 1.1 times the initial margin a short search found a small gain with 2.7, 1.6 and 0.6 SOL. These are
  examples and no maximum (`docs/ATTACKS.md` has more). Against longs alone, and before the sell-out, every case that was tried cost him
  more than he won. While he holds the price others can trade against him, most of all between the two pools. More margin and less leverage
  make it more expensive, but the loss is larger if it happens.
- **One person can hold the limits of a coin full.** With a long in one wallet and a short of the same size in another he has no price risk,
  there is no funding, and the margin for both is 0.60, 0.40 and 0.24 SOL at sell-out. Getting in and out costs 2.0% to 2.5% of one side in
  12 parts, and up to 7.9% at once. Until he closes, others can open only what sales to the pool make room for, and before the pool opens
  nothing does. An early long can hold the long side for as long as its owner likes: behind the first 0.14, 0.10 and 0.08 SOL of purchases
  0.021, 0.014 and 0.008 SOL of margin are enough for all of it. Before the pool opens no fall takes it over, because the curve of the sale
  never falls below its first price. Buying brings no room, because the limit counts coins and falls with every purchase from the pool.
  After a rise the same long closes the short side too: from a value of 7,950, 5,980 and 1,630 SOL on new shorts are refused (1036 at 2x,
  1035 at 3x and 5x), until the price comes back or the owner closes a part. He can withdraw what he has won without closing.
- **Longs can be cut for somebody else's gain.** Whoever holds a short and as many coins has no price risk. If the short goes broke and
  nobody has taken it over, Core ends it at the mark together with as many longs, and he sells his coins at the price of the chart, which is
  higher. In a fast rise, with longs of 9%, 9% and 6% of the curve's coins and 60, 60 and 40 SOL in the curve, he won 0.19, 0.18 and 0.05
  SOL, and the longs had 0.22, 0.21 and 0.07 SOL less.
- **Old longs can stop the mark** (section 4, reason 1). A long from the first minutes with all of the early limit stops it at a value of
  6,500 SOL, three quarters of that at 11,600, a half at 26,000 and a quarter at 104,000, while the curve goes on. Until the owner closes a
  part or the curve comes back, new longs and shorts are refused (1035 or 1036), shorts cannot close once the curve is outside of Core's
  band, and he himself is paid at most 1.24, 1.15 and 1.07 times the mark. While the longs fill their limit there is no room for new ones
  either, also when the pool opens.

**What the price for longs and shorts does**

- **It follows slower than the chart.** To double or to halve it needs 30, 40 and 60 seconds or more. With a `tend` every 2 slots, in a coin
  worth about 700 SOL, this is how long orders are refused after one large trade:

  | after | what | 2x | 3x | 5x |
  |---|---|---:|---:|---:|
  | a sale of half as many coins as the curve has: the price falls to 44% | a new long (1036) | 32 s | 43 s | 67 s |
  | | a new short (130) | 23 s | 38 s | 64 s |
  | | closing a long on the smaller side (130) | 24 s | 39 s | 66 s |
  | | closing a long on the larger side: half of it at once, all of it (130) | 23 s | 38 s | 64 s |
  | a purchase that raises the price to 2.25 times | a new short (1036) | 32 s | 44 s | 67 s |
  | | a new long (130) | 26 s | 39 s | 65 s |
  | | closing a short on the smaller side (130) | 28 s | 41 s | 67 s |
  | | closing a short on the larger side: half of it at once, all of it (130) | 27 s | 41 s | 67 s |

  With nobody on the other side a position can close at once. So can the winners on any side, but they get about the mark and not the price
  of the curve. Whoever has less margin than the rest of the way costs cannot close any more (107, 108). He pays in more, or it is gone when
  the mark arrives.
- **Whoever opens in between buys the rest of the way.** 1036 lets a position in while the mark is still four steps or less on the wrong
  side. A long behind a fall and a short behind a rise were down 7.6% to 8.4%, 5.9% to 6.4% and 4.2% to 4.4% when the mark had arrived 16
  slots later. In the other direction, a long behind a rise, a position starts up to 25%, 15% and 8% down, because it pays the price of the
  curve. That goes away when the mark arrives, but until then it counts for the margin.
- **The own pool is small.** Behind the sell-out a purchase of 1 SOL there moves the price by 10%, the same one on Raydium by 3.4%. Longs
  and shorts follow the own pool. So a large trade there moves the mark of all of them until somebody has levelled the two. And the last
  purchase of the sale moves it without a trade of theirs: with a side at the limit the exit price falls by 2.4% for longs and rises by 2.5%
  to 3% for shorts, because their part of the smaller pool is larger.
- **A closing can be refused in calm.** If `relief` is empty, the last contracts of the smaller side cannot close (130) while the larger
  side has more than 25%, 15.3% and 8% of the curve's coins. With all of the early limit it has that many when the coin is worth 28,300,
  10,600 and 2,900 SOL. A full `relief` is enough for the whole smaller side at once up to 27.8%, 17.8% and 8.4%. Above that whoever closes
  first uses it up. Longs and shorts worth 0.8 times the money in the curve fill an empty one. `relief` pays nothing while the exit price is
  more than four steps away from the mark on the side that is worse for the trader. So behind a large trade he has to wait.
- **While the mark waits** (section 4) and the curve is more than four steps away from it, every closing outside the band is refused, with
  and without `relief`. Behind longs with all of the early limit that locks in shorts from a value of 8,080, 7,460 and 2,900 SOL on. Reason
  2 ends when somebody settles the losers (Core ops 10 and 12, every client can), reason 3 when shorts close a part or the curve rises, and
  reason 1 when old longs close a part. New positions are refused (1035) while the other side has more than 18.75%, 11.5% and 6%.
- **Shorts can miss a part of a total crash during the sale.** Their gain comes from the vault's coins and at most a quarter of the claim,
  and the vault has no other money then but its spreads. If all holders sell in one transaction, with shorts at the limit and nobody long,
  the mark follows 56%, 40% and 25% of the fall in the worst case, with 16, 10 and 7 SOL in the curve. In ten transactions 2 slots apart the
  worst is 62%, 48% and 34%. While anybody is long the vault needs the initial margin. Then the mark can stand still from the start with up
  to 37, 31 and 30 SOL in the curve, and it follows less than half of the fall with up to 59, 49 and 47 SOL. When the shorts close a part at
  the mark, less margin is needed and the price goes on for the rest. Behind the sell-out it followed the whole fall in every case that was
  tried.
- **Below the maintenance margin** the owner can still close a position: all of it while his equity pays the difference between the mark and
  the price that he gets, which is large while the curve is far from the mark, or a part if what stays open then has its full maintenance
  margin. His positions in other coins must have their full maintenance margin before that trade, because Core fills up only the lock of the
  market that is traded (107). Otherwise he can pay in more, or somebody takes the position over.

**What holders and the vault can lose**

- **A seller can be refused for a while (1022).** Up to a quarter of the claim is in Core, as margin and in the buffer. In a coin with the
  first 0.1 SOL in its curve that is so even with nobody in a position. With 3 SOL it is 1.7%, 1.4% and 1.1%, and at sell-out 2.1%, 1.4% and
  0.9%. If nearly everybody sells while perp positions are open, the last sellers meet an empty vault. The fees of the creator and the
  protocol wait behind it too (1007). The sellers get everything when the positions end, or as soon as `tend` with back = 1 brings enough
  money back, unless the vault has lost more than it had above the claim. One person can hold positions open for that: with 0.05 SOL in the
  curve up to 57% of the claim waits then, with 0.1 up to 29%, with 0.2 up to 13%, with 0.4 up to 5.7%, with 1 SOL up to 1%, and from 2 SOL
  on nothing. Nobody has to wait for Raydium: what is put aside for it is no part of the claim.
- **The last sellers lose when the vault has lost more than its own money.** At sell-out it has about 1.2 SOL more than the claim, and 1.0
  behind the move, because the coins on Raydium can come back. Before that it has only its spreads. They alone fill the market's buffer and
  pay for closings outside the band (section 4). But a position that ends while the mark is behind the curve can cost the vault more than
  its coins bring. With the price falling to between 90% and 5% or rising to between 1.25 and 10 times, at once and in parts, with one or
  both sides at the limit, it lost at most 0.17% of x with a keeper at work and 0.18% with nobody, compared with the same spot trades in a
  coin without positions. That was when a market ended while users were net short: the vault buys back at the last mark then, and the
  shorts could not pay all of it. In all other cases it was 0.06% at most. What an attack can take is in `docs/ATTACKS.md`.
- **Somebody can trade in front of a closing by Core.** Whoever opens a position on the smaller side gets a price that is better than the
  mark, by about the part of the curve's coins that the larger side has. If that side is broke and he sends Core's op 12 in the same
  transaction, a part of his new position ends at the mark at once. He won 3.5 bps of x when the broke side had 3.8% of these coins, 7 with
  5.5%, 14 with 8.4% and 19 with 10.3% (0.13 SOL with 69 SOL in the curve). It needs a position that no keeper has taken over in time, and
  it is the vault's money. The vault still had more than after the same spot trades in a coin without positions.
- **Positions that end move the chart.** When a long ends, the vault sells its coins on the curve: at once, or with the next `tend` if Core
  closed it. 3% of the curve's coins lower the price by 6%, and 10% by 17%. That lowers the mark for the longs that stay, too. When a short
  ends, the vault buys its coins back in the same way, and the price rises.
- **Somebody can trade around an order.** Whoever sees an order before it lands can trade in front of it and back behind it. That pays when
  the order is larger than about 1% of x, 0.20 SOL at sell-out. A purchase of 2% of x without a limit gets up to 30% fewer coins then.
  `least` of a spot trade and the limit price of a perp order bound it. On Raydium it is the same, with the depth of that pool.
- **A large sale pays extra while many are long** (section 4): after sell-out up to 5.3% with longs at the limit. While one long from the
  first minutes has all of the early limit it is 11% at a value of 1,740 SOL and 17% at 5,000. A small sale right behind one of somebody
  else pays up to 5.9%, 11% and 18%. In parts it is less, if the mark arrives in between: for 5% of the pool's coins, with longs at the
  limit, 5.1% in one part, 3.9% in three, 2.7% in five and nothing in ten. A sale on Raydium never pays that, and the client compares the
  two.
- **The vault's 5% of the supply is a real allocation.** It is what the vault has if longs win more than the curve pays for their coins.
- **A large purchase gets fewer coins while many are short** (section 4): with shorts at the limit after sell-out from 0.10 SOL on, and up
  to 5.6%. For 5% of x it is 5.4% in one part, 4.3% in three, 3.2% in five and 0.7% in ten, if the mark arrives in between. A small purchase
  right behind one of somebody else gets 6% to 7% fewer, and 13% fewer when the price has just gone to four times. During the sale it is at
  most 0.5%. A purchase on Raydium gets all of its coins.
- **Shorts stand on the vault's own coins.** The vault sells them when shorts open and buys them back when they end, also when Core has
  closed a broke one or the whole market has ended (6.9). Then it pays no more than the mark has brought, and while the curve is above the
  mark that is fewer coins. Behind broke shorts at the limit it had 49.8 million or more of its 50 million again in every case that was
  tried, because the purchases that break a short leave coins with it. What it does not get back makes the room for shorts smaller for good:
  all of them together can be at most half of the coins that are left (section 7). Who sells many coins, opens the largest short at the low
  price and buys back, at once or slowly, with nobody in a position or behind a quick rise, lost 0.09 SOL or more in every form that was
  tried after the sell-out, and 0.07 or more as the creator. Against a plain sale of the same coins a wide search found 0.03 SOL more at
  most, and only with nobody else at work.
- **The limits are small** as long as the curve is small, and they need spot money first. After 0.05 SOL of purchases a side can have 0.005,
  0.007 and 0.012 SOL, and all of its limit, 0.041 SOL, after 0.14, 0.10 and 0.08 SOL. It is 0.05 SOL after 3 SOL, 0.075 after 10, 0.24
  after 40, 0.60 at sell-out and 2.97 at a value of 10,000 SOL. The vault buys the coins for a long on the curve, so while the last coins of
  the sale are left there is room for fewer longs, and for none right before sell-out. It is back with the pool, unless older longs hold it.
  An order for more than there is room is filled in part.

## 9. Transactions a client sends

| Action | Instructions |
|---|---|
| Launch | new_mint, Metaplex metadata, launch, open, and with a first buy: create the token account, buy. The client takes another salt if the mint does not begin with a byte above 6 (6.4) |
| Spot trade | (create the token account), buy or sell, tend. If the vault cannot pay a sale: `tend` with back = 1 in front of it. Plain SOL leaves the wallet and comes into it |
| Spot trade of a coin that has moved | the client asks both pools and takes the one that gives more. On Raydium: (create the token account), create the user's account for wrapped SOL, System transfer, SyncNative, `swap_base_input`, close the account. So all of its SOL is in the wallet again |
| The purchase that ends the sale | (create the token account), buy, two CreateIdempotent for the mover's accounts, migrate. There is no room for a `tend` behind it. If the network refuses that as a whole, the client sends the purchase alone. Its amount is what the last coins cost and the slippage, not all that the user has typed: if somebody else was faster, the same instruction buys in the own pool with all of it |
| First perp trade | open_portfolio, then as a deposit: wrap, Core 6, close; tend, Core 23 |
| Perp trade | tend, Core 10 for the taker if one of his other markets moved, Core 23. Core 23 must stand in the transaction itself, not inside another program (1031). So a wallet that is a program, like a multisig, can trade coins but no longs and shorts. After a large trade a new position can be refused until the mark has followed (1036, 130) |
| Deposit | create the user's account for wrapped SOL, System transfer, SyncNative, Core 6, close the account. If he had one before, it stays open and keeps what was in it |
| Withdraw | create the account, Core 10 and Core 7 with every market in which the user holds a position, close the account. Out of one that he had before: UnwrapLamports of what Core has paid. A gain can be taken out when the losers have paid: Core 10 for them |
| Claim | on Raydium first, if something waits there: `collect_creator_fee_permissionless`, collect. Then claim_creator or claim_protocol, with `tend` with back = 1 in front if the vault's money is out |
| Move (keeper, or anybody) | two CreateIdempotent, migrate. The compute units depend on the mint, so the limit comes from a simulation. Behind the last purchase if possible, else at once after it, and nothing else with it |
| Level (keeper, or anybody) | buy in the cheaper pool, sell the same coins in the other one, in one transaction. The last sale must bring at least what all of it has cost |
| Keep (keeper, or anybody) | keep, when the coin has waited for seven days and the move is refused, and then again every 50 slots |
| Takeover (keeper) | tend, Core 10 for everybody who owes the user a gain that he has not got yet, then for him and the keeper, Core 15, Core 23 with the reduce flag. Core 15 gives at most the piece that the position needs to have its maintenance margin again. In calm closing it costs less than the fee while the other side has less than about 5% of the curve's coins. Above that, and while the mark is far behind the curve, it costs more. The margin for it goes in before (Core 6), and all but the gain goes out behind it (Core 7). So the transaction is refused if the keeper would lose by it |
| Broke position (keeper) | Core 12 for its owner, tend, then Core 10 and 13 for everybody on the other side whose units are worth no contract. If no contract is left there, nobody can open a position in this market before that (ArithmeticOverflow) |
| End of a market (keeper) | Core 10 or 12 for all, 13 for all, 16, 17 for every waiting gain, tend, 26, then `open` |

`create` is the Associated Token program's CreateIdempotent. Whoever sends a move needs 1,508,950 lamports for a moment, the rent of the
mover's two accounts at 2,575 lamports for a byte. Measured with Raydium's program from mainnet: the move alone takes about 140,000 compute
units, for one mint in a hundred more than 162,000, and 971 bytes, behind the last purchase it is 155,000 and 1,041. Raydium's collection
with `collect` takes 51,000 the first time and 34,000 later.

Solana allows 64 instructions in one transaction, and those that programs call count too. The move takes 39 alone and 48 behind a purchase.
Whoever sends lamports to the new addresses before, 0.003 SOL in all, makes that 55 and 64 or more. So the client sends the purchase alone
whenever both together are refused, and the move right behind it.

A client reads the keys of market and maker from the coin account. The first price needs a later slot than the market. So perp trading opens
one slot (0.2 s) after the launch, with the first `tend`, and with room after the first purchases. A market whose price is older than
1,512,000 slots (3.8 days at 0.217 s) needs a `tend` before anybody can trade in it or withdraw from it. Until somebody sends one, anybody
can end the market with Core op 14, at the old price. Raydium takes the first trade in a new pool from the next second on.

## 10. Errors

| Code | Meaning |
|---:|---|
| 1000 | wrong op byte, data length or number of accounts, an account passed twice, or a `back` other than 0 and 1 |
| 1001 | wrong config account, or it is not writable where it must be |
| 1002 | wrong coin account, or it is not writable where it must be |
| 1003 | a key does not match the one stored in the coin or config, or the quote mint, treasury or amm_config of a config is not fit (6.2) |
| 1004 | not the admin |
| 1005 | not the creator |
| 1006 | not the pending creator or admin |
| 1007 | nothing to claim |
| 1008 | bad parameter in the config, or Raydium asks for more than 1 SOL for a pool |
| 1009 | the mint is not fit for a launch |
| 1010 | the address is not the one of the seeds, or the account already exists |
| 1011 | unknown tier |
| 1012 | a program account is not the expected program |
| 1013 | a signature is missing |
| 1014 | nothing waits for Raydium: the sale goes on, or the coin has moved or has kept its money |
| 1015 | too early for `keep` or for its next part |
| 1020 | amount too small: the trade would bring nothing, or what waits for Raydium is less than a move costs |
| 1021 | slippage: the result is worse than the limit |
| 1022 | the vault's money is out as collateral, tend first or try less |
| 1030 | quote: bad request |
| 1031 | quote: the caller is not Core's op 23 |
| 1032 | quote: wrong maker or market |
| 1033 | quote: the price is old |
| 1034 | quote: the vault's position has changed, tend first |
| 1035 | quote: the limit of the vault is reached |
| 1036 | quote: the mark is still too far from the exit price for a new position, wait |

Core uses 100 to 130, Token uses small numbers, Raydium 6000 and up. An error of the pad inside Core's op 23 comes back with its own number.
130 is the one that a trader meets: the price of the fill is outside of the band around the mark (section 8). On Raydium he can meet 6000
(the pool is closed, or less than a second old), 6005 (slippage) and 6006 (too small), and 6014 says that it owes the mover nothing.

Three errors of a trade are Solana's own. InvalidAccountData from Core: another market of the taker has moved, settle him first (op 10).
InvalidArgument from Core: the order would reduce more than he holds, or the price is worse than his limit. ArithmeticOverflow: a number
does not fit into 64 bits, or a side of the market has units but no contracts (section 9, broke position).

If more than one thing is wrong, the first one in this order is reported:

```
op 0        1000, 1013, 1004, 1012, 1008, 1003 (quote_mint), 1010, 1003 (treasury, amm_config)
op 1        1000, 1013, 1001, 1004, 1008, 1003
op 2        1000, 1002, 1031, 1030, 1032, 1033, 1034, 1035, 1036
op 3, 9     1000, 1013, 1012, 1010
op 4        1000, 1013, 1001, 1003, 1012, 1011, 1009, 1010
op 5        1000, 1013, 1002, 1001, 1003, 1012, 1010
op 6, 7     1000, 1002, 1013, 1003, 1012, 1020, 1021, and in op 7 1022
op 8        1000, 1002, 1003, 1012, 1000 (back)
op 10       1000, 1002, 1013, 1005, 1003, 1012, 1007
op 11       1000, 1001, 1002, 1003, 1012, 1007
op 12, 13   1000, 1001 or 1002, 1013, then 1004 or 1005 in op 12 and 1006 in op 13
op 14       1000, 1002, 1001, 1003, 1012, 1014, 1022, 1010, 1008, 1020, then those of Token and Raydium
op 15       1000, 1002, 1003 (sol_vault), 1012, 1010, 1003 (the mover's wrapped SOL), 1007
op 16       1000, 1002, 1014, 1015
```

## 11. Repository

```
programs/core/                  our build of Percolator Core (Lake project on percolator-lean)
programs/pad/                   the pad program (Lake project on lean-svm): Pad, Proofs, and Kit with three files of the Lean Solana Kit
networks/                       the addresses of each network
scripts/                        build, local chain, end to end, mainnet
tests/                          LiteSVM, exact model, attack search
sdk/                            TypeScript
keeper/                         TypeScript
app/                            the site (Next.js)
docs/                           the engine's records, the attack search, the site, the local chain, the way to mainnet
build/                          not part of the repository
```

`scripts/raydium.ts` reads Raydium's program and two of its accounts from mainnet into `build/raydium`. The tests and the local chain run
the move on them.

## 12. Proofs and tests

Every build is certified: the compiler checks that the bytecode does what the Lean program says, and writes no file without that. Its
checkers are proven correct in Lean and run as native code. Lean's kernel checks nothing about the single program.

`programs/pad/Proofs` has 319 public theorems about the very functions that the program is compiled from, with no `sorry` and only
Lean's three axioms:

- what moves the curve, divides money or makes a price: the results are the formulas of this file on unbounded numbers. `x * y` does not
  fall (I3), no coin appears or disappears in the numbers of the coin account (I1, I2), I4 and I6 hold. The step from curve to pool loses no
  coin, and the price does not fall.
- the exit price: it is the average at which the vault can end all its contracts on the curve. Contracts that Core ends at a mark that is
  not on the wrong side of it cost the vault nothing but rounding, as long as the exit price is inside its bounds (1 and 10^12).
- the next price: between the mark and the exit price, and it arrives. While somebody has a position it moves by at most a quarter of `step`
  for each slot, never more than Core allows. With accepted terms it takes a long 48 slots or more from its maintenance margin to nothing,
  and a short 38, or 44 with a step of at most 200.
- a sale: it never brings more than the curve pays, and with `extra` it leaves the vault at most the free part of new exposure. Who divides
  it pays no less, as long as Core gets no new price in between.
- a purchase while users are net short: the coins that it leaves with the vault are worth the exposure that it adds, but for the free part.
  It leaves none while the exit price is not above the mark. Who divides it saves no more than the free part of the first piece, and the fee
  on that is larger.
- a fill: what `quote` accepts keeps I3 to I6 and I8. With a new position its side is within the limits, the vault has the initial margin of
  the larger side, and the other side is within three quarters of the band. A fill that only reduces is never cut. The price is never better
  for the trader than the average of the coins, but for what `relief` has paid, and better than the mark only inside the band and by no more
  than the vault can spare.
- `tend`: what it pays into Core keeps I7, its price keeps I8, and what comes back from Core leaves what I8 asks for. The coins that it buys
  back for shorts that have ended cost no more than those are worth at the mark, and they never end the sale.
- the two pots: I9, and I10 from `launch` through every `buy`, `sell`, `quote` and `tend`. The other instructions do not write these two
  numbers, and there is no theorem for that.
- the sell-out and the move: what waits for Raydium and what opens the own pool is together all that the sale has brought, in the proportion
  of `out` to `lp`, and both parts have the price of the curve. With accepted terms the last purchase cannot fail because of that, no more
  than a tenth of the kept coins goes to the vault, and if the vault could pay everybody before it can do so behind it, with no more longs
  than the limits allow. No payment of `sell`, the claims and `tend` touches `aside` (I11). `migrate`, `collect` and `keep` do not change
  what people own, and lose no lamport and no coin of it. A part of `keep` is at most a 512th of each side of the pool, it moves the price
  only towards the one of what waits, and the last one leaves nothing.

`quote`, `migrate`, `collect` and `keep` are proven as whole instructions, `launch`, `buy`, `sell` and `tend` as a whole only for the two
pots, `buy` also for its coins and the last one for the end of the sale, `sell`, `tend` and both claims also for `aside`, and the rest
function by function. What Core, Raydium and the Token program do with a call is not part of the proofs. Core's rules stand in them as
assumptions: its margin, how it books a loss, as many contracts long as short, and no order that reduces more than the taker holds. So does
the rule of the runtime that nobody but the program writes to its accounts.

Tests:

1. Every instruction on LiteSVM with the real Core: success, every refusal, every wrong account.
2. An exact Python model of this file, compared with the program after every step of long random histories.
3. I1 to I8 and I11 after every step.
4. The two pots, the pace of the price, the time of a keeper, and closings outside of Core's band.
5. The move with Raydium's program from mainnet: what both sides get, every refusal, trades there, its fees, and `keep`.
6. An attack search on an exact model, and the attacks it found step by step on the built programs.
7. End to end on a local validator through the SDK, the keeper and the site.

## 13. Open questions

- Whether the vault's earnings may raise the limits (D7).
- Whether `keep` should stay possible for a coin whose holders still want to move (section 4.1): anybody can begin with it after seven days.
- Who runs the keeper on mainnet, and with how much money.
- Audit before other people's money is in it.

## 14. Decisions

| | Decision | Why |
|---|---|---|
| D1 | Lean 4 with lean-svm (`8393f43f`, the revision that Percolator uses) and three files of the Lean Solana Kit v0.2.0 | the program and the proofs about it are one text, and the compiler checks its output. The kit as a whole needs an older lean-svm, so the files are copied and four proofs adapted |
| D2 | Percolator as the risk engine, own deployment with four operations that differ | every new contract comes from a vault, every price from a curve, and the collateral is SOL |
| D3 | SOL as quote and collateral, plain in and out of a wallet | people on Solana have it, and the pools on Raydium are in it. Core refused wrapped SOL because of the rent, so 0.01 SOL covers that (section 5) |
| D4 | Curve and own pool in one account, and three quarters of the sale's money to Raydium | the vault trades on the curve in the same instruction, for as long as the coin exists. And the coin is where everybody else trades |
| D5 | 1% spot fee, half creator and half protocol, on both pools. A perp trade costs the spread, 0.5% per side, all of it for the vault. No funding | the spread pays for what the vault risks. The vault owns the coins behind the longs, so nobody has to be paid for holding the other side |
| D6 | 5% of the supply is the vault's stock | it sells them to open shorts, and they back what longs win |
| D7 | Limits per side: 3% of the coins that are kept for the own pool until it opens, then of the pool's coins, as far as its money buys them at the mark | the attack search |
| D8 | Whoever crashes the price in one sale pays what that costs the vault beyond a free part of 3 bps of x, also a holder with a large bag. Whoever raises it in one purchase pays in the same way, with coins | the attack search |
| D9 | 2x, 3x, 5x; 3x is the default | at 10x a move of 4% to 5% would be enough for a takeover |
| D10 | No admin over a launched coin but for two names | the admin sets terms for later launches, names where the protocol's fees go, and Raydium's record for coins that have not moved |
| D11 | The vault holds the coins of every open long until it ends, and never trades because the price moved | the attack search |
| D12 | The perp price waits in three cases (section 4), the curve never does | the attack search |
| D13 | The mark is the vault's exit price, not the price of the chart | what Core ends there costs the vault nothing, however large it is, if nobody trades in front of it |
| D14 | The mark moves by at most a quarter of `step` in each slot, and new positions wait until it is near (1036) | a keeper has about 9 seconds, however fast the curve moves and however often somebody calls `tend` |
| D15 | Only fees fill the buffer for broke positions and pay for closings outside of Core's band | else somebody could take the money of the curve with own positions that go broke again and again |
| D16 | No new position while the other side has more than three quarters of Core's band | nobody opens what nobody could close |
| D17 | The LP tokens on Raydium are burned, and an address of the pad is the pool's creator | nobody can take that liquidity out, and the creator's fees can go nowhere but into the coin's vault |
| D18 | After seven days without a move anybody may put the money into the own pool, in parts of a 512th | Raydium can change or close, and the money of a coin must not wait for ever. All at once it would pay whoever trades around it |
| D19 | The pool on Raydium has an address of the pad, not the one that Raydium gives to the first pool of a pair | nobody can make it before the move and so stop it |
| D20 | When shorts have ended in Core, one by one or with their market, the vault buys its coins back for what the mark has brought | else its own coins get fewer with every one, and who lets his short die could buy them at the bottom |
