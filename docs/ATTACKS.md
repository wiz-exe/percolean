# The attack search

Can one person with several wallets, who may also be the creator, end with more money than he had? This is how that question was asked,
what it changed in the design, and what is left.

**Core** is the program of Percolator that holds all longs and shorts, and **Core's price** is the price at which it counts them. It follows
the curve, on which the coin itself is traded, by at most a quarter of a **step** in each slot of 0.2 seconds. A step is 2%, 1.5% or 1% for
a coin with 2x, 3x or 5x. **x** is the money of the curve, real and virtual. A **keeper** is a program that sends these prices and closes
positions that run out of margin. Anybody can run one.

## How it works

`tests/attack/model.py` is an exact model of the launchpad and of the parts of Percolator that a trader can reach, in integers, with the
rounding of the programs. An attack is a list of moves with numbers: push the price up or down in steps, open, close a part, let a position
go broke, have it closed or take it over, claim fees, or play one pair of a long and a short after the other. `tests/attack/search.py` plays
the list from a given start, closes everything at the end and counts the money. Then it changes the list at random and keeps what is better,
some hundred to some thousand times. The search is no proof. It finds only what its moves can say.

The starts: prices from the launch to 250 times the first price, just before the end of the sale, while the coin waits for Raydium and after
the move. Coins with 2x, 3x and 5x, with and without other people at the limits, with their margin thin or fat, with full pots of fees, with
Core's price behind the curve, with positions from the first minutes, with a bag of coins. With a keeper that is there at once, one that
comes late, and none, and with somebody who trades the coin's two pools against each other or nobody. `tests/attack/test_attacks.py` sends
the best lists to the built programs on LiteSVM, and both must end with the same numbers.

```
python tests/attack/run.py best   out.jsonl      # the best attack from every start
python tests/attack/run.py early  out.jsonl      # somebody with an old long or short, against closing it
python tests/attack/run.py holder out.jsonl      # somebody with a bag, against selling it
python tests/attack/run.py terms  out.jsonl      # a short search under random terms that the program accepts
```

The rules were also attacked by hand. What that found is in the lists below too.

## What it changed

| What somebody did | What the program does |
|---|---|
| The vault bought and sold to follow the price. Pushing it up and dropping it earned 1% to 9% of the money used, and a third with old positions | the vault holds the coins of every long until it ends, and never trades because the price moved |
| Close a long at Core's price while the curve is already far below it | a close never gets a better price than the curve gives for its coins, and whoever sells so much that the vault loses by it pays for that |
| Let one long after the other go broke in sales that each cost nothing extra. Every one was paid at the curve's last price, and its coins brought less. At 5x that was 6.5% of x in two minutes, also with a keeper at work | Core's price follows the price at which the vault could end everything it holds. Who opens a long has paid for the way back before he can go broke |
| Push the curve and open a position before Core's price is there | a new position is refused while Core's price is more than four steps behind |
| Open a long and a short, move the price and let one of them go broke for more than its margin. At 3x and 5x the market paid up to 4% of x in every round if the keeper came two seconds late | Core's price moves at most 0.5%, 0.375% or 0.25% in a slot, and only a pot that is filled by fees pays what a broke position owes |
| Leave a broke position open until the price comes back | a price by which the vault would gain waits while losers owe it more than 0.15% of x |
| Open early, push the price up a hundred times and be paid by a vault that is worth less than the gain | the price waits while the longs would be more than 12% of the coins that the curve has at the next price |
| Push the curve far above Core's price, so that 12% of its money is much for a moment. An old long won up to 2.8% of x by it | the 12% are counted at the price that Core would get. How far the curve is pushed does not matter |
| Take all of the early limit while coins cost little, and have a long of 14% of the pool later | before the pool opens the limit counts the coins that it will have, and later no more coins than its money can buy at Core's price |
| Open a position whose closing Core would refuse, because the other side is so large that the curve's price for it is further from Core's price than Core allows | such a position is refused, and for one that has grown into it a second pot of fees pays the difference |
| Buy a little in front of such a closing, so that the curve is a unit above Core's price and the pot pays nothing. That kept somebody in for 50 slots | the pot pays as long as the curve is not more than four steps ahead of Core's price |
| Launch a coin with terms that make trading cheap, leverage high or the pool small, and win from the vault round after round | the program accepts only terms with at most 5x, limits of 3%, only fees of which 50 bps do not come back to the creator, a pool that needs the coins kept for it, and steps of at most a twelfth of the maintenance margin |
| Take the vault's margin out of Percolator with the sale of a large bag | the margin of the larger side always stays, and a price that needs more money than the vault has waits |
| Sell many coins until the curve is at a low Core price, open the largest short there, buy back in the same transaction and let the short go broke. The vault had sold its own coins at the bottom. With a tenth of the supply and 20 SOL in the coin's pool that brought 1.95 SOL in eight rounds | a purchase that raises the price further than Core's price has followed, while users are net short, leaves as many coins with the vault as that costs it. And when shorts have ended in Core, one by one or with the whole market, the vault buys its coins back for what Core's price has brought |

## The terms

The admin can set other terms for later launches, and the rules of the vault protect only a coin whose terms fit them. So the search also
ran with 1,000 random terms that the program accepts, half of them with a keeper that comes 4 prices late. Nobody won anything
in a coin with at least 3 SOL in its own pool. In four smaller ones the attacker won up to 0.09 SOL around the move: the price of a pool on
Raydium, 0.15 SOL, comes out of the coin's money there. So terms have to raise far more than that.

## What is left

No rule removes these. SPEC.md, section 8, says what each of them means for a trader. The numbers are those of the first configuration. Only
those of 'In front of Core' and 'A short that nobody takes over' were measured with a spot fee of 0.7% and on another curve.

- **Alone.** Nothing pays for somebody who is alone in the market and opens new positions, as long as a keeper is at most 8 slots late. A
  long and a short from the first minutes cost their owner money. Somebody with one of them can save up to 0.05% of x against closing it in
  parts, 0.03 SOL when the price has risen 150 times.
- **The keeper is late or missing.** If others have filled the pot of fees, one person with a long and a short can let one of them go broke
  and have the other paid by the pot. With a keeper who comes 24 slots late that was 0.03% of x at 2x and 0.01% at 3x. At 5x one person
  alone can lift the price slowly until his largest short is broke and its debt ends the market, and sell into the purchase with which the
  vault gets its coins back. That works if the keeper comes more than 32 slots late. He wins 0.06% of x, 0.012 SOL at the end of the sale,
  and the holders lose 0.16%. Anybody can open the market again, so without a keeper it can be repeated.
- **Against other people.** Somebody can push the price of a small coin until other people's leveraged positions are closed. He wins 70% to
  90% of what they lose, and the holders lose at most 0.05% of x. Against shorts at the limit with three times their initial margin it was
  3.9% of x at 2x, 2.5% at 3x and 1.5% at 5x after the sale, 0.8, 0.5 and 0.3 SOL at its end, with half to a quarter of x as money. Just
  before the end it was 0.7%, 0.5% and 0.3%, and up to three times the first price nothing. Against longs alone it was 0.4% at 5x with
  thin margins, else nothing. No rule of a launchpad removes that: leverage on a small coin can be squeezed.
- **In front of Core.** When a large old position is broke and no keeper has taken it over, somebody can open one on the other side and let
  Core close the broke one in the same transaction. A part of the new one ends with the broke one, at Core's price, and he got a better one.
  That brought 0.02% of x when the broke side had 3.5% of the curve's coins, 0.16% with 9% and 0.42% with 17%. It works once for each broke
  position.
- **A short that nobody takes over.** When longs have more than about 4% of the curve's coins, closing a short costs a keeper more than the
  fee of a takeover brings, however quick he is. So a losing short ends when it is broke, and as many contracts of the longs end with it.
  Somebody who holds as many coins as his short is large wins by that in a fast rise: 0.3% of x when other people took the price up by 38%.
  With a price that goes up or down at random it was 0.04% on average. If he moves the price himself he loses.
- **Selling a bag.** Somebody who sells many coins anyway can win a little with a long that goes broke in his own sale. During the sale it
  was up to 0.1% of x with half of all sold coins, 0.03, 0.07 and 0.11 SOL at 2x, 3x and 5x, and up to 0.15 SOL without a keeper. The
  holders pay it. After the move it is at most 0.01 SOL, the first money of the pot of fees.
- **Seven days without Raydium.** If nobody moves the coin, what waits goes into its own pool in parts of a 512th. Somebody who trades
  around every part wins by it only when the price is more than about 37 times that at the end of the sale.
- **The vault's own coins.** The vault sells them for shorts and buys them back when shorts end, also broke ones and those of a market that
  has ended. It pays no more than Core's price has brought. If the curve is above that price it gets fewer coins back, and there is less
  room for shorts from then on.
- **Nobody runs a keeper.** Then nobody closes a broke position in time. What it owes more than the pot of fees has is missing for the
  winners of this market: it ends, and they get a part of their gain. If shorts were broke, the vault buys back the coins that it sold for
  them at Core's price and pays what they still owe, up to about 0.2% of x. That is why a keeper has to run from the first minute.
- **Holding the limits full.** It brings no money, but it keeps others out for little: one long from the first minutes that nobody closes,
  with 0.008 to 0.021 SOL of margin, later closes both sides to everybody else.
