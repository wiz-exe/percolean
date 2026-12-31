# The attack search

Can one person with several wallets, who may also be the creator, end with more money than he had? This is how that question was asked,
what it changed in the design, and what is left.

## How it works

`tests/attack/model.py` is an exact model of the launchpad and of the parts of Percolator that a trader can reach, in integers, with the
rounding of the programs. An attack is a list of moves with numbers: push the price up or down in steps, open, cut, let a position die,
bury it, take it over, claim. `tests/attack/search.py` plays the list from a given start, closes everything at the end and counts the money.
Then it changes the list at random and keeps what is better, some hundred to some thousand times. The first lists are attacks that were
found by thinking.

The starts: prices from the launch to 150 times the first price, all three tiers, with and without other people at the limits, with
their margin thin or fat, with a mark that lags behind the curve, with positions from the first minutes, with a bag of coins, with a
keeper and without one. `tests/attack/test_attacks.py` sends the best lists to the built programs on LiteSVM, and both must end with
the same numbers.

```
python tests/attack/run.py best   out.jsonl      the best attack from every start
python tests/attack/run.py early  out.jsonl      somebody with an old long or short, against closing it
python tests/attack/run.py holder out.jsonl      somebody with a bag, against selling it
```

## What it changed

| What the search did | What the program does now |
|---|---|
| The vault bought and sold to follow the price. Pushing it up and dropping it earned 1% to 9% of the money used, and a third with old positions | the vault holds the coins of every long until it ends, and never trades because the price moved |
| Close a long at the mark while the curve is already far below | a sale pays what it adds to the vault's risk, but for a free part |
| Let the long die in many small sales inside that free part. At 5x that was worth 3.5 bps of the curve's money, every 45 seconds | the free part is 10 bps of the curve's money and not 15 |
| Leave a broke position open until the price comes back | the price waits while losers owe the vault more than 15 bps of the curve's money |
| Open early, push the price up a hundred times and be paid by a vault that is worth less than the gain | the price waits while the longs would be worth more than 12% of the curve's money |
| Take the vault's margin out of Percolator with the sale of a large bag | the margin of the larger side always stays, and a price that needs more money than the vault has waits |

## What is left

x is the money of the curve, real and virtual.

- **Alone, with a keeper.** Nothing. In 168 searches from 42 starts no attack brought a cent, as the creator or not. With a long and a short from the first minutes
  the best end still loses $5.86.
- **Alone, and nobody closes broke positions.** Nothing at 2x and 3x. At 5x the creator can win 0.1% of x, and it costs the vault 0.3%. That
  is why a keeper has to run from the first minute. Anybody can be one.
- **Against other people.** Somebody with much money can push the price of a small coin until other people's leveraged positions are taken
  over. The best one won 2.9% of x, and the others lost 3.9%. The vault lost nothing. No rule of a launchpad removes that: leverage on a
  small coin can be squeezed.
- **Selling a bag.** Somebody who sells many coins anyway can add a long that dies in his own sale. At 5x that brings up to 18 bps of x,
  at 3x up to 3, at 2x up to 1. It works once for each bag.
- **An old long.** From a price of 60 times the start on, pushing the price up before closing can bring more than closing in parts, up to
  2.8% of x. The coins that the vault holds for that long pay for it.
