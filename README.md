# percolean

Launch a coin on Solana. Long it or short it from the first minute.

percolean is a launchpad in which every coin comes with its own perpetual market. Whoever launches a coin picks 2x, 3x or 5x, and as soon as
people have bought it anybody can open a leveraged long or short on it, without an expiry date. Everything is paid in SOL. Both programs are
written in Lean 4. With every build the compiler checks that the Solana bytecode does what the Lean program says.

Site: [percolean.dev](https://percolean.dev)

## How it works

- **A coin is sold on a curve.** One billion coins, 28 SOL for all of them at the start and 407 SOL when the curve is sold out. Until then
  people have put in 80 SOL.
- **Then most of that moves to Raydium,** where wallets and other programs find the coin: 60 SOL into a pool there, and 20 SOL into a pool
  of its own, where longs and shorts go on. Nobody can take either of them out. The own pool has no instruction for that, and the LP tokens
  of the other one are burned.
- **A vault takes the other side of every perp trade.** Someone opens a long of 10,000 coins, and in the same instruction the vault buys
  10,000 coins on the curve and holds them until the long ends. So the vault earns the spread and does not bet on the price, and demand for
  longs moves the chart like demand for the coin.
- **Percolator does the risk.** This engine by Anatoly Yakovenko holds all collateral, margins and positions, and closes what is broke. A
  user has one portfolio with cross margin for up to eight markets. Every coin has its own market and its own vault, so a market that fails
  does not touch the others. But a loss in one coin can take the margin of a position in another one.
- **The price for longs and shorts is slower than the chart.** It is the price at which the vault could end all its contracts on the curve,
  and it needs at least 30 seconds at 2x and 60 at 5x to double or to halve. So there are about 9 seconds to take over a position before it
  is worth nothing. Behind a large trade a new position has to wait, and sometimes a closing too.
- **Whoever moves the price far in one trade pays for it.** A sale while others are long, or a purchase while others are short, that would
  cost the vault more than a small free part pays the difference.
- **Fees pay for broke positions.** What a position that went broke still owes comes from an account of fees, which starts with 0.01 SOL. If
  that is empty, the longs and shorts of this coin end and the winners get less. Behind broke shorts the vault can lose up to about 0.2% of
  the money in the curve, and if it has nothing else the last sellers lack that.

| | |
|---|---|
| Spot fee | 1%, half for the creator and half for the protocol. On Raydium each of them gets 0.46% and the rest stays there |
| Perps | 0.5% spread per side, all of it for the vault, no funding. Taking over a position below its maintenance margin brings 4% of it, out of that margin |
| Open longs, open shorts | each up to 1.47 million coins until the coin's own pool opens, then up to 3% of the coins in it |
| Vault | 5% of the supply |
| Collateral | SOL |

No instruction gives anybody power over the money of a launched coin. The admin only sets the terms of later launches, names the account for
the protocol's fees and chooses which of Raydium's tables of fees the next pools get. But both programs can be upgraded, and whoever holds
that right can replace them, and with them every promise made here. The same goes for Raydium and the pool there.

[SPEC.md](SPEC.md) has every rule, number and account, and the risks that belong to the design.

## Status

On mainnet since 1 January 2027, at the addresses in [networks/mainnet.json](networks/mainnet.json). The file also has the sha256 of both
programs, and `scripts/build.sh` gives the same bytes on every computer. The right to change them is still with the key that deployed them.

Not audited. Trade what you can afford to lose.

Percolator calls itself research software, and the launchpad is new. A keeper has to run at all times, a program that sends prices and
closes positions that run out of margin. Anybody may run one, it is in [keeper](keeper). Somebody with enough money can move the price of a
small coin against the leveraged positions of others. What that costs, and what else can go wrong, is in [SPEC.md](SPEC.md), section 8.

## What is here

| | |
|---|---|
| [programs/pad](programs/pad) | the launchpad: launch, curve and pool, vault, matcher and price source, the move to Raydium |
| [programs/core](programs/core) | our build of Percolator Core. One of its operations also takes SOL, and three are narrower than upstream |
| [sdk](sdk) | TypeScript: addresses, instructions, reads, and the exact result of an action before it is sent |
| [keeper](keeper) | sends prices, takes over positions that run out of margin, closes broke ones, moves coins that are sold out |
| [app](app) | the site, Next.js |
| [tests](tests) | both programs on LiteSVM, which is Solana in one process, an exact model beside them, and a search for attacks |
| [scripts](scripts) | build, local chain, one coin from launch to claim, deployment |
| [networks](networks) | the addresses of each network |
| [docs](docs) | the engine's records, the attack search, the site, the local chain, the way to mainnet |

## Build and test

Node 22.18 or later, Python 3.12 or later and, for the programs, Linux or WSL with [elan](https://github.com/leanprover/elan) and 6 GB of
free memory. The launchpad takes up to 12 minutes, the core up to 35. The first time each of the two also builds the compiler, which takes
about half an hour more.

```
bash scripts/build.sh pad
bash scripts/build.sh core
bash scripts/build.sh proofs                # every proof about the launchpad
```

Both programs land in `build/`, where the tests look for them.

```
npm install
node scripts/raydium.ts                     # Raydium's program from mainnet, for the tests of the move
python -m venv .venv
.venv/bin/pip install -r tests/requirements.txt

.venv/bin/python tests/test_story.py        # one coin from launch to close
.venv/bin/python tests/test_model.py        # random histories against the exact model
npm test                                    # SDK, keeper and site
```

On Windows the folder is `.venv/Scripts` and not `.venv/bin`.

[docs/LOCAL.md](docs/LOCAL.md) starts a chain on your own computer with both programs, play money and test wallets, and the site on top of
it.

## Check what is on mainnet

The explorer says from which commit both programs are built, and with which command everybody can repeat it:
[launchpad](https://explorer.solana.com/address/Ftu4qfmHuaCiL3edJbx21QQG7P4iZeaEXApJg1u8KTLB/verified-build),
[core](https://explorer.solana.com/address/9dY6mvKc2Douq8DwpLtu7rdurYsagsrs2LTHgjRu2q2/verified-build).

[solana-verify](https://github.com/solana-foundation/solana-verifiable-build) builds a program in a container and compares it with the one
on the chain. That needs Docker, 8 GB of memory and about an hour. At the end it asks whether to write something on the chain, and the
answer is `n`. It leaves out the zeros at the end of a program, so its sums are not those of
[networks/mainnet.json](networks/mainnet.json).

All that it can run is `cargo build-sbf`. So the two crates here are empty, and cargo calls [scripts/lean-ld](scripts/lean-ld) as their
linker, which builds the Lean sources with `scripts/build.sh`.

## Thanks

[Percolator](https://github.com/aeyakovenko/percolator-lean) and [lean-svm](https://github.com/aeyakovenko/lean-svm) by Anatoly Yakovenko,
[Lean Solana Kit](https://github.com/Lean-Client/lean-solana-kit) by MidTermDev. [NOTICE](NOTICE) says which parts come from where.
