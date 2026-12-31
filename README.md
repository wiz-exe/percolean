# percolean

Launch a coin on Solana. Long it or short it from the first minute.

percolean is a launchpad in which every coin comes with its own perpetual market. Whoever launches a coin picks 2x, 3x or 5x, and
in the next slot anybody can open a leveraged long or short on it, without an expiry date. Both programs are written in Lean 4 and
compiled to Solana bytecode with a certificate that Lean's kernel has checked.

Site: [percolean.dev](https://percolean.dev)

## How it works

- **A coin is sold on a curve.** One billion coins, $2,978 for all of them at the start and $43,745 when the curve is sold out. After
  that the coin trades in a pool in the same account. Nothing migrates, and nobody can take the pool out.
- **A vault takes the other side of every perp trade.** Someone opens a long of 10,000 coins, and in the same instruction the vault
  buys 10,000 coins on the curve and holds them until the long ends. So the vault earns the spread and does not bet on the price,
  and demand for longs moves the chart like demand for the coin.
- **Percolator does the risk.** Toly's engine holds all collateral, margins, positions and liquidations. A user has one portfolio with
  cross margin for up to eight markets. Every coin has its own market and its own vault, so a market that fails does not touch the
  others.
- **Whoever crashes the price pays for it.** A sale that would cost the vault more than a small free part pays the difference.

| | |
|---|---|
| Spot fee | 1%: 40% vault, 30% creator, 30% protocol |
| Perps | 0.5% spread per side. No funding, no other fee |
| Open longs, open shorts | each up to 3% of the coins that the curve still has |
| Vault | 5% of the supply |
| Collateral | USDC |

Nobody has power over a launched coin. The admin key only sets the terms of later launches.

[SPEC.md](SPEC.md) has every rule, number and account, and the risks that belong to the design.

## Status

Not audited. Trade what you can afford to lose.

Percolator calls itself research software, and the launchpad is new. A keeper has to run at all times. Anybody may run one, it is in
[keeper](keeper).

## What is here

| | |
|---|---|
| [programs/pad](programs/pad) | the launchpad: launch, curve and pool, vault, matcher and price source |
| [programs/core](programs/core) | our build of Percolator Core. Three of its operations are narrower than upstream |
| [sdk](sdk) | TypeScript: addresses, instructions, reads, and the exact result of an action before it is sent |
| [keeper](keeper) | sends prices, takes over thin positions, closes broke ones |
| [app](app) | the site, Next.js |
| [tests](tests) | both programs on LiteSVM, an exact model beside them, and a search for attacks |
| [docs](docs) | the engine's records, the site, the local chain |

## Build and test

Node 22.18 or later, Python 3.12 or later and, for the programs, Linux or WSL with [elan](https://github.com/leanprover/elan).

```
bash scripts/build.sh pad
bash scripts/build.sh core
```

Both land in `build/`. The compiler writes a program only if Lean has checked the certificate for its bytecode.

```
npm install
python -m venv .venv
.venv/bin/pip install -r tests/requirements.txt

.venv/bin/python tests/test_story.py        one coin from launch to close
.venv/bin/python tests/test_model.py        random histories against the exact model
npm test                                    SDK, keeper and site
```

[docs/LOCAL.md](docs/LOCAL.md) starts a chain on your own computer with both programs, play money and test wallets, and the site on
top of it.

## Thanks

[Percolator](https://github.com/aeyakovenko/percolator-lean) and [lean-svm](https://github.com/aeyakovenko/lean-svm) by Anatoly
Yakovenko, [Lean Solana Kit](https://github.com/Lean-Client/lean-solana-kit) by MidTermDev. [NOTICE](NOTICE) says which parts come from
where.
