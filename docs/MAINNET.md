# Mainnet

From an empty `networks/mainnet.json` to an open site, in this order. Every command runs in the folder of the project, after `npm install`.

| Step | What it needs |
|---|---|
| 1. Keys | a wallet for the fees of the protocol, which has some SOL |
| 2. Build and test | WSL or Linux, up to 90 minutes for two builds |
| 3. Deploy | 0.79 SOL |
| 4. Keeper | about 1 SOL, a node of your own, the Pro plan of Vercel |
| 5. Try it | what one coin and one long cost |
| 6. Give the programs away | a multisig, or nobody |
| 7. Open the site | one commit |

## 1. Keys

```
node scripts/mainnet/keys.ts <the wallet that gets the fees of the protocol>
```

It makes four keys in `percolean-keys` in your home folder. `PERCOLEAN_KEYS` names another folder. The addresses of the two programs, of the
deployer as `admin` and of the wallet for the fees as `treasury` go into `networks/mainnet.json`. The fees arrive in this wallet as plain
SOL. Take a wallet of your own and not an address at an exchange. Step 3 refuses the deployer itself and a wallet that was never used, so
send something to a new one first.

| Key | What it can do |
|---|---|
| `pad`, `core` | nothing after the deployment. They only decide the addresses of the two programs |
| `deployer` | pays for the deployment, can replace both programs until step 6, and stays the admin after it |
| `keeper` | pays for the transactions of the keeper and holds the SOL with which it takes over positions |

- Copy the folder to a place that is not connected to anything. Nobody can restore a key.
- Do not show the addresses of the programs to anybody before step 3, and do not push `networks/mainnet.json`. Whoever sends SOL to one of
  them stops the deployment. Then take the key file of that program out of the folder and do this step again. A new `core` also needs a new
  build of the launch program (step 2), a new `pad` does not. What is paid already stays with the deployer.

## 2. Build and test

The addresses of Core and of the admin are fixed in the launch program, so mainnet has a build of its own, and new keys need a new one. On
Windows in PowerShell, and on Linux without the first five words:

```
wsl -d Ubuntu -u root bash scripts/build.sh core
wsl -d Ubuntu -u root bash scripts/build.sh pad mainnet
wsl -d Ubuntu -u root sha256sum build/percolean_core.so build/mainnet/percolean_pad.so
```

Both builds give the same bytes every time and on every computer. Build them a second time and compare. Then write the two sums into
`sha256` of `networks/mainnet.json`. The deployment refuses any other file, and a build for other keys.

With `PERCOLEAN_NETWORK=mainnet` the tests of the programs, which [README.md](../README.md) sets up, run on exactly these files:

```
PERCOLEAN_NETWORK=mainnet .venv/bin/python tests/test_model.py                          # Linux
PERCOLEAN_NETWORK=mainnet .venv/Scripts/python tests/test_model.py                      # Git Bash
$env:PERCOLEAN_NETWORK = "mainnet"; .venv\Scripts\python.exe tests\test_model.py        # PowerShell
```

So do `test_refusals.py`, `test_accounts.py`, `test_margin.py`, `test_pots.py`, `test_end.py`, `test_move.py`, `test_story.py`,
`test_open_hand.py` and `attack/test_attacks.py`. The move of a coin needs Raydium's program. `node scripts/raydium.ts` reads it from
mainnet into `build/raydium`.

## 3. Deploy

```
node scripts/mainnet/deploy.ts
```

Every coin goes to Raydium with the same record of fees. The script reads it first, and again before it writes the config. It stops if the
record is not as the terms expect it: 0.03% for the pool, 0.97% for the coin of which Raydium keeps 5%, new pools are allowed, and one costs
at most 0.2 SOL.

Then it says how much SOL to send to which address and waits for it. It deploys Core and the launch program, makes the config, pays a
reserve of 0.01 SOL into Core's vault, makes the lookup table, and reads everything back. That takes four minutes, and six with a node that
allows one transaction in a second. If it stops or the window is closed, start it again. It goes on where it was, and what is on the chain
already is not paid twice.

| What | SOL |
|---|---|
| Core, 212,536 bytes | 0.548 |
| the launch program, 78,080 bytes | 0.202 |
| config, lookup table, Core's vault and its reserve | 0.015 |
| fees of about 310 transactions | 0.002 |
| what it asks for beyond that, and leaves at the deployer | 0.016 |

Most of it is the rent of the accounts, at 2,575 lamports for a byte, and it does not come back. The script asks the chain for the rent, so
its number is the right one.

The public node of Solana is slow and refuses much. With `MAINNET_RPC` the scripts ask your own. They never print its address.

```
MAINNET_RPC="<your node>" node scripts/mainnet/deploy.ts                                                    # Git Bash
$env:MAINNET_RPC = "<your node>"; node scripts/mainnet/deploy.ts                                            # PowerShell
```

## 4. Keeper

Without a keeper the price for longs and shorts moves only when somebody trades, and nobody closes a broke position. It has to run before
the first coin. It also sends a coin to Raydium if the last buy did not do it, fetches the fees from there, and levels the two pools of a
coin when their prices are so far apart that it pays.

Send SOL to the address of the key `keeper`. 0.2 SOL is enough to begin. A transaction costs about 0.000007 SOL, and a coin whose price
moves all the time 0.03 SOL an hour. The rest is the margin for the moment in which the keeper takes over a position: 0.30 SOL for the
largest one at 2x when a coin is sold out, and more when it grows. With less it takes smaller pieces. The log says when it runs out.

**On a computer that is always on:**

```
KEEPER_KEY=~/percolean-keys/keeper.json KEEPER_RPC=<your node> node keeper/main.ts --network mainnet        # Git Bash

$env:KEEPER_KEY = "$HOME\percolean-keys\keeper.json"                                                        # PowerShell
$env:KEEPER_RPC = "<your node>"
node keeper/main.ts --network mainnet
```

**On Vercel, in the project of the site:** `app/vercel.json` asks for `/api/keeper` in every minute, and each time it works for 130 seconds,
so that two of them overlap. That needs the Pro plan, on the free one the deployment fails. Set these for Production and deploy again:

| Setting | |
|---|---|
| `KEEPER_KEY` | the content of the key file, 64 numbers |
| `CRON_SECRET` | at least 16 random letters and digits. Vercel sends it, and nobody else can start the keeper |
| `KEEPER_RPC` | a quick node near the function (`iad1`), with a key of its own. Without it the one of the site, `RPC_URL` |

With the node of the site, whoever floods the site also stops the keeper.

```
vercel env add KEEPER_KEY production --sensitive < ~/percolean-keys/keeper.json                              # Git Bash
cmd /c "vercel env add KEEPER_KEY production --sensitive < %USERPROFILE%\percolean-keys\keeper.json"         # PowerShell
node -p "crypto.randomBytes(32).toString('hex')" | vercel env add CRON_SECRET production --sensitive
vercel env add RPC_URL production --sensitive
```

It works there only when the site is open, so step 5 needs the keeper on a computer. Vercel can leave out a call, and then nobody is at work
for up to 49 seconds. A second keeper on a computer closes that gap. Both can use the same key.

## 5. Try it

The project of the site on Vercel has `app` as its root directory. Set `NEXT_PUBLIC_NETWORK` to `mainnet` there, without it the site is
built for the local chain, and `RPC_URL` to your node, both for Production and for Preview. It also needs a place for the pictures of coins.
[SITE.md](SITE.md) has all settings.

The site stays closed while `table` is empty in the `networks/mainnet.json` of the branch `main`. So push the filled file to another branch
first. Vercel builds a preview of it that only you can open. It has the storage and the address of the real site, so a coin that you launch
there is a real one and keeps its picture. Start the keeper on your computer.

```
git switch -c try
git add networks/mainnet.json
git commit -m "The programs are on mainnet"
git push origin try
```

Launch a coin with a small first buy, open a long and a short, close them, sell, and take the money out of the portfolio. All of this is on
the real chain, and the coin will be on the site when it opens.

The move to Raydium needs a coin that is sold out, and whoever buys all of it pays 80.8 SOL. `node scripts/e2e.ts` does the whole life of a
coin on the [local chain](LOCAL.md), with the same program of Raydium.

## 6. Give the programs away

Until now whoever has the key of the deployer can replace both programs and take everything that is in them.

Two scripts need this right, so run them first. One writes on the chain where to report a hole, the other from which commit on GitHub both
programs are built. An hour later the same command tells whether explorers call them verified.

```
node scripts/mainnet/security.ts
node scripts/mainnet/verify.ts <commit>
```

Then choose one of these two. The script does not ask again, and neither can be taken back with it.

**A multisig**, for example with [Squads](https://squads.so): a mistake can still be repaired, and one stolen key is not enough to take the
money. Take the address of the vault, not that of the multisig itself, and send a little SOL to it first. The script refuses an address that
can never sign or was never used.

```
node scripts/mainnet/authority.ts <the address of a multisig's vault>
```

**Nobody**: the programs stay as they are for ever, with every mistake in them.

```
node scripts/mainnet/authority.ts nobody
```

The admin stays with the key of the deployer. He can set the terms of later launches within narrow limits, the wallet for the protocol's
fees, and the record of Raydium with the fees of the pools that are made from then on. He can change nothing else in a coin that exists.
Keep this key offline.

## 7. Open the site

Bring the branch `try` into `main` and push. The site builds itself again and is open.

Each function counts the visits of an address for itself, so the limits of the site hold up one visitor and not a crowd. In the project on
Vercel, under Firewall, add a rule that limits how often one address may ask: 1,200 times a minute for paths that begin with `/api/` or
`/coin/`, and 20 times a minute for `/api/coin`. Under Billing set a spend limit, and at the node a limit for its key.

## The fees of the protocol

They wait in every coin, and those of the trades on Raydium wait there, until somebody sends them to the wallet from step 1. Anybody may do
that. With this script the key `keeper` pays:

```
node scripts/mainnet/fees.ts
```

It fetches them from Raydium first. It leaves out the coins that owe less than 0.01 SOL, or than the number of SOL behind the command.

## Later changes

A new program needs the signature of whoever may change it. For the deployer `deploy.ts` does it: put the new sum into
`networks/mainnet.json` and run it again. A multisig signs an upgrade from a buffer that somebody has filled before.

- An upgrade must not change the accounts of coins that exist. `tests/test_layout.py` knows the layout.
- Every coin keeps the terms with which it was launched, also with a new program.
- Raydium can change its program, its fees and its price for a pool without asking anybody. A sold out coin that Raydium does not take goes
  on in its own pool, and after a week the keeper puts the rest of its money into it, in small parts.
