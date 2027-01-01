# The local chain

A Solana chain on your own computer, with both programs, Raydium, play money and test wallets. Nothing in it reaches a public network.
`networks/local.json` says where it is. The scripts, the keeper and the site all read that file.

It needs Windows with Ubuntu in WSL, there the Solana tools for the user `root`, `npm install` in the folder of the project, and both
programs in `build/` ([README.md](../README.md) says how).

Two programs of others come from mainnet: Metaplex Token Metadata, which keeps the names of coins, and Raydium, where sold out coins go.
The first start reads Metaplex. Raydium's program, its record with the fees of our pools and the account that gets its price for a pool are
read by this:

```
node scripts/raydium.ts
```

They land in `build/raydium` and are not in the repository. What is there stays. To get a newer Raydium, delete the folder first.

## Start

In the folder of the project, in PowerShell or in Git Bash:

```
wsl -d Ubuntu -u root bash scripts/local/up
node scripts/local/setup.ts
```

`up` starts a validator in WSL and waits until it makes blocks. `setup.ts` makes the config of the launchpad with the reserve in Core's
vault and a lookup table, which makes transactions smaller, and fills the wallets ann, ben, cat and keeper up to 1,000 SOL. The address of
the table goes into `networks/local.json`. Both can run again at any time and leave alone what is there.

| | |
|---|---|
| RPC | `http://127.0.0.1:8899`, the websocket is on 8900 |
| Other ports | the faucet on 8901, gossip on 8902, the rest from 8909 to 8959, and the first free UDP port from 8000 on |
| Files in WSL | `/root/percolean`: the chain in `ledger/`, the process id in `validator.pid`, the output in `validator.log` |
| Test keys | the seed of a key is sha256 of `percolean local <name>`. `admin` owns the launchpad and all SOL, `treasury` gets the fees |
| What it takes | almost two cores, up to 1 GB of memory, 5 GB of disk in an hour and 25 GB at most |

Its validator is version 4.0.2. Rent is 6,960 lamports for a byte there and 2,575 on mainnet, so new accounts cost more here.

## The story

```
node scripts/e2e.ts
```

It launches a coin with a name and a first buy, trades longs and shorts against it, lets the keeper work, closes, withdraws and claims the
fees. Then it buys the coin out, trades in the coin's own pool, moves the coin to Raydium, trades there, fetches the fees from there and
levels the two pools. A second coin moves with its last buy. In the end it reads everything back and compares the vaults with the books.

After each transaction all accounts and wallets must be what the SDK computed, to the last unit. It prints the size and the compute units
of every transaction, and stops with an error at the first difference.

Every run launches new coins with new wallets. No other keeper may run at the same time, its prices would come in between.

## Keeper and site

Without a keeper the price for longs and shorts moves only when somebody trades. `setup.ts` writes its key file into `local/`.

```
KEEPER_KEY=local/keeper.json node keeper/main.ts --network local                  # Git Bash
$env:KEEPER_KEY = "local/keeper.json"; node keeper/main.ts --network local        # PowerShell
npm run site
```

The site is on http://localhost:3000. On this chain it offers a test wallet that needs no extension, and a button that gives the
connected wallet 100 SOL. All coins of a sale cost 81 SOL.

## Stop

```
wsl -d Ubuntu -u root bash scripts/local/down
```

It stops only the validator that `up` started. The chain stays, and `up` goes on with it.

A chain keeps the programs that it began with. After a new build `up` says so, and a new chain takes them: `down`, then `up new`,
then `setup.ts`. The old coins are gone after that.

## When something is wrong

- **Another program uses these ports.** Choose another port for `rpc` in `networks/local.json`.
- **`wsl` answers with an error like `0x8007274c` or `E_UNEXPECTED`.** This happens when the computer has too much to do. Try again.
- **A request hangs.** When the computer has much to do, some new connections from Windows into WSL get no answer. The scripts
  ask again. If the keeper ends at its start, start it again.
- **The chain does not answer any more.** WSL was stopped or started again. `up` goes on where the chain was.
- **An old coin has no trades.** The node keeps the transactions of about the last five hours. The coins and all positions stay.
