# The local chain

A Solana chain of our own on this computer, with both programs, Metaplex Token Metadata, play money and test wallets. Nothing in it
reaches a public network. `networks/local.json` says where it is. The scripts, the keeper and the site all read that file.

## Start

In the folder of the project, in PowerShell or in Git Bash:

```
wsl -d Ubuntu -u root bash scripts/local/up
node scripts/local/setup.ts
```

`up` starts a validator in WSL and waits until it makes blocks. `setup.ts` makes USDC, the config of the launchpad and a lookup
table, writes their addresses into `networks/local.json`, and fills the wallets ann, ben, cat and keeper with 100 SOL and 10,000
USDC. Both can run again at any time and leave alone what is there. `npm install` in the folder of the project comes first.

| | |
|---|---|
| RPC | `http://127.0.0.1:8899`, the websocket is on 8900 |
| Other ports | the faucet on 8901, gossip on 8902, the rest from 8909 to 8959, and the first free UDP port from 8000 on |
| Files in WSL | `/root/percolean`: the chain in `ledger/`, the process id in `validator.pid`, the output in `validator.log` |
| Test keys | the seed of a key is sha256 of `percolean local <name>`. `admin` owns the launchpad, `usdc` makes dollars |
| What it takes | almost two cores, up to 1 GB of memory, 5 GB of disk in an hour and 25 GB at most |

## The story

```
node scripts/e2e.ts
```

It launches a coin with a name and a first buy, trades longs and shorts against it, lets the keeper run once, closes, withdraws,
claims the creator's fees and reads everything back. After each transaction all accounts must be what the SDK computed, to the last
unit. At the end it prints the size and the compute units of every transaction. It stops with an error at the first difference.

Every run launches a new coin with new wallets. No other keeper may run at the same time, its prices would come in between.

## Keeper and site

`setup.ts` writes the key file of the keeper into `local/`. Without a keeper the price for Core moves only when somebody trades.

```
KEEPER_KEY=local/keeper.json node keeper/main.ts --network local                  # Git Bash
$env:KEEPER_KEY = "local/keeper.json"; node keeper/main.ts --network local        # PowerShell
npm run site
```

On this chain the site shows a button that gives test money to the wallet of the visitor.

## Stop

```
wsl -d Ubuntu -u root bash scripts/local/down
```

It stops only the validator that `up` started. The chain stays, and `up` goes on with it. Stop it when nobody needs it.

A chain keeps the programs that it began with. After a new build `up` says so, and a new chain takes them: `down`, then `up new`,
then `setup.ts`. The old coins are gone after that.

## When something is wrong

- **Another program uses these ports.** Other validators run on this computer and are not ours. Leave them alone and choose another
  port for `rpc` in `networks/local.json`.
- **`wsl` answers with an error like `0x8007274c` or `E_UNEXPECTED`.** This happens when the computer has too much to do. Try again.
  `E_UNEXPECTED` can last for more than an hour. Do not use `wsl --shutdown` against it, that stops everything in WSL, also what
  is not ours. This way in, for PowerShell, works even then, for `down` as well. 2 is the first process of Ubuntu:

  ```
  wsl --system -d Ubuntu -u root -e nsenter -t 2 -m -u -i -n -p -- bash /mnt/c/<the folder of the project>/scripts/local/up
  ```
- **A request hangs.** When the computer has much to do, some new connections from Windows into WSL get no answer. The scripts
  ask again. The keeper says `no look` and goes on, but if it happens at its start, it ends, and you start it again.
- **The chain does not answer any more.** WSL was stopped or started again. `up` goes on where the chain was.
- **An old coin has no trades.** The node keeps the transactions of about the last five hours. The coins and all positions stay.
