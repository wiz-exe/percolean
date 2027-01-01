# The site

What the pages show, how they look and what they say. SPEC.md is the source of truth for the rules behind them, `sdk/` for every number.

## Principles

1. Minimal. A page has one job, a panel has one amount. No tour, no trust page, no explainer.
2. Every number on the screen comes from the chain or from the SDK's exact copy of the program. Nothing is estimated in a component.
3. Dry copy. Short sentences, sentence case, no exclamation marks, no hype, no dashes as punctuation. The button says what happens:
   `Buy`, `Long 3x`, `Close`.
4. A refusal says what to do: "Only 0.0436 SOL of longs fit right now." and not "Error 1035".
5. Works at 360 px width first.

## Look

Porcelain, because the name sounds like it. **Every coin is a plate**: on the wall of coins, on its own page, in the portfolio and in the
form that launches it.

| On the plate | What it says |
|---|---|
| The painting | which coin it is. It is drawn from the address and nothing else (`app/src/lib/plate.ts`), so a copy looks different |
| How much is painted | how much of the curve is sold, clockwise from the top. The rest is a pale sketch |
| Green on the rim | open longs, down the right side. The foot of the plate is the limit |
| Red on the rim | open shorts, down the left side, with the same limit at the foot |
| A gilt edge | the curve is sold out |
| Cracks mended with gold | the market for longs and shorts has ended |
| The picture in the middle | a print in cobalt. Its own colours come back under the pointer |
| Plain white | still loading |

The rest of the site stays quiet around it.

- Light only. The wall `#e9eff4`, glaze `#fbfdfe`, lines `#c8d4e2` and `#8fa4c8`, text `#14235c`, `#44528a`, `#566290`.
- Paint: cobalt `#1c3488` for lines, the primary button, the chosen thing and every chart, with its washes `#5f80cf` and `#c3d3f1`. Celadon
  `#0b7a5e` only for up, buy and long. Iron red `#b8341f` only for down, sell, short and errors. Gold `#b5872c` for the edge, `#8f6618` and
  `#e6c06a` for the mended cracks, and `#7d5a0c` for a warning in words. No other hue. Green and red never stand alone: the side of the
  plate, a sign or a word says the same.
- Viaoda Libre for names and titles, Ysabeau Office for everything else, with tabular figures. A name wraps, it is never cut.
- Panels have the frame of a reserved field on a vase: a double line with its corners turned inward. They are the trade panel, a position,
  the way to Raydium, the creator's fees, deposit and withdraw, the terms, a message, the choice and the menu of the wallet.
- A stroke of the brush stands under the page and the view that are chosen, and it is drawn again and again in a button that is busy.
- Candles are cobalt as well: a rising one is hollow, a falling one is filled.
- Buttons are round. The button of the trade panel has the colour of its side.
- Motion: the one large plate of a page is painted sector by sector, and a sector that is sold later appears the same way.
  `prefers-reduced-motion` stops both.

## Numbers

| Thing | Shown as |
|---|---|
| Value of a coin | value of all coins in SOL: `27.7 SOL`, `1,240 SOL`. The main number everywhere |
| Change | since the launch: `+38%`, `-4.2%`, from ten times on `12x` |
| Money of the user | SOL as well: `0.0412 SOL`. Below a millionth `<0.000001 SOL` |
| Coins | `1.23M`, exact in the title |
| Liquidation, entry | as value of all coins, like the chart: `20.5 SOL (-26%)` |
| Time | `now`, `40s`, `12m`, `3h`, `2d` |

An amount of SOL has three digits, rounded towards zero, but a whole number keeps all of its digits up to a million.

Dollars stand only beside or under the value of a coin, in a quieter tone: `$1.68K`. They need the price of SOL, and without it nothing else
changes. Nobody can type them.

In a field a comma is a decimal sign like a dot, so `2,50` is two SOL and a half. An amount with two of them is refused, with a red line
under the field, and so is one with more than nine digits in front of it.

## Pages

### `/` Coins

On top "Launch a coin. Long it or short it from the first minute.", the button `Launch a coin`, and on a wide screen the plate of the coin
with the most open positions, at full size and with words, which also shows how a plate is read. Under it the wall: five plates in a row,
two on a phone.

Under a plate stand name, value and change, and the value in dollars. The four corners that a round plate leaves free hold leverage and age
above, open shorts and longs in SOL below. The whole plate is a link. Orders `New`, `Value`, `Open positions`. A search field for name,
symbol or address. Without a coin a sketched plate stands there: "No coins yet. Launch the first one."

### `/launch`

| Field | Rule |
|---|---|
| Picture | required, in the middle of the plate. Click, drop or paste |
| Pattern | the plate shows what will be painted. With a connected wallet `Another pattern` takes another address |
| Name | 1 to 32 bytes, no hidden characters |
| Symbol | 1 to 10 bytes, upper case, no spaces |
| Description | optional, 280 characters |
| Website, X, Telegram | optional, behind `Add links` |
| Leverage | `2x` `3x` `5x`, 3x is chosen. "The most that somebody can long or short with. It cannot be changed later." |
| First buy | optional, SOL. It says that the money on the curve also backs the first longs and shorts |

The browser cuts a PNG, JPEG or WebP to a square and makes it small. A GIF stays as it is, with at most 1 MB and 300 frames. The address of
the coin, and with it the pattern, is known before the launch.

Then what the launch costs and gives: the coins, how large a long and a short fit at the start, the fee, the cost of the network. Under it
the button `Launch`. If the wallet has less than all of this together, it says `Not enough SOL`. The plate stands on the right, on a phone
on top, and under it the terms that all coins share. Afterwards the page of the coin opens.

### `/coin/<mint>`

Left: the plate, name, value, change, symbol, address, links, description, open longs and shorts with their limits, where the coin stands on
its way to Raydium, how many trades. The chart (value of all coins in SOL, candles 1m 5m 1h 1d) with dashed lines for the user's entry and
liquidation. Then the list of trades: what, SOL, coins, value, who, age. On a phone the panel comes before the chart.

| Stage | What the page shows |
|---|---|
| On the curve | `On the curve`, and how much of the 80 SOL is in |
| Sold out | `Curve: Sold out`, and over the panel a line with the button `Move to Raydium`. Who presses it gets 0.01 SOL |
| On Raydium | `On Raydium`, with a link to the swap there and one to the pool on the explorer |

The buy that takes the last coins costs what they cost and no more, says so, and takes the coin to Raydium in the same transaction. If the
network refuses that, the same buy goes without the move, and the keeper sends it within seconds. So the second stage is rarely seen. A coin
for which Raydium takes no pool for a week stays in its own pool, and its page says `Sold out` and nothing else. Longs and shorts go on in
every stage. They follow the coin's own pool, so the value, the chart and the list of trades are those of that pool as well.

- A coin that was launched elsewhere can have a name that its creator may still change. A sentence says so, and the name is read again every
  minute. A name that nobody can change is kept.
- The list of trades reads on by itself until it has 20 or has read 5 pages. `Older trades` stays as long as there are older transactions.
  The coin counts its trades itself. If fewer are found although the whole history was read, a sentence says so and links to the explorer.
- Once the coin is on Raydium, a line under the list says that the trades there are not in it.

Right: the panel with `Buy` `Sell` `Long` `Short`.

- **Buy**: SOL, with `0.1 0.5 1 Max`. `Max` leaves 0.01 SOL in the wallet for the network. Lines: you get, price impact, fee.
  For the last coins of the curve a sentence says what they cost. If somebody else takes them first, that stays in the field, and not the
  larger amount that was typed in.
- **Sell**: coins, with `25% 50% 100%`. The same lines.
- While longs are open a large sale also pays the vault, and while shorts are open a large buy leaves some of its coins there. Both have a
  line of their own, `Paid to the vault` and `Left with the vault`, and a small button fills in the largest amount without it. While the
  price for longs and shorts is still on its way there is mostly no such amount, and a sentence says that it takes less later. If the vault
  would get all of it, the button says `Too much at once`.
- A coin on Raydium has two pools, its own and the one there. `Buy` and `Sell` go to the one that gives more, and a quiet line says which
  one it is. The price impact is always how much worse the trade is than the value on the page, which is that of the coin's own pool. So a
  price on Raydium that is worse counts in it.
- **Long, Short**: margin in SOL, with `0.01 0.05 0.1 Max`, and a row `1x 2x 3x` up to the limit of the coin. Lines: size, entry,
  liquidation, cost to open. The cost is what closing at once would lose, at the worst of three prices: the one for longs and shorts, the
  one at which the vault itself could end its position, and the average of this close. The margin comes from the user's trading balance
  first, the rest from the wallet in the same transaction, and a line says how much. If his other positions are short of margin, the wallet
  pays that too, and a sentence says how much it is. If the vault has less room than asked for, the order is cut, only the margin that it
  needs is taken, and a sentence says so. If there is none, the button says `No longs fit right now`, and while the price for longs and
  shorts is still on its way after a fast move it says `Not possible now`. A sentence under it says why.
- Slippage stands behind one small link, 2% at the start.

With a position in this coin a panel stands above that one: side, size, gain, entry, liquidation, and `Close` with `25% 50% 100%`. The gain
is measured at the worst of the three prices as well. One sentence says that a position can be closed early if the other side goes broke.
Another one says where the price for longs and shorts stands if it is more than 1% away from the coin's, and what it waits for if it waits.
If Raydium is more than 3% away from the coin's own pool, a sentence says where it is, because whoever trades between the two takes the
price for longs and shorts along. Without a position both sentences stand in the panel, under `Long` and `Short`. If the market has ended,
the sentence says that the position closes by itself, and how far a gain is paid.
For the creator a panel stands under it with the fees that he can have now, also those that wait on Raydium, and one button `Claim`.

### `/portfolio`

Three numbers: equity, in use, free. One amount with two buttons, `Deposit` and `Withdraw`, and a small one that fills in all that is free,
to the last digit, so that one signature takes it out. The positions in all coins, a row each, with `Close`. Under them the coins that the
user holds, as plates with what they would bring now after the fee, and the coins that he launched with their fees and `Claim`.

One line beside the title, only with two positions or more: "All positions share this balance."

### States

- Not connected: the panel is complete, the button says `Connect wallet`.
- Busy: the button shows the step, such as `Waiting for the wallet` or `Confirming`, the input stays.
- Done: one line with the result and a link to the explorer. The numbers move on their own.
- Sent, and then no answer: the sentence says that the transaction can still go through, with the link to the explorer. It never says `Try
  again` once something was sent and can still land. The next click looks first: if it
  went through after all, nothing is sent again, and a launch opens its coin.
- No answer before anything was sent: "Could not reach the network. Try again.", whatever the browser, the server or the node calls it.
- More than one transaction: only with positions in many coins, if several had no price for days. The wallet signs each of them.
- Wrong or missing data: "Could not read the chain." with `Try again`. Old numbers stay visible. The chart and the list of trades can fail
  on their own, and the panel stays.
- A token account of the wallet belongs to somebody else by now: a notice on top says so, and nothing is paid into it.
- A picture that does not load: the symbol stands in its place, and a minute later the page asks again, five times in all.
- A trade so new that the node does not know its time: the list says `tx` instead of the age, and that answer is not kept for others.
- Local chain: a strip under the header says that coins and SOL are not real. `Get 100 test SOL` stands beside it.
- No programs on the chain yet, which means no `table` in the file of the network: the pages are there, a strip says "Not on mainnet yet.",
  nothing is read and nothing can be sent.

Footer: the two programs on the explorer, the source, and "Not audited. Trade what you can afford to lose."

## The server

| Route | What it does |
|---|---|
| `/api/rpc` | the way from the pages to the node, whose address never reaches a browser |
| `/api/sol` | what one SOL costs in dollars, asked from Coinbase at most once a minute. `null` if no answer comes within 5 seconds |
| `/api/coin` | checks the picture and the text of a new coin and keeps both for ever |
| `/api/file/<hash>` | gives out what the site keeps itself. The name is the hash of the content, so everybody can check it |
| `/api/ipfs/<path>` | pictures and documents on IPFS. Only a checked picture or a small document gets through |
| `/api/keeper` | runs the keeper. Vercel calls it every minute (`app/vercel.json`), and nobody else gets in |
| `/api/faucet` | 100 SOL for testing, on the local chain only |

Only the questions of the pages get through `/api/rpc`, word for word, and only transactions that call one of the two programs or Raydium.
What many ask at the same time is asked once.

| Setting | |
|---|---|
| `NEXT_PUBLIC_NETWORK` | `local` or `mainnet`: a file in `networks`. Anything else stops the build |
| `NEXT_PUBLIC_SITE_URL` | the address of the site, for links and for the documents of coins |
| `RPC_URL` | the node. Without it the one in the file of the network, and the public node of Solana refuses more than a few visitors |
| `BLOB_STORE_ID` or `BLOB_READ_WRITE_TOKEN` | Vercel writes one of them when a Blob store is connected. Pictures and documents go there |
| `PINATA_JWT` | with it they go to IPFS instead |
| `IPFS_GATEWAY` | where `/api/ipfs` reads. Without it `https://ipfs.io/ipfs/` |
| `KEEPER_KEY`, `CRON_SECRET`, `KEEPER_RPC` | for `/api/keeper`, see [MAINNET.md](MAINNET.md), step 4 |

On mainnet nobody can launch a coin while there is neither a key for Pinata nor a Blob store together with a public address of the site.

The wall reads all coins in one answer, about 1.2 KB for each of them, and Vercel allows 4.5 MB. That is enough for about 3,600 coins.
