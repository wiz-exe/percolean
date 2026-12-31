# The site

What the pages show, how they look and what they say. SPEC.md is the source of truth for the rules behind them, `sdk/` for every number.

## Principles

1. Minimal. A page has one job, a panel has one amount and one button. No tour, no trust page, no explainer.
2. Every number on the screen comes from the chain or from the SDK's exact copy of the program. Nothing is estimated in a component.
3. Dry copy. Short sentences, sentence case, no exclamation marks, no hype, no dashes as punctuation. The button says what happens:
   `Buy`, `Long 3x`, `Close`.
4. A refusal says what to do: "Only $42 of longs fit right now." and not "Error 1035".
5. Works at 360 px width first.

## Look

Porcelain, because the name sounds like it. **Every coin is a plate.** The plate is not a decoration beside the numbers, it is how a coin is
shown everywhere: on the wall of coins, on its own page, in the portfolio, and in the form that launches it.

| On the plate | What it says |
|---|---|
| The painting | which coin it is. It is drawn from the address of the coin and from nothing else (`lib/plate.ts`), so a copy under another address looks different |
| How much is painted | how much of the curve is sold, clockwise from the top. The rest is a pale sketch |
| Green on the rim | open longs, down the right side. The foot of the plate is the limit |
| Red on the rim | open shorts, down the left side, with the same limit at the foot |
| A gilt edge | the curve is sold out, the coin trades in its pool |
| Cracks mended with gold | the market for longs and shorts has ended |
| The picture in the middle | a print in cobalt. Its own colours come back under the pointer |
| Plain white | still loading |

The rest of the site stays quiet around it.

- Light only. The wall `#e9eff4`, glaze `#fbfdfe`, lines `#c8d4e2` and `#8fa4c8`, text `#14235c`, `#44528a`, `#566290`.
- Paint: cobalt `#1c3488` for lines, the primary button, the chosen thing and every chart, with its washes `#5f80cf` and `#c3d3f1`.
  Celadon `#0b7a5e` only for up, buy and long. Iron red `#b8341f` only for down, sell and short. Gold `#b5872c` for the edge and the
  mended cracks, and `#7d5a0c` for a warning in words. No other hue. Green and red never stand alone: the side of the plate, a sign or a
  word says the same. The pair passes the checks for colour blindness and contrast on the glaze.
- Viaoda Libre for names and titles, Ysabeau Office for everything else, with tabular figures. A name wraps, it is never cut.
- Panels have the frame of a reserved field on a vase: a double line with its corners turned inward. There are few of them: the trade
  panel, a position, deposit and withdraw, the terms, a message, the menu of the wallet.
- A stroke of the brush stands under the page and the view that are chosen, and it is drawn again and again in a button that is busy.
- Candles are cobalt as well: a rising one is hollow, a falling one is filled.
- Buttons are round. The button of the trade panel has the colour of its side. No arrows on links, no icons where a word does it, no
  labels in capitals.
- Motion: the one large plate of a page is painted sector by sector, and a sector that is sold later appears the same way.
  `prefers-reduced-motion` stops both.

## Numbers

| Thing | Shown as |
|---|---|
| Value of a coin | value of all coins in dollars, three digits: `$33.8K`. The main number everywhere |
| Change | since the launch: `+38%`, `-4.2%`, from ten times on `12x` |
| Money of the user | two decimals: `$1,234.50`. Below one cent `<$0.01` |
| Coins | `1.23M`, exact in the title |
| Liquidation, entry | as value of all coins, like the chart: `$24.1K (-29%)` |
| Time | `now`, `40s`, `12m`, `3h`, `2d` |

## Pages

### `/` Coins

On top "Launch a coin. Long it or short it from the first minute.", the button `Launch a coin`, and on a wide screen the plate of the coin
with the most open positions, at full size and with words, which also shows how a plate is read. Under it the wall: five plates in a row,
two on a phone.

Under a plate stand name, value and change. The four corners that a round plate leaves free hold leverage and age above, open shorts and
longs below. The whole plate is a link. Orders `New`, `Value`, `Open positions`. A search field for name, symbol or address. Without a
coin a sketched plate stands there: "No coins yet. Launch the first one."

### `/launch`

| Field | Rule |
|---|---|
| Picture | required, in the middle of the plate. Cut to a square, PNG, JPEG, WebP or GIF, made small in the browser. Click, drop or paste |
| Pattern | the plate shows what will be painted, because the address of the coin is known before the launch. `Another pattern` takes another address |
| Name | 1 to 32 bytes |
| Symbol | 1 to 10 bytes, upper case, no spaces |
| Description | optional, 280 characters |
| Website, X, Telegram | optional, behind `Add links` |
| Leverage | `2x` `3x` `5x`, 3x is chosen. "The most that somebody can long or short with. It cannot be changed later." |
| First buy | optional, USDC. It says that the money on the curve also backs the first longs and shorts |

Then what the launch costs and gives, and the button `Launch`. The plate stands on the right, on a phone on top, and under it the terms that
all coins share.
Afterwards the page of the coin opens.

### `/coin/<mint>`

Left: the plate, name, value, change, symbol, address, links, description, open longs and shorts with their limits, how much of the curve is
sold, how many trades. The chart (value of all coins, candles 1m 5m 1h 1d) with dashed lines for the user's entry and liquidation. Then the
list of trades: what, dollars, coins, value, who, age. On a phone the panel comes before the chart.

Right: the panel with `Buy` `Sell` `Long` `Short`.

- **Buy**: dollars, with `$10 $50 $100 Max`. Lines: you get, price impact, fee.
- **Sell**: coins, with `25% 50% 100%`. The same lines.
- **Long, Short**: margin in dollars, and a row `1x 2x 3x` up to the limit of the coin. Lines: size, entry, liquidation, spread. The margin comes
  from the user's trading balance first, the rest from the wallet in the same transaction, and a line says how much. If the vault has less
  room than asked for, the order is cut, only the margin that it needs is taken, and a sentence says so. If there is none, the button says why.
- Slippage stands behind one small link, 2% at the start.

With a position in this coin a panel stands above that one: side, size, gain, entry, liquidation, and `Close` with `25% 50% 100%`. For the
creator one stands under it with his fees and `Claim`.

### `/portfolio`

Three numbers: equity, in use, free. One amount with two buttons, `Deposit` and `Withdraw`. The positions in all coins, a row each, with
`Close`. Under them the coins that the user holds, as plates with what they are worth, and the coins that he launched with their fees and
`Claim`.

One line beside the title, only with two positions or more: "All positions share this balance."

### States

- Not connected: the panel is complete, the button says `Connect wallet`.
- Busy: the button shows the step (`Waiting for the wallet`, `Sending`, `Confirming`), the input stays.
- Done: one line with the result and a link to the explorer. The numbers move on their own.
- Wrong or missing data: "Could not read the chain." with `Try again`. Old numbers stay visible.
- Local chain and devnet: a strip under the header names the network.

Footer: the two programs on the explorer, and "Not audited. Trade what you can afford to lose."
