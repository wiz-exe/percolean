# percolean, specification

Draft 4, 2026-12-31. This file is the source of truth. If code and SPEC disagree, one of them has a bug.
Percolator's records and operations are in `docs/CORE.md`, the attack search is in `docs/ATTACKS.md`. Decisions are numbered (section 14).

## 1. What it is

A launchpad on Solana. A user launches a coin, and in the same moment leveraged longs and shorts on that coin are open.
Two programs, both written in Lean 4 and compiled to sBPF by lean-svm:

| Program | What it does | Source |
|---|---|---|
| **core** | Percolator, Toly's risk engine (percolator-lean `180dce3e`). Holds all collateral, positions, margins and liquidations. Three operations are narrower than upstream (section 5), nothing else is changed | `programs/core` |
| **pad** | percolean's own program: launch, spot curve and pool, price source, matcher, and the vault that takes the other side of perp trades | `programs/pad` |

One account per coin, the **coin account**, is at the same time curve state, price key of the Core market and matcher context of
the vault's Core portfolio. So a perp quote always reads the live curve.

- Quote and collateral: USDC (classic SPL Token, 6 decimals).
- A user has one Core portfolio for all coins (cross margin, up to 8 markets). Each coin has its own market and its own vault. A
  failing market does not touch the others.
- Nobody can withdraw reserves. No admin over a launched coin.

## 2. Units and notation

| Thing | Unit |
|---|---|
| USDC | base unit, 10^-6 dollars |
| coin | base unit, 10^-6 coins. Supply 10^15 base units (one billion coins) |
| contract | 10,000 coins = 10^10 coin base units |
| size unit (**su**) | Core's size. 10^6 su = 1 contract, so **1 su = 10^4 coin base units** = 0.01 coin |
| price (**p**) | Core's price field: USDC base units for one contract. `p = floor(x * 10^10 / y)` |
| bps | 1/10,000 |

Dollars per coin = p / 10^10. Value of all coins in dollars = p / 10. Largest p = 10^12.

`fl(a, b, d) = floor(a * b / d)` and `cl(a, b, d) = ceil(a * b / d)`, with a 128 bit product and a result that must fit in 64 bits
(else the instruction fails). `a -. b = max(0, a - b)`. `value(q, p) = cl(q, p, 10^6)`. `a / b` is floor division. Sums and
differences of amounts are checked: a wrap fails the instruction. The few that are not (`want + want / 2` and `target + target / 2` in
6.9, sums of terms in bps, `seq`, the new sides of a fill) cannot wrap with what a config allows.

## 3. Constants of the first configuration

They live in the config account and are copied into the coin at launch.

| Name | Value | Meaning |
|---|---|---|
| SUPPLY | 10^15 | fixed for ever, the mint authority is given up inside `launch` |
| x0 | 3,036,368,463 | virtual USDC at the start, `ceil(8,600 * 10^6 * (y0 - sale) / sale)` |
| y0 | 1,019,400,000 * 10^6 | virtual coins at the start |
| sale | 753,400,000 * 10^6 | coins sold on the curve |
| lp | 196,600,000 * 10^6 | coins kept for the pool |
| stock | 50,000,000 * 10^6 | 5% of the supply, the vault's own coins |
| fee_bps | 100 | spot fee, on top of a buy and out of a sell |
| fee_vault_bps, fee_creator_bps | 4,000, 3,000 | shares of the fee; the protocol gets the rest |
| min_fee | 10,000 | one cent |
| spread_bps | 50 | half spread of perp quotes. There is no other perp fee |
| spread_creator_bps, spread_protocol_bps | 2,000, 2,000 | shares of the spread; the vault keeps the rest |

`sale + lp + stock = SUPPLY`. All coins are worth $2,978 at the start and $43,745 at sell-out. The raise is $8,600.

**Tiers.** The creator picks one at launch. All values in bps.

| tier | im | mm | liq | step | max_long | max_short |
|---|---:|---:|---:|---:|---:|---:|
| 0: 2x | 5,000 | 2,500 | 200 | 400 | 300 | 300 |
| 1: 3x (default) | 3,334 | 1,800 | 150 | 300 | 300 | 300 |
| 2: 5x | 2,000 | 1,200 | 100 | 200 | 300 | 300 |

Core terms that are equal for all tiers: tradeFeeBps 0; maxOi 10^10 su (100 million coins); maxStaleness 1,512,000 slots; minMm
100,000 (ten cents); fundingCfg 0 (no funding); maxFrontBps 0; rewardRecipient, rentTo and the key of the bankruptcy buffer = the coin
account; the key of the cross margin buffer 0 (nobody, and nothing is lent); minBankruptcyBufferBps 0.

## 4. The vault: who takes the other side

Every perp trade of a user is, in the same instruction, a trade of the vault on the curve. A user opens a long of 10,000 coins: the
vault buys 10,000 coins on the curve and holds them until the long ends. The user closes: the vault sells them. So the vault earns the
spread and does not bet on the price, and perp demand moves the chart like spot demand.

- The vault's coins are `stock`. It has no money account of its own: everything in `usdc_vault` that is not owed to the creator or the
  protocol is its own. Buying on the curve needs no money, it only raises x. So the vault buys on credit, and its own coins back it.
- The vault never trades because the price moved. What longs have won is paid from that money, and the coins that the vault holds for
  them bring it back when they close.
- When users are net short, the coins were sold when the shorts opened, and that money pays the shorts.
- What everybody who holds coins would get if all of them sold now is the `claim`. At least three quarters of it always stay in
  `usdc_vault`; only the rest may be collateral in Core.

**Limits.** One person can move the price of a small curve. So a new long is taken only while the open longs of all users together stay within
`max_long` bps of the coins that the curve has for buyers before the trade, `y - y_end + lp`, and a new short within `max_short`. Later the share
can be larger, because every purchase takes coins from the curve. For that there is the first reason below.

**Whoever crashes the price pays for it.** The vault holds the coins of every open long. It loses only if a long ends while the curve is
below the mark: Core pays the mark, the coins bring the curve's price. That is the `exposure = value(net_long, mark -. price)`. A sale that
raises it pays the difference on top of the fee, except for a free part of 10 bps of x (6.8). The mark follows the curve with every `tend`,
so a sale in several parts with `tend` between them pays nothing extra.

**Whoever is in can always get out.** When the smaller side closes, the vault's own position grows, at most to the size of the larger side, and
Core asks for the initial margin of what is added. So the vault's portfolio always has the initial margin of the larger side, and nobody waits for the
vault's money. While the smaller side is empty no closing makes the vault's position larger, and the maintenance margin is enough (**I8**):

    margin(q, p, rate) = q == 0 ? 0 : max(100,000, cl(value(q, p), rate + 20, 10^4))
    must(p)            = margin(max(longs, shorts), p, longs == 0 or shorts == 0 ? mm : im)
    while the market is open:  equity of the vault's portfolio >= must(mark)

`quote` takes a new position only if the vault has the initial margin of both sides afterwards, `tend` leaves that money in Core, and a trade that
only reduces is never cut. Core itself refuses to close outside its band around the mark (130), so in a crash a close can wait for the next prices.

**When the price waits.** `tend` gives Core the old price again

1. for a rise, while the longs of the users would be worth more than 12% of x after it. A long from the first minutes can be paid no more than
   that at a time. The price goes on when a part of it closes. Shorts never hold a rise back: they are the ones who pay for it
2. for a fall with net longs and for a rise with net shorts, while the losers owe the vault more than 15 bps of x that nobody has collected in
   Core (op 10, or 12 for a broke one). So nobody can leave a broke position open until the price comes back
3. while the vault does not have the money that I8 asks for after the move. That happens to a small coin whose holders sell nearly everything in one
   transaction while many are short (section 8).

**What an attacker can win.** The limits and the free part come from a search for the best attack of one person with several wallets, on an exact
model (`docs/ATTACKS.md`). With a keeper the search finds no attack that brings money. If nobody closes broke positions, the best one at 5x brings
the creator 0.1% of x and costs the vault 0.3%. A keeper prevents that: there are about eleven slots between the maintenance margin and 0. Somebody
with much money can still push a small coin until other people's leveraged positions are taken over (section 8).

## 5. The core program

percolator-lean at `180dce3eac69…` (full hash in `programs/core/lakefile.toml`). Every operation runs the handler of upstream. Our
`rows` differ in three places, so that every market of our dex has the pad as its price source and every new contract comes from a trade
with the pad's vault (op 23). A takeover (op 15) only moves a contract that exists from one trader to another:

| Op | Upstream | Here |
|---|---|---|
| 2 CreateMarket | anybody | the dex account must also **sign** |
| 11 Trade | two owners trade at any size | **not there** (InvalidInstructionData) |
| 22 SetPortfolioMatcher | accounts portfolio, owner, context | a fourth account: the **dex, which must sign** and must be the portfolio's dex |

The dex account is an address of the pad (5.1), so only the pad can sign for it. All other operations stay open to everybody: prices
come from the pad (op 4 needs the market's price key), deposits, withdrawals, refresh, takeover and every step at the end of a market
need nobody's permission.

Why: with op 11 open, two accounts of one person can put any size into a coin's market and end it with one broke side, for the price
of the fees. Why this revision: it contains the fixes for #457, #478 and #481.

Records, errors and operations of Core: `docs/CORE.md`.

### 5.1 Addresses

`["tag", key]` are the seeds, then the bump. All tags have 4 bytes. The bump is always the canonical one.

| Account | Seeds | Program | Owner | Size |
|---|---|---|---|---:|
| config | `"conf"` | pad | pad | 512 |
| dex | `"dexa"` | pad | Core | 80 |
| core vault | `"dvlt"`, dex | Core | Token | 165 |
| mint | `"mint"`, creator, salt (32 bytes) | pad | Token | 82 |
| coin | `"coin"`, mint | pad | pad | 704 |
| coin vault | `"cvlt"`, mint | pad | Token | 165 |
| usdc vault | `"uvlt"`, mint | pad | Token | 165 |
| hand | `"hand"`, mint | pad | no account, only signs: owner of the maker portfolio | |
| market | `"mrkt"`, mint | pad | Core | 472 |
| maker | `"make"`, mint | pad | Core | 904 |
| portfolio of a user | `"pfol"`, user | pad | Core | 904 |

Core refuses a matcher context that is also the owner of the portfolio. That is why the hand exists. It signs Core ops 5, 7 and 22.
The coin account signs everything else: token transfers, prices (4), deposits (6, 24), what comes back from the two pots (25, 21).

New accounts are made with a System transfer of what is missing for the rent, then Allocate and Assign with the seeds. So money that
somebody sent to the address before does no harm. Rent comes from the Rent sysvar: `(128 + size) * lamports_per_byte * threshold`,
where the threshold is 2 or 1.

### 5.2 Config (512 bytes)

Little endian. Only the admin changes it, and a change only affects later launches.

| Offset | Type | Field |
|---:|---|---|
| 0 | u64 | magic `0x3130666e6f636c70` ("plconf01") |
| 8 | u64 | dex_bump |
| 16 | key | admin |
| 48 | key | pending_admin (0 = none) |
| 80 | key | dex |
| 112 | key | core_vault |
| 144 | key | quote_mint |
| 176 | key | treasury (USDC token account of the protocol) |
| 208 | key | newest (mint of the coin that was launched last, 0 = none) |
| 240 | u64 | launches (counter) |
| 248 | 5 x u64 | x0, y0, sale, lp, stock |
| 288 | 7 x u64 | fee_bps, fee_vault_bps, fee_creator_bps, min_fee, spread_bps, spread_creator_bps, spread_protocol_bps |
| 344 | 6 x u64 | tier 0: im, mm, liq, step, max_long, max_short |
| 392 | 6 x u64 | tier 1 |
| 440 | 6 x u64 | tier 2 |
| 488 | 24 bytes | reserved, 0 |

### 5.3 Coin account (704 bytes)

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
| 288 | key | usdc_vault |
| 320 | key | market (0 = never opened) |
| 352 | key | maker (0 = never opened) |
| 384 | key | older (mint of the coin that was launched before this one, 0 = none) |
| 416 | u64 | x, quote reserve (contains x0 while status is 1) |
| 424 | u64 | y, coin reserve |
| 432 | u64 | x0 (0 in the pool) |
| 440 | u64 | y_end, the reserve at sell-out: `config.y0 - config.sale` (0 in the pool) |
| 448 | u64 | lp (0 in the pool) |
| 456 | u64 | stock, the vault's coins |
| 464 | u64 | net_long: contracts (su) that the vault is short. Users are net long |
| 472 | u64 | net_short: contracts that the vault is long. One of the two is 0 |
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
| 680 | 24 bytes | reserved, 0 |

All coins can be listed without an index: `config.newest`, then `older` from coin to coin.

### 5.4 Invariants

- **I1** coin vault balance = `(y - y_end) + lp + stock` in both states, plus donations.
- **I2** coins of other people = `10^15 - (y - y_end) - lp - stock`.
- **I3** `x * y` never falls while the status stays the same.
- **I4** `y >= y_end` always, and `y > y_end` while status is 1.
- **I5** after `tend`, `net_long`, `net_short` are the vault's position in Core, and `longs - shorts = net_long - net_short`.
- **I6** `net_long = 0` or `net_short = 0`.
- **I7** right after a payment into Core `usdc_vault - owed`, and right after a payment of claims `usdc_vault`, is at least `fl(claim, 3, 4)`.
- **I8** while the market is open and the vault's position is settled, the vault's equity in Core is at least `must(mark)` (section 4). On a side
  that Core has cut after a bankruptcy it rounds more, and `value(1, move) + cl(units, 1, 10^10)` base units may be missing.

## 6. Instructions of the pad program

The first data byte is the op. Numbers are little endian and packed. `w` writable, `s` signer. Every instruction checks the owner,
size and magic of config and coin accounts, and compares keys with the ones stored there. The number of accounts must be exact, and the
data length too, and no account may be passed twice (1000). **2 is Core's matcher call.** "Belongs to Core" means: the owner is Core, and size and
magic are those of the record.

| Op | Name | Who | Calls |
|---:|---|---|---|
| 0 | init_config | the admin key of the build, once | System, Core 0 |
| 1 | set_config | admin | |
| 2 | quote | Core, inside its op 23 | |
| 3 | new_mint | creator | System, Token |
| 4 | launch | creator | System, Token |
| 5 | open | anybody pays | System, Core 2, 5, 22 |
| 6 | buy | anybody | Token |
| 7 | sell | anybody | Token |
| 8 | tend | anybody | Core 24, 6, 4, 10, 13, 7, 25, 21 |
| 9 | open_portfolio | the user | System, Core 5 |
| 10 | claim_creator | the creator | Token |
| 11 | claim_protocol | anybody | Token |
| 12 | offer | creator or admin | |
| 13 | accept | the one who was named | |

### 6.1 Shared steps

```
price(x, y)     = min(10^12, max(1, x * 10^10 / y))            # on unbounded numbers

sell_coins(n)   the vault sells coins on the curve
    n = min(n, stock);  out = fl(x, n, y + n)
    x -= out;  y += n;  stock -= n

buy_coins(n)    the vault buys coins on the curve. Needs n < y - y_end
    cost = cl(x, n, y - n)
    x += cost;  y -= n;  stock += n

split(fee)      to_vault = fl(fee, fee_vault_bps, 10^4);  to_creator = fl(fee, fee_creator_bps, 10^4)
                creator_owed += to_creator;  protocol_owed += fee - to_vault - to_creator

claim           others = 10^15 - (y - y_end) - lp - stock;  claim = fl(x, others, y + others)
keep(back)      = creator_owed + protocol_owed + (back ? claim : fl(claim, 3, 4))
spare           = usdc_vault.amount -. keep(0)                  # what may go to Core
missing         = keep(back) -. usdc_vault.amount               # what the vault lacks

limit(bps)      = fl(y - y_end + lp, bps, 10^8)                 # contracts (su) that a side may have
margin(q, p, rate) = q == 0 ? 0 : max(100,000, cl(value(q, p), rate + 20, 10^4))
must(p)         = margin(max(longs, shorts), p, longs == 0 or shorts == 0 ? mm : im)
exposure(p)     = value(net_long, coin.mark -. p)
```

### 6.2 `init_config` (0) and `set_config` (1)

Data after the op: the 30 numbers of config offsets 248 to 487 in their order (240 bytes).

`init_config` accounts: 0 admin `w s` (must be the key in the build), 1 config `w` (new), 2 dex `w` (new), 3 quote_mint, 4 core_vault `w`,
5 treasury, 6 Core, 7 Token, 8 System. Creates the config and the dex account, then calls Core op 0 with `allowFreeze = 1`.
`set_config` accounts: 0 admin `s`, 1 config `w`, 2 treasury.

Checks, else 1008 (keys: 1003; a sum beyond 64 bits: ArithmeticOverflow):
- `sale + lp + stock = 10^15`, all three above 0; `sale < y0 <= 10^16`; `10^6 <= x0 <= 10^15`
- `10^6 <= fl(raise, y0 - sale, x0 + raise) <= lp` with `raise = fl(x0, sale, y0 - sale)` (enough coins for a pool without a price step)
- `price(x0, y0) >= 10^4` (a smaller first price could not move in steps of 1 bps). A pool can go lower, so a new config needs steps that are large
  enough for its lowest price: `mark * step >= 10^4`. In the first one that is a mark of 100, and its pool never goes below 16,906
- `10 <= fee_bps <= 500`; `fee_vault_bps + fee_creator_bps <= 10^4`; `1 <= min_fee <= 100,000`
- `spread_bps <= 200`; `spread_creator_bps + spread_protocol_bps <= 10^4`
- each tier: `1 <= step <= 1,000`; `mm + step <= im <= 10^4`; `five + liq + cl(liq, five, 10^4) <= mm` with
  `five = 5 step + cl(12 step, step, 10^4)` (Core's rule); `64 (cl(10^4 + step, im + 20, 10^4) + step) <= 75 im` (15/16 of the
  target of 6.9 cover a step of the price); `1 <= max_long <= 500`; `1 <= max_short <= 500`
- quote_mint belongs to Token and has 6 decimals; treasury is a token account of quote_mint, initialised

### 6.3 `new_mint` (3)

Data: salt (32). Accounts: 0 creator `w s`, 1 mint `w` (new), 2 Token, 3 System. Creates the mint account and calls InitializeMint2: 6
decimals, mint authority = creator, no freeze authority. After it the client itself, with the creator as the signer, creates the metadata
(Metaplex, not mutable), then calls `launch`, all in one transaction. `launch` does not care how the mint was made.

### 6.4 `launch` (4)

Data: tier u8. Accounts: 0 creator `w s`, 1 config `w`, 2 mint `w`, 3 coin `w` (new), 4 coin_vault `w` (new), 5 usdc_vault `w` (new),
6 quote_mint, 7 Token, 8 System.

1. The mint belongs to Token, is initialised, 82 bytes, 6 decimals, supply 0, mint authority = creator, no freeze authority (1009). Tier 0 to 2 (1011).
2. Creates the coin account and both vaults, token accounts with the coin account as owner.
3. MintTo 10^15 into the coin vault, then SetAuthority: nobody can mint again.
4. Fills every field: status 1, x = x0, y = y0, y_end = y0 - sale, lp, stock, the fees, the tier, `number = launches + 1`,
   `older = config.newest`, created_slot, bumps. `config.launches += 1`, `config.newest = mint`. log(101, number, tier, x, y)

### 6.5 `open` (5)

Data: none. Accounts: 0 payer `w s`, 1 coin `w`, 2 config, 3 dex `w`, 4 market `w`, 5 maker `w`, 6 hand, 7 quote_mint, 8 Core, 9 System.

Makes what is missing, and succeeds without doing anything if nothing is missing:

- **market** account empty (size 0): the coins that the vault still holds for longs of an ended market are sold
  (`sell_coins(net_long * 10^4)`), `net_long = net_short = longs = shorts = mark = 0`; creates the account; `market_id = dex.nextMarketId`; Core op 2 with the terms of
  section 3 and the tier's im, mm, liq, step; `coin.market` = its key.
- **maker** account empty: account 6 must be the hand (1010: Core takes any signer as the owner, also a stranger who signs the transaction);
  creates it; Core op 5 (owner = hand); Core op 22 (context = the coin account); `coin.maker` = its key.

Anybody may open again a market that ended and was closed (Core op 26), and a maker that was closed after a bankruptcy (Core op 27).

### 6.6 `buy` (6)

Data: amount u64 (USDC that goes to the curve, before the fee), least u64 (coins). Accounts: 0 user `s`, 1 coin `w`, 2 user_usdc `w`,
3 user_coin `w` (any account of the mint), 4 usdc_vault `w`, 5 coin_vault `w`, 6 quote_mint, 7 mint, 8 Token.

```
require amount > 0                                                  1020
out = fl(y, amount, x + amount);  used = amount;  over = false
if status == 1 and out >= y - y_end:
    out = y - y_end;  used = cl(x, out, y_end);  over = true
require out > 0                                                     1020
require out >= least                                                1021
fee = max(fl(used, fee_bps, 10^4), min_fee);  split(fee)
x += used;  y -= out;  seq += 1
if over:                                                            # the pool opens, 6.7
    real = x - x0;  kept = min(lp, fl(real, y, x));  require kept > 0            1008 (cannot happen with a config that passed 6.2)
    stock += lp - kept;  x = real;  y = kept;  x0 = y_end = lp = 0;  status = 2
TransferChecked used + fee   user_usdc -> usdc_vault   (user)
TransferChecked out          coin_vault -> user_coin   (coin account)
log(102, used, out, x, y)                                           # 104 instead of 102 if over
```

`used` in the last buy is never above `amount`.

### 6.7 From curve to pool

There is no migration. When the last coin of the sale is sold, the virtual reserve is dropped and the kept coins become the pool's reserve, at the
same price, in the same account and the same vaults. The pool is locked for ever: no instruction takes it out. Because the virtual
money disappears the depth falls to 74%.

### 6.8 `sell` (7)

Data: amount u64 (coins), least u64 (USDC). Accounts as `buy`.

```
require amount > 0                                                  1020
gross = fl(x, amount, y + amount)
fee   = max(fl(gross, fee_bps, 10^4), min_fee)
extra = exposure(price(x - gross, y + amount)) -. max(exposure(price(x, y)), fl(x, 10, 10^4))
require gross > fee + extra                                         1020
paid = gross - fee - extra
require paid >= least                                               1021
require usdc_vault.amount >= paid                                   1022      (money is out as collateral: tend brings it back)
x -= gross;  y += amount;  split(fee);  seq += 1
TransferChecked amount  user_coin -> coin_vault   (user)
TransferChecked paid    usdc_vault -> user_usdc   (coin account)
log(103, gross, amount, x, y);  if extra > 0:  log(112, extra, 0, 0, 0)
```

`extra` stays in the vault, all of it. It is 0 while nobody is net long, and while the mark is not above the curve.

### 6.9 `tend` (8)

Brings a coin's market up to date. Anybody may call it, and he decides nothing but whether the vault's spare money should come back. What has nothing to do is skipped, and the
instruction succeeds. A client puts it in front of every perp trade and behind every spot trade.

Data: back u8, 0 or 1. Accounts: 0 coin `w`, 1 market `w`, 2 maker `w`, 3 hand, 4 usdc_vault `w`, 5 dex, 6 quote_mint, 7 core_vault `w`, 8 Token,
9 Core. `market`, `maker`, `usdc_vault` must be the keys in the coin account (1003), so a coin needs `open` before its first `tend`. With
`back = 1` Core gets no new price and the vault's portfolio no money, and what can be missed in Core comes back until the whole claim is in the
vault. A client sends it in front of a sale that the vault cannot pay. It gives no price because one that waits for money would use up the slot:
whoever sent it first in every slot could hold the mark down.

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
   net_long = nl;  net_short = ns;  longs = oil -. ns;  shorts = ois -. nl

2  the next price, if live
   if slot > market.last and back == 0:
       next = price(x, y)
       if used:
           s = market.step;  if slot - last == 1 and s > 1:  s = s / 2
           reach = fl(mark, s, 10^4);  next = min(max(next, mark -. reach), mark + reach)
   else:  next = mark, and steps 5 and 6 are left out
   top = max(mark, next)

3  money for the market's bankruptcy buffer, if live and (used or back == 0)
   want(p) = used ? max(10^6, min(cl(value(max(oil, ois), p), 3 * step, 10^4), fl(x, 30, 10^4))) : 10^6     # a dollar is there before the first trade
   w = want(top)
   if market.buffer < w:  a = min(w + w / 2 - buffer, spare);  if a >= 50,000:  Core op 24 with a

4  money for the vault's portfolio, if live and has and back == 0
   size   = value(max(both, limit(max(max_long, max_short))), top)
   target = cl(size + size / 4, im, 10^4) + 10^6
   lost   = taken ? cl(raw, entryK -. index, 10^10) -. place.pnl : 0        # not booked by Core yet. index = kLong or kShort
   equity = (capital + locked) -. lost
   if target -. equity > target / 16:  a = min(target - equity, spare);  if a >= 50,000:  Core op 6 with a

5  does the price wait, if has                                             # equity read again
   if next > mark and value(longs, next) > fl(x, 1,200, 10^4):  next = mark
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
       above = equity > target + target / 2 ? equity - target : 0           # with top = mark
       a = min(max(missing, above), capital, equity -. max(total_im, margin(both, mark, im)));  if a < 50,000:  a = 0
   if a > 0:  Core op 7 with a (the market is passed if taken)

9  the two pots, if there
   if the market is resolved:  b = buffer
   else:
       if not used:  b = min(buffer, missing)                               # missing after step 8
       else if live and no side has units without a contract:  w = want(mark);  b = buffer -. (w + w / 2)
       else:  b = 0
       if b < 50,000:  b = 0
   if b > 0:  Core op 25 with b
   if market.reward > 0:  Core op 21 with amount 0 (everything)
```

### 6.10 `open_portfolio` (9)

Data: none. Accounts: 0 user `w s`, 1 portfolio `w` (new), 2 dex (the address of 5.1), 3 Core, 4 System. Creates the account and calls Core op 5
with the user as owner. The portfolio belongs to the user alone, the pad has no power over it.

### 6.11 `claim_creator` (10), `claim_protocol` (11)

`claim_creator` accounts: 0 creator `s`, 1 coin `w`, 2 usdc_vault `w`, 3 to `w` (any token account), 4 quote_mint, 5 Token.
`claim_protocol` accounts: 0 config, 1 coin `w`, 2 usdc_vault `w`, 3 treasury `w` (the one in the config), 4 quote_mint, 5 Token.
`a = min(owed, usdc_vault.amount -. fl(claim, 3, 4))`; `a > 0` else 1007; `owed -= a`; TransferChecked. log(110 or 111, a, 0, 0, 0).

### 6.12 `offer` (12), `accept` (13)

`offer` data: the successor's key (32). Accounts: 0 creator or admin `s`, 1 coin or config `w` (told apart by the length). Writes `pending`.
`accept` accounts: 0 successor `s`, 1 coin or config `w`. Needs `pending` = the signer (1006). The role moves, `pending` becomes 0.

## 7. `quote` (2): the matcher

Accounts, passed by Core: 0 coin `w`, 1 maker, 2 instructions sysvar. Data: 64 bytes, a head and one line (`Percolator/MatcherRequest.lean`):
2, count, 6 zeros, number u64, then takerBuys u8, oldPrice u8, makerSide u8, 5 zeros, market number, asked, mark, band, makerContracts (u64 each).

Checks, each refuses the whole trade:

1. count 1, else 1030 (another length than 64 is 1000)
2. account 2 is the instructions sysvar, and the running top-level instruction is Core's op 23 with 1 to 16 markets, `accounts[3]` =
   `coin.maker` and `accounts[5]` = this coin account, else 1031. Without this anybody could move the curve for free
3. account 1 is `coin.maker` and belongs to Core, the market number is `coin.market_id`, else 1032
4. `oldPrice = 0`, else 1033
5. the maker's side and contracts in the line are `net_long`, `net_short`, else 1034 (call `tend` first)

`reduce` = the flag `onlyReduce` of the one order with a quantity in the data of that op 23. Every byte but 0 sets it, as in Core. Core itself
refuses a fill beyond what the taker holds if it is set.

```
money = maker.capital + maker.locked
means = money < 100,000 ? 0 : fl(min(fl(money, 10^4, im + 20), 10^13), 10^6, mark)      # contracts whose initial margin is not above money
if means < (buys ? shorts : longs):  means = 0                                          # it is not enough for the side that is there already

buy:   left = (y - y_end) -. 1                                      # coins that the curve can give
       q = reduce ? asked : min(asked, min(limit(max_long), means) -. longs, left / 10^4)
       require q > 0                                                1035
       n = min(q * 10^4, left)
       fair = max(mark, cl(x, 10^10, y - n));  p = cl(fair, 10^4 + spread_bps, 10^4)
       buy_coins(n)
       reduce ? shorts = shorts -. q : longs += q
       c = min(q, net_short);  net_short -= c;  net_long += q - c

sell:  q = reduce ? asked : min(asked, min(limit(max_short), means, (stock -. longs * 10^4) / 20,000 + shorts / 2) -. shorts)
       require q > 0                                                1035
       n = min(q * 10^4, stock)
       fair = min(mark, fl(x, 10^10, y + n));  p = fl(fair, 10^4 - spread_bps, 10^4);  require p > 0          1035
       sell_coins(n)
       reduce ? longs = longs -. q : shorts += q
       c = min(q, net_long);  net_long -= c;  net_short += q - c

earned = fl(q, |p - fair|, 10^6)
creator_owed += fl(earned, spread_creator_bps, 10^4);  protocol_owed += fl(earned, spread_protocol_bps, 10^4)
seq += 1;  answer: header, number, p, q
log(105 buy, 106 sell, 107 buy that reduces, 108 sell that reduces;  q, p, x, y)
```

`x * 10^10 / (y - n)` is the average price of the coins that the vault buys, and `x * 10^10 / (y + n)` of those it sells, exact but for less than one
base unit of money.

The third limit for shorts: after every long has closed, at least half of the vault's own coins stay. The client passes a limit price, which Core
enforces.

## 8. Risks that belong to the design

- Collateral and credit of the vault are partly the curve's real money, at most one quarter of the claim. If nearly everybody sells at once while
  perp positions are open, the last sellers meet an empty vault (1022). They get everything as soon as those positions are closed: `tend` with
  back = 1 brings the money back.
- The vault's 5% of the supply is a real allocation. It is what the vault has if longs win more than the curve pays for their coins.
- Core is unaudited research software, and so is the pad. The proofs in Lean cover the arithmetic (section 12),
  not the calls between programs.
- USDC can be frozen by Circle, also the one vault of the dex.
- **A keeper must run from the first minute.** Anybody may be one, somebody must. Prices reach Core only with `tend`. Positions below the maintenance
  margin have to be taken over (Core op 15) within about eleven slots, before they are worth nothing; that pays little, and in a fast move it
  costs money. A broke position that nobody closes is paid from the market's buffer, and if the buffer is too small for it, the perp market of
  that coin ends: everybody is closed at the last mark, and anybody may open a new one. Without a keeper somebody who is ready to lose money can
  empty the buffer again and again: at 3x with $500 in the curve eight rounds cost him $6 and the vault $31. What the vault puts into Core and
  into the buffer never comes from three quarters of the claim (I7), so that is the end of it.
- **Leverage on a small coin can be squeezed.** Whoever has much more money than the curve can push the price until other people's positions are
  taken over. They lose their margin, the one who pushes wins less than that. Little leverage and more margin are the only protection.
- A sale into a fast fall pays up to a few percent extra while many are long (section 4): at most about 6% with longs at the limit, more if they
  are old and the price is far above their entry.
- **Shorts of a small coin can miss a part of a total crash.** Their gain comes from the vault's coins and at most a quarter of the claim. If the
  holders sell nearly everything in one transaction, with shorts at the limit and nobody long, the mark follows 56% to 100% of the fall with $1,000 in
  the curve, about half of it in the worst case with $300, and all of it from $3,000 on. A fall in several transactions is followed completely. When
  the shorts close a part at the mark, less margin is needed and the price goes on for the rest.
- The limits are small as long as the curve is small, and they need spot money first: at 3x $3 a side after $10 of purchases, $26 after $40, $71
  after $100, about $85 from $150 on, $258 at sell-out, $1,233 at a value of one million dollars. The vault buys the coins for a long on the curve,
  so while the last coins of the sale are left there is room for fewer longs, and for none right before sell-out. It is back with the pool.
- While the mark waits (section 4) it is not the price of the curve, and margins and gains follow the mark. Nobody can trade at the better of the
  two: a buy costs at least the higher one, a sale brings at most the lower one (section 7). So while it waits far below the curve only longs can
  close, and far above the curve only shorts; the others are outside of Core's band (15% at 3x) until it goes on. It goes on when the reason has
  ended, and every client can end reason 2 itself with Core 10 and 12. Reason 1 ends when the owners of old longs close a part. Until then a short
  has to stay in. The waiting price is the better one for it, and margin that it does not need can be withdrawn.
- A position below the maintenance margin cannot be reduced by its owner (a rule of Core). It can be filled up, or somebody takes it over.

## 9. Transactions a client sends

| Action | Instructions |
|---|---|
| Launch | new_mint, Metaplex metadata, launch, open, and with a first buy: create the token account, buy |
| Spot trade | (create the token account), buy or sell, tend. If the vault cannot pay a sale: `tend` with back = 1 in front of it |
| First perp trade | open_portfolio, Core 6 (deposit), tend, Core 23 |
| Perp trade | tend, Core 10 for the taker if one of his other markets moved, Core 23. Core 23 must stand in the transaction itself, not inside another program (1031) |
| Deposit, withdraw | Core 6; Core 10 and Core 7 with every market in which the user holds a position. A gain can be taken out when the losers have paid: Core 10 for them |
| Takeover (keeper) | tend, Core 10 for both, Core 15, Core 23 with the reduce flag. If the whole position does not pay, a smaller piece of it does: the vault's price for a large trade is worse than the fee of a takeover |
| Broke position (keeper) | tend, Core 12 for its owner, tend, then Core 10 and 13 for everybody whose units are worth no contract |
| End of a market (keeper) | Core 10 or 12 for all, 13 for all, 16, 17 for every waiting gain, tend, 26, then `open` |

A client reads the keys of market and maker from the coin account. The first price needs a later slot than the market. So perp trading opens one slot
(0.2 s) after the launch, with the first `tend`. A market whose price is older than 1,512,000 slots needs a `tend` before anything else works
in it.

## 10. Errors

| Code | Meaning |
|---:|---|
| 1000 | wrong op byte, wrong data length or wrong number of accounts |
| 1001 | wrong config account |
| 1002 | wrong coin account |
| 1003 | a key does not match the one stored in the coin or config |
| 1004 | not the admin |
| 1005 | not the creator |
| 1006 | not the pending creator or admin |
| 1007 | nothing to claim |
| 1008 | bad parameter in the config |
| 1009 | the mint is not fit for a launch |
| 1010 | the address is not the one of the seeds, or the account already exists |
| 1011 | unknown tier |
| 1012 | a program account is not the expected program |
| 1013 | a signature is missing |
| 1020 | amount too small |
| 1021 | slippage: the result is worse than the limit |
| 1022 | the vault's money is out as collateral, tend first or try less |
| 1030 | quote: bad request |
| 1031 | quote: the caller is not Core's op 23 |
| 1032 | quote: wrong maker or market |
| 1033 | quote: the price is old |
| 1034 | quote: the vault's position has changed, tend first |
| 1035 | quote: the limit of the vault is reached |

Core uses 100 to 130, Token uses small numbers. An error of the pad inside Core's op 23 comes back with its own number.

## 11. Repository

```
programs/core/                  our build of Percolator Core (Lake project on percolator-lean)
programs/pad/                   the pad program (Lake project on lean-svm): Pad, Proofs, and Kit with three files of the Lean Solana Kit
networks/                       the addresses of each network
scripts/                        build, local chain, end to end
tests/                          LiteSVM, exact model, attack search
sdk/                            TypeScript
keeper/                         TypeScript
app/                            the site (Next.js)
docs/                           the engine's records, the attack search, the site, the local chain
build/                          not part of the repository
```

## 12. Proofs and tests

Every build is certified: Lean's kernel checks that the bytecode does what the Lean program says, and without that certificate there is no file.

`programs/pad/Proofs` has 190 theorems about the very functions that the program is compiled from, with no `sorry` and only Lean's three axioms:

- `sell_coins`, `buy_coins`, spot buy and sell and the quote: the results are the formulas of this file on unbounded numbers; `x * y` does not fall; no
  coin appears or disappears (I1, I2); I4 holds.
- a sale never pays more than the curve gives, and with `extra` it leaves the vault at most the free part of new exposure.
- what `quote` accepts keeps I8, and so do the money and the price of `tend`. With I8 no closing needs more margin than the vault has.
- the quote's price is never better for the taker than the mark or than the curve; a fill is never larger than asked; an opening fill respects the
  limits; a reducing fill is never cut; I6 holds.
- the next price is inside Core's step, above 0 and at most 10^12.
- what `spare` allows keeps I7.
- the step from curve to pool loses no coin, and the price does not fall.

`quote` is proven as a whole instruction, the others function by function. What Core and the Token program do with a call is not part of the proofs.
Core's margin rule stands in them as an assumption.

Tests:

1. Every instruction on LiteSVM with the real Core: success, every refusal, every wrong account.
2. An exact Python model written from this file alone, compared with the program after every step of long random histories.
3. The invariants of 5.4 after every step.
4. An attack search on an exact model, and the attacks it found step by step on the built programs.
5. End to end on a local validator through the SDK, the keeper and the site.

## 13. Open questions

- Whether the vault's earnings may raise the limits (D7).
- Who runs the keeper on mainnet, and with how much money.
- Audit before other people's money is in it.

## 14. Decisions

| | Decision | Why |
|---|---|---|
| D1 | Lean 4 with lean-svm (`8393f43f`, the revision that Percolator uses) and three files of the Lean Solana Kit v0.2.0 | the program and the proofs about it are one text, and the compiler proves its output. The kit as a whole needs an older lean-svm, so the files are copied and four proofs adapted |
| D2 | Percolator as the risk engine, own deployment with three narrower operations | every new contract comes from a vault, and every price from a curve |
| D3 | USDC as quote and collateral | Core refuses wrapped SOL |
| D4 | Curve and pool in one account, no external DEX at sell-out | the vault trades on the curve in the same instruction, for as long as the coin exists |
| D5 | 1% spot fee: 40% vault, 30% creator, 30% protocol. Perps cost only the spread, 0.5% per side, and no funding | the vault owns the coins behind the longs, so nobody has to be paid for holding the other side |
| D6 | 5% of the supply is the vault's stock | it sells them to open shorts, and they back what longs win |
| D7 | Limits per side, 3% of the coins that the curve still has | the attack search |
| D8 | Whoever crashes the price pays what that costs the vault, also a holder with a large bag | the attack search |
| D9 | 2x, 3x, 5x; 3x is the default | at 10x a move of 2.7% would liquidate |
| D10 | No admin over a launched coin | the admin only sets terms for later launches |
| D11 | The vault holds the coins of every open long until it ends, and never trades because the price moved | the attack search |
| D12 | The perp price waits in three cases (section 4), spot trading never does | the attack search |
