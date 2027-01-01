"""The end of a sale and the move to Raydium, with Raydium's real program (SPEC 6.7 and 6.13 to 6.15).

    .venv/Scripts/python.exe tests/test_move.py [part of a test's name]

It needs build/raydium: `node scripts/raydium.ts` reads the program and two accounts from mainnet, once.
"""
from __future__ import annotations

import sys
from dataclasses import replace
from math import isqrt
from pathlib import Path
from struct import pack, pack_into
from typing import Callable, Sequence

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.account import Account  # noqa: E402
from solders.address_lookup_table_account import AddressLookupTableAccount  # noqa: E402
from solders.compute_budget import set_compute_unit_limit  # noqa: E402
from solders.instruction import AccountMeta, Instruction  # noqa: E402
from solders.message import MessageV0  # noqa: E402
from solders.pubkey import Pubkey  # noqa: E402
from solders.transaction import VersionedTransaction  # noqa: E402

from lib import raydium  # noqa: E402
from lib.core import SYSTEM_PROGRAM, TOKEN_PROGRAM, Status  # noqa: E402
from lib.keeper import bury, portfolio_of  # noqa: E402
from lib.pad import (FIRST_MONEY, PART, PATIENCE, PAUSE, RAYDIUM, RAYDIUM_AUTHORITY, RAYDIUM_FEES, Coin, ConfigTerms,  # noqa: E402
                     Err, Event, on_raydium)
from lib.raydium import AMM_CONFIG, AmmConfig, PoolState, collect_fees, quote, swap  # noqa: E402
from lib.tokens import SOL_MINT, ata, create_ata, pay, sync, transfer  # noqa: E402
from lib.world import COIN, NOBODY, PACKET, SOL, SU, Reply, User, World  # noqa: E402

NOT_APPROVED = 6000  # Raydium: this config takes no new pools, or nobody may trade in the pool
SEEDS, ADDRESS, TOKEN_OWNER, PROGRAM_ID = 2006, 2012, 2015, 3008  # what Raydium says to an account that is not the right one
LEAST = 329_600  # lamports that an empty account must hold
NEW = {"lp_mint": 82, "pool": 637, "observations": 4075, "pool_sol": 165, "pool_coins": 165}  # bytes of the accounts of a new pool


def sol(n: float) -> str:
    return f"{n / SOL:,.4f} SOL"


def price(coin: Coin) -> int:
    return coin.x * 10**10 // coin.y


def later(w: World, seconds: int = 2) -> None:
    """Raydium looks at the time and opens a pool one second after it was made."""
    clock = w.vm.get_clock()
    clock.unix_timestamp += seconds
    w.vm.set_clock(clock)
    w.next(4 * seconds)


def sold_out(terms: ConfigTerms = ConfigTerms(), tier: int = 1) -> tuple[World, Pubkey, User]:
    """ann buys the whole sale."""
    w = World(terms)
    ann = w.user(1_000)
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 2 * SOL)
    w.next()
    w.tend(mint)
    assert w.buy(ann, mint, 200 * SOL).of(Event.LAST_BUY)
    return w, mint, ann


def move_ixs(w: World, mint: Pubkey, payer: Pubkey, amm_config: Pubkey = AMM_CONFIG) -> list[Instruction]:
    mover = w.places(mint).mover
    return [create_ata(payer, mover, SOL_MINT), create_ata(payer, mover, mint), w.pad.migrate(payer, mint, amm_config)]


def move(w: World, mint: Pubkey, payer: User, fails: int | str | None = None) -> Reply:
    return w.send(move_ixs(w, mint, payer.id), [payer.key], fails)


def moved() -> tuple[World, Pubkey, User]:
    w, mint, ann = sold_out()
    move(w, mint, w.user())
    later(w)
    return w, mint, ann


def pool_of(w: World, mint: Pubkey) -> tuple[PoolState, int, int]:
    """Raydium's record, and the SOL and the coins that a trade counts with."""
    p, state = w.pad.pool_of(mint), PoolState.decode(w.data(w.places(mint).pool))
    return (state, *state.reserves(w.tokens(p.pool_sol), w.tokens(p.pool_coins)))


def cost_of(w: World) -> int:
    """What the move takes out of the money that waits: Raydium's price, the rent of the new accounts and the LP account, and 0.01 SOL."""
    return AmmConfig.decode(w.data(AMM_CONFIG)).new_pool + sum(w.rent(size) for size in (*NEW.values(), 165)) + FIRST_MONEY


def change(w: World, address: Pubkey, offset: int, value: bytes) -> None:
    """Another number in an account."""
    account = w.vm.get_account(address)
    data = bytearray(account.data)
    data[offset:offset + len(value)] = value
    w.vm.set_account(address, Account(account.lamports, bytes(data), account.owner))


# the sell-out


def after_sale(before: Coin, used: int) -> tuple[int, int, int, int, int]:
    """x, y, stock, aside and out behind the last buy."""
    x, y = before.x + used, before.y_end
    real = x - before.x0
    aside = real * before.out // (before.lp + before.out)
    out = min(before.out, aside * y // x)
    kept = min(before.lp, (real - aside) * y // x)
    return real - aside, kept, before.stock + before.out - out + before.lp - kept, aside, out


def test_sell_out() -> str:
    """The last buy opens the coin's own pool at the same price, and puts aside what goes to Raydium. In the same transaction and after it
    everybody can trade."""
    w = World()
    ann, ben = w.user(1_000), w.user(1_000)
    mint = w.launch(ann)
    for n in range(8):
        w.buy(ann if n % 2 else ben, mint, 9 * SOL)
        w.sell(ben, mint, w.tokens(ben.coins[mint]) // 3)
        w.next()
        w.tend(mint)
    before, vault, mine = w.coin(mint), w.tokens(w.places(mint).sol_vault), w.tokens(w.coins_of(ben, mint))
    w.send([w.pad.buy(ben.id, mint, ben.coins[mint], 50 * SOL)], [ben.key])
    coin = w.coin(mint)
    used = coin.x + coin.aside + before.x0 - before.x
    assert (coin.x, coin.y, coin.stock, coin.aside, coin.out) == after_sale(before, used)
    assert (coin.status, coin.x0, coin.y_end, coin.lp, coin.ended, coin.pool) == (2, 0, 0, 0, w.slot, NOBODY)
    assert w.tokens(w.places(mint).coin_vault) == coin.in_vault and w.tokens(ben.coins[mint]) == mine + before.y - before.y_end
    assert w.tokens(w.places(mint).sol_vault) == vault + used + used // 100
    last = (before.x + used) * 10**10 // before.y_end
    assert 0 <= price(coin) - last <= 1 and abs(coin.aside * 10**10 // coin.out - last) <= 1
    assert w.tokens(w.places(mint).sol_vault) >= coin.aside + coin.claim, "enough for both pools"
    return (f"{sol(coin.aside)} and {coin.out / COIN:,.0f} coins wait, {sol(coin.x)} and {coin.y / COIN:,.0f} coins are in the pool, "
            f"price {last:,}")


def test_trades_around_the_sell_out() -> str:
    """One transaction buys the last coins, buys more from the new pool, sells, gives Core a price and moves the coin."""
    w = World()
    ann = w.user(1_000)
    mint = w.launch(ann)
    w.buy(ann, mint, 70 * SOL)
    w.next()
    coins, before = ann.coins[mint], w.coin(mint)
    buy, sale = w.pad.buy(ann.id, mint, coins, 20 * SOL), w.pad.sell(ann.id, mint, coins, 10**6 * COIN)
    reply = w.send([buy, buy, w.pad.tend(mint), sale, *move_ixs(w, mint, ann.id), sale], [ann.key])
    assert [e[0] for e in reply.events if e[0] > 100][:4] == [104, 102, 109, 103]  # the log ends before the move has its line
    assert w.coin(mint).seq == before.seq + 4 and w.market(mint).markPrice == w.coin(mint).mark > before.mark
    later(w)
    for _ in range(3):
        w.buy(ann, mint, SOL)
        w.sell(ann, mint, 10**6 * COIN)
        w.next()
        w.tend(mint)
    return f"{reply.units:,} units"


# the move


def test_move() -> str:
    """A stranger makes the pool. He ends with exactly 0.01 SOL more, all LP tokens are gone, and the mover has nothing."""
    w, mint, _ = sold_out()
    eve, c, p = w.user(), w.places(mint), w.pad.pool_of(mint)
    coin, vaults = w.coin(mint), (w.tokens(c.sol_vault), w.tokens(c.coin_vault))
    config, fees, cost = AmmConfig.decode(w.data(AMM_CONFIG)), w.tokens(RAYDIUM_FEES), cost_of(w)
    reply = move(w, mint, eve)
    assert reply.of(Event.MOVE) == [(coin.aside - cost, coin.out, cost, 0)]
    after, (state, in_sol, in_coins) = w.coin(mint), pool_of(w, mint)
    assert after == replace(coin, out=0, aside=0, pool=c.pool)
    assert (w.tokens(c.sol_vault), w.tokens(c.coin_vault)) == (vaults[0] - coin.aside, vaults[1] - coin.out)
    assert after.in_vault == vaults[1] - coin.out
    assert w.sol(eve) == SOL + FIRST_MONEY and w.tokens(RAYDIUM_FEES) == fees + config.new_pool
    assert (in_sol, in_coins) == (w.tokens(p.pool_sol), w.tokens(p.pool_coins)) == (coin.aside - cost, coin.out)
    assert (state.amm_config, state.creator, state.sol_mint, state.mint) == (AMM_CONFIG, c.mover, SOL_MINT, mint)
    assert (state.sol_vault, state.coin_vault, state.lp_mint, state.observations) == (p.pool_sol, p.pool_coins, p.lp_mint, p.observations)
    assert (state.status, state.creator_fee_on, state.has_creator_fee, state.open_time) == (0, 1, 1, w.vm.get_clock().unix_timestamp + 1)
    lp = w.data(p.lp_mint)
    assert int.from_bytes(lp[36:44], "little") == 0 and state.lp_supply == isqrt(in_sol * in_coins), "nobody has LP tokens"
    assert w.lamports(c.mover) == 0 and w.data(p.mover_sol) is None and w.data(p.mover_lp) is None and w.tokens(p.mover_coins) == 0
    there, own = in_sol * 10**10 // in_coins, price(after)
    assert 0.995 < there / own < 1
    move(w, mint, eve, fails=Err.MOVED)
    w.next(PATIENCE)
    w.send([w.pad.keep(mint)], [eve.key], fails=Err.MOVED)
    return (f"{sol(in_sol)} and {in_coins / COIN:,.0f} coins are on Raydium, price {there:,} there and {own:,} here, cost {sol(cost)}, "
            f"{reply.units:,} units, {reply.size} bytes")


def test_fees() -> str:
    """Trades on Raydium bring what the formula says. What the pool's creator gets of them goes half to the coin's creator and half to the
    protocol."""
    w, mint, ann = moved()
    c, p, eve, config = w.places(mint), w.pad.pool_of(mint), w.user(), AmmConfig.decode(w.data(AMM_CONFIG))
    w.token_account(SOL_MINT, ann.id, 100 * SOL, ann.wrapped)
    w.token_account(mint, ann.id, 10**8 * COIN, ata(ann.id, mint))
    volume = fees = 0
    for n in range(20):
        buys, amount = n % 2 == 0, (n + 1) * SOL // 3 if n % 2 == 0 else (n + 1) * 10**6 * COIN
        state, in_sol, in_coins = pool_of(w, mint)
        brings = quote(config, in_sol, in_coins, buys, amount)
        to = ann.wrapped if not buys else ata(ann.id, mint)
        had = w.tokens(to)
        w.send([swap(w.pad, ann.id, mint, buys, amount, brings.out)], [ann.key])
        assert w.tokens(to) - had == brings.out and pool_of(w, mint)[0].creator_sol - state.creator_sol == brings.creator
        volume, fees = volume + (amount if buys else brings.out), fees + brings.creator
        later(w)
    assert pool_of(w, mint)[0].creator_coins == 0, "the creator's fee is in SOL only"
    before, vault = w.coin(mint), w.tokens(c.sol_vault)
    w.send([w.pad.collect(mint)], [eve.key], fails=Err.KEY)  # the mover has no account for SOL
    reply = w.send([collect_fees(w.pad, eve.id, mint), w.pad.collect(mint)], [eve.key])
    got, coin = w.tokens(c.sol_vault) - vault, w.coin(mint)
    assert reply.of(Event.COLLECT) == [(got, got // 2, 0, 0)] and got == fees - fees * 5 // 100
    assert (coin.creator_owed - before.creator_owed, coin.protocol_owed - before.protocol_owed) == (got // 2, got - got // 2)
    assert w.sol(eve) == SOL - w.rent(165) and w.tokens(p.mover_sol) == 0
    w.send([w.pad.collect(mint)], [eve.key], fails=Err.NOTHING)
    for claim, who in (w.pad.claim_creator(ann.id, mint), ann.id), (w.pad.claim_protocol(mint, w.treasury), w.treasury):
        had = w.lamports(who)
        w.send([claim], [ann.key])
        owed = coin.creator_owed if who == ann.id else coin.protocol_owed
        assert w.lamports(who) - had == owed
    assert w.coin(mint).owed == 0
    return (f"{sol(volume)} of trades, {sol(got)} for the coin, {got / volume:.3%}, {reply.units:,} units and {reply.size} bytes for both "
            f"steps")


def part(coin: Coin) -> tuple[int, int]:
    """What the next call of op 16 takes: a 512th of the pool at most, of its money and of its coins."""
    money = min(coin.aside, coin.x // PART, coin.y // PART * coin.aside // coin.out)
    return money, coin.out * money // coin.aside


def test_keep() -> str:
    """If nobody moves the coin for seven days, its own pool gets all that waits, in parts with 50 slots between them."""
    w, mint, ann = sold_out()
    w.buy(ann, mint, 5 * SOL)
    start, keep, parts = w.coin(mint), w.pad.keep(mint), 0
    w.next(PATIENCE - 1)
    while (before := w.coin(mint)).aside:
        w.send([keep], [ann.key], fails=Err.EARLY)
        w.next()
        reply, (money, coins) = w.send([keep], [ann.key]), part(before)
        after = replace(before, x=before.x + money, y=before.y + coins, aside=before.aside - money, out=before.out - coins,
                        ended=w.slot - PATIENCE + PAUSE)
        assert w.coin(mint) == after and reply.of(Event.KEEP) == [(money, coins, after.x, after.y)]
        w.next(PAUSE - 1)
        parts += 1
    assert (before.x, before.y, before.out) == (start.x + start.aside, start.y + start.out, 0)
    w.send([keep], [ann.key], fails=Err.MOVED)
    move(w, mint, ann, fails=Err.MOVED)
    w.sell(ann, mint, w.tokens(ann.coins[mint]))
    w.tend(mint)
    return (f"{sol(start.x)} in the pool before and {sol(before.x)} after {parts} parts, price {price(start):,} and {price(before):,}, "
            f"{reply.units:,} units")


def test_move_between_two_parts() -> str:
    """As long as something waits Raydium may have it, at the price of the sell-out."""
    w, mint, ann = sold_out()
    w.next(PATIENCE)
    for _ in range(160):
        w.send([w.pad.keep(mint)], [ann.key])
        w.next(PAUSE)
    coin, ben = w.coin(mint), w.user()
    move(w, mint, ben)
    _, in_sol, in_coins = pool_of(w, mint)
    assert (in_sol, in_coins) == (coin.aside - cost_of(w), coin.out) and w.sol(ben) == SOL + FIRST_MONEY
    w.send([w.pad.keep(mint)], [ann.key], fails=Err.MOVED)
    return f"{sol(coin.x)} in the coin's own pool and {sol(in_sol)} in the one on Raydium"


def test_trades_around_a_part() -> str:
    """Who trades before and behind a part pays more for it than he gets, even the creator, who gets half of the fee back. The price may
    be up to thirty times that of the sell-out, or a thirtieth of it."""
    least = SOL
    for factor in (1 / 30, 1 / 5, 1, 5, 30):
        for size in (0.01, 0.3, 1, 2, 4, 8, -0.01, -0.3, -0.8):
            w, mint, ann = sold_out()
            w.give(ann.id, 10_000 * SOL)
            coin, coins = w.coin(mint), ann.coins[mint]
            if factor > 1:
                w.buy(ann, mint, int(coin.x * (factor**0.5 - 1)))
            elif factor < 1:
                w.sell(ann, mint, int(coin.y * (factor**-0.5 - 1)))
            w.next(PATIENCE)
            coin, had, bag = w.coin(mint), w.sol(ann), w.tokens(coins)
            if size > 0:
                w.sell(ann, mint, min(bag, int(coin.y * size)))
            else:
                w.buy(ann, mint, int(coin.x * (1 / (1 + size) - 1)))
            w.send([w.pad.keep(mint)], [ann.key])
            now, more = w.coin(mint), bag - w.tokens(coins)
            if more > 0:
                w.buy(ann, mint, -(-now.x * more // (now.y - more)))
            else:
                w.sell(ann, mint, -more)
            lost = had - w.sol(ann) + coin.creator_owed - w.coin(mint).creator_owed
            assert lost > 0, f"{sol(-lost)} with {size} of the pool at {factor:.3f} times the price"
            least = min(least, lost)
    return f"she loses {sol(least)} or more"


def test_too_soon() -> str:
    """Nothing waits while the sale goes on."""
    w = World()
    ann = w.user(100)
    mint = w.launch(ann)
    w.buy(ann, mint, 10 * SOL)
    move(w, mint, ann, fails=Err.MOVED)
    w.next(PATIENCE)
    w.send([w.pad.keep(mint)], [ann.key], fails=Err.MOVED)
    return "refused"


# who tries to stop it, and who tries to win with it


def test_gifts() -> str:
    """Nobody can block the move with SOL that he sends to one of its accounts before. The payer gets what the mover has and the rent that
    is paid already. What is more stays at the address. At the one for the pool's SOL it is a part of the pool."""
    count = 0
    for lamports in LEAST, 754_475, 5 * SOL:
        for name in "mover", "mover_lp", *NEW:
            w, mint, _ = sold_out()
            eve, ben, c, p, coin = w.user(100), w.user(), w.places(mint), w.pad.pool_of(mint), w.coin(mint)
            w.send([pay(eve.id, getattr(c if name in ("mover", "pool") else p, name), lamports)], [eve.key])
            move(w, mint, ben)
            saved = min(lamports, w.rent(NEW[name])) if name in NEW else lamports
            _, in_sol, in_coins = pool_of(w, mint)
            assert w.sol(ben) == SOL + FIRST_MONEY + saved and w.lamports(c.mover) == 0, name
            assert in_coins == coin.out and in_sol == coin.aside - cost_of(w) + (lamports - saved if name == "pool_sol" else 0), name
            count += 1
    return f"{count} gifts"


def test_accounts_of_the_mover() -> str:
    """Somebody else made the mover's accounts and sent SOL and coins to them. The SOL is for the payer, the coins stay where they are."""
    w, mint, ann = sold_out()
    eve, ben, c, p = w.user(100), w.user(), w.places(mint), w.pad.pool_of(mint)
    gift, coins = 3 * SOL, 10**6 * COIN
    w.send([create_ata(eve.id, c.mover, SOL_MINT), create_ata(eve.id, c.mover, mint), pay(eve.id, p.mover_sol, gift), sync(p.mover_sol),
            pay(eve.id, p.mover_sol, 777)], [eve.key])
    w.send([transfer(ann.coins[mint], mint, p.mover_coins, ann.id, coins)], [ann.key])
    coin = w.coin(mint)
    move(w, mint, ben)
    assert w.sol(ben) == SOL + FIRST_MONEY + gift + 777 + 2 * w.rent(165)
    assert w.tokens(p.mover_coins) == coins and pool_of(w, mint)[2] == coin.out and w.data(p.mover_sol) is None
    return f"the payer has {sol(w.sol(ben) - SOL)} more"


def test_price_before_the_move() -> str:
    """Who moves the price of the coin's own pool just before the move changes nothing in the new pool, and loses his fees."""
    w, mint, ann = sold_out()
    eve, c = w.user(1_000), w.places(mint)
    coin, had = w.coin(mint), w.sol(eve)
    coins = w.coins_of(eve, mint)
    w.send([w.pad.buy(eve.id, mint, coins, 100 * SOL), *move_ixs(w, mint, eve.id)], [eve.key])
    _, in_sol, in_coins = pool_of(w, mint)
    assert in_coins == coin.out and in_sol < coin.aside and w.coin(mint).pool == c.pool
    w.sell(eve, mint, w.tokens(coins))
    lost = had + FIRST_MONEY - w.sol(eve)
    assert lost > 0
    return f"he lost {sol(lost)}"


SHORT = ConfigTerms(lp=10**10, out=196_600_000 * COIN - 10**10)  # nearly all of the money goes to Raydium


def bag(how: str) -> tuple[int, int]:
    """Somebody sells a tenth of all coins into the coin's own pool, takes the largest short at the bottom and buys back: `at once`, `later`
    when the short is broke, or `at the end`, when it owes so much that the market ends with it. Returns what he lost, and how many coins
    the vault has less."""
    w, mint, ann = moved()
    w.tend(mint)
    w.next()
    eve, size = w.user(100), 100_000_000 * COIN
    coins = w.coins_of(eve, mint)
    w.send([transfer(ann.coins[mint], mint, coins, ann.id, size)], [ann.key])
    w.deposit(eve, SOL)
    before, had = w.coin(mint), w.sol(eve) + w.equity(eve)

    def back(x: int) -> None:
        """He buys until the curve has this much money."""
        w.buy(eve, mint, x - w.coin(mint).x)

    w.sell(eve, mint, size)
    w.short(eve, mint, 100_000_000)
    assert w.position(eve, mint) * SU < -4_000_000 * COIN, "nobody had a position, so the mark was at the bottom at once"
    w.withdraw(eve, w.portfolio(eve).withdrawable)
    if how == "at once":
        back(before.x)
    while w.equity(eve) + (w.market(mint).bankruptcyBuffer if how == "at the end" else 0) > 0:
        coin = w.coin(mint)
        if how != "at once":
            # as far as there is no charge: until the coins that the vault has sold cost it 3 bps of x more than Core brings
            sold = coin.net_short * SU
            most = coin.mark / 10**10 + 0.0003 * coin.x / sold
            goal = int((((most * sold) ** 2 + 4 * most * coin.x * coin.y) ** 0.5 - most * sold) / 2)
            if goal > coin.x + 10**6:
                back(goal)
        w.next()
        w.tend(mint)
        if w.equity(eve) > 0:
            w.refresh(eve)  # he pays what he has lost, or the mark would wait for it
    bury(w, portfolio_of(w, eve))
    assert w.market(mint).status == (Status.WIND_DOWN if how == "at the end" else Status.ACTIVE)
    w.next()
    w.tend(mint)
    if how != "at once":
        back(before.x)
    after = w.coin(mint)
    worth = (w.tokens(coins) - size) * after.x // after.y
    return had - w.sol(eve) - max(0, w.equity(eve)) - worth, before.stock - after.stock


def test_bag() -> str:
    """Somebody who has pressed the price down himself makes the vault sell its coins at the bottom. He does not get them: a buy pays for
    what it costs the vault, and if his short ends first, the vault buys them back at the bottom too."""
    said = []
    for how in ("at once", "later", "at the end"):
        lost, missing = bag(how)
        assert lost > 0 and missing < 300_000 * COIN, f"{how}: he lost {sol(lost)}, and the vault has {missing // COIN:,} coins less"
        said.append(f"{how} {sol(lost)} lost and {missing // COIN:,} coins of the vault gone")
    return ", ".join(said)


def test_money_is_out() -> str:
    """The vault has less than what waits, because a part is collateral in Core. The move and all sales have to wait until `tend` brings it
    back."""
    w = World(SHORT)
    ann = w.user(1_000)
    mint = w.launch(ann)
    w.next()
    w.buy(ann, mint, 79 * SOL)
    w.tend(mint)
    w.send([w.pad.claim_creator(ann.id, mint), w.pad.claim_protocol(mint, w.treasury)], [ann.key])
    w.buy(ann, mint, 2 * SOL)
    vault, coin = w.tokens(w.places(mint).sol_vault), w.coin(mint)
    assert coin.status == 2 and vault < coin.aside, f"{vault} is enough for {coin.aside}"
    move(w, mint, ann, fails=Err.CASH)
    w.sell(ann, mint, 10**6 * COIN, fails=Err.CASH)
    w.next()
    w.send([w.pad.tend(mint, 1), *move_ixs(w, mint, ann.id)], [ann.key])
    return f"{sol(coin.aside - vault)} were missing of {sol(coin.aside)}"


def test_less_than_the_cost() -> str:
    """If what waits does not pay for a pool, it can only be kept."""
    w, mint, ann = sold_out(ConfigTerms(lp=196_500_000 * COIN, out=100_000 * COIN))
    coin = w.coin(mint)
    move(w, mint, ann, fails=Err.SMALL)
    w.next(PATIENCE)
    w.send([w.pad.keep(mint)], [ann.key])
    return f"{sol(coin.aside)} waited"


# Raydium's own rules


def test_price_of_a_pool() -> str:
    """The coin pays what Raydium asks, but no more than 1 SOL."""
    paid = []
    for asked, fails in (0, None), (1, None), (SOL, None), (SOL + 1, Err.PARAMS):
        w, mint, ann = sold_out()
        change(w, AMM_CONFIG, 36, pack("<Q", asked))
        ben, coin, fees = w.user(), w.coin(mint), w.tokens(RAYDIUM_FEES)
        move(w, mint, ben, fails)
        if fails is None:
            assert w.sol(ben) == SOL + FIRST_MONEY and w.tokens(RAYDIUM_FEES) - fees == asked
            paid.append(coin.aside - pool_of(w, mint)[1])
    return ", ".join(sol(n) for n in paid)


def test_no_new_pools() -> str:
    """Raydium takes no pool with this config: after seven days the coin keeps its money. Or the admin names another config."""
    w, mint, ann = sold_out()
    change(w, AMM_CONFIG, 9, b"\1")
    move(w, mint, ann, fails=NOT_APPROVED)
    other = w.new_key().pubkey()
    account = w.vm.get_account(AMM_CONFIG)
    w.vm.set_account(other, Account(account.lamports, account.data[:9] + b"\0" + account.data[10:], RAYDIUM))
    w.send([w.pad.set_config(w.admin.pubkey(), w.treasury, other, w.terms)], [w.admin])
    w.send(move_ixs(w, mint, ann.id, other), [ann.key])
    w, mint, ann = sold_out()
    change(w, AMM_CONFIG, 9, b"\1")
    w.next(PATIENCE)
    move(w, mint, ann, fails=NOT_APPROVED)
    w.send([w.pad.keep(mint)], [ann.key])
    return "refused, then kept"


def test_wrong_accounts() -> str:
    """Every account of the move but the payer has one right address."""
    w, mint, ann = sold_out()
    eve, c, p = w.user(1_000), w.places(mint), w.pad.pool_of(mint)
    other = w.launch(eve)
    d, q = w.places(other), w.pad.pool_of(other)
    w.send(move_ixs(w, mint, eve.id)[:2], [eve.key])
    copy = w.new_key().pubkey()
    w.vm.set_account(copy, Account(10**9, w.vm.get_account(AMM_CONFIG).data, RAYDIUM))
    fake = w.new_key().pubkey()
    w.vm.add_program(fake, (raydium.FILES / "program.so").read_bytes())
    usual = on_raydium("pool", AMM_CONFIG, SOL_MINT, mint)
    wrong: list[tuple[int, Pubkey, int | str]] = [
        (1, d.coin, Err.KEY), (1, d.market, Err.COIN), (1, w.treasury, Err.COIN),
        (2, d.sol_vault, Err.KEY), (2, w.token_account(SOL_MINT, c.coin, 200 * SOL), Err.KEY),
        (3, d.coin_vault, Err.KEY), (3, w.token_account(mint, c.coin, 10**15), Err.KEY),
        (4, d.mover, Err.ADDRESS), (4, w.treasury, Err.ADDRESS),
        (5, d.pool, Err.ADDRESS), (5, usual, Err.ADDRESS), (5, w.new_key().pubkey(), Err.ADDRESS),
        (6, w.token_account(SOL_MINT, eve.id, 0), TOKEN_OWNER), (6, w.token_account(mint, c.mover, 0), 3),
        (7, w.token_account(mint, eve.id, 0), TOKEN_OWNER), (7, w.token_account(SOL_MINT, c.mover, 0), 3),
        (8, q.mover_lp, "MissingAccount"), (8, w.token_account(mint, c.mover, 0), "MissingAccount"),
        (9, copy, Err.CONFIG), (9, d.coin, Err.CONFIG),
        (10, copy, Err.KEY), (10, w.pad.dex, Err.KEY),
        (11, c.hand, SEEDS), (12, other, Err.KEY), (13, other, Err.KEY), (14, q.lp_mint, SEEDS),
        (15, q.pool_sol, SEEDS), (16, q.pool_coins, SEEDS), (17, w.token_account(SOL_MINT, eve.id, 0), ADDRESS),
        (18, q.observations, SEEDS), (19, copy, Err.PROGRAM), (20, fake, PROGRAM_ID), (21, fake, Err.PROGRAM), (22, fake, Err.PROGRAM)]
    good = w.pad.migrate(eve.id, mint, AMM_CONFIG)
    for place, key, error in wrong:
        metas = list(good.accounts)
        metas[place] = AccountMeta(key, False, metas[place].is_writable)
        reply = w.try_send([Instruction(good.program_id, bytes(good.data), metas)], [eve.key])
        assert reply.error == error, f"{key} at place {place}: {reply.error}\n" + "\n".join(reply.logs)
    w.send([Instruction(good.program_id, bytes(good.data), good.accounts[:-1])], [eve.key], fails=Err.CALL)
    w.send([Instruction(good.program_id, b"\x0e\0", good.accounts)], [eve.key], fails=Err.CALL)
    w.send([Instruction(good.program_id, bytes(good.data), [good.accounts[1], *good.accounts[1:]])], [eve.key], fails=Err.CALL)
    w.send([good], [eve.key])
    return f"{len(wrong)} accounts refused at {len({place for place, *_ in wrong})} places"


def test_wrong_accounts_of_collect() -> str:
    w, mint, ann = moved()
    c, eve = w.places(mint), w.user(100)
    other = w.launch(eve)
    d = w.places(other)
    w.token_account(SOL_MINT, c.mover, SOL, ata(c.mover, SOL_MINT))
    good = w.pad.collect(mint)
    wrong: list[tuple[int, Pubkey, int | str]] = [
        (0, d.coin, Err.KEY), (0, w.pad.config, Err.COIN), (1, d.sol_vault, Err.KEY), (1, w.token_account(SOL_MINT, c.coin, 0), Err.KEY),
        (2, d.mover, Err.ADDRESS), (3, w.token_account(SOL_MINT, eve.id, SOL), 4), (3, d.coin, Err.KEY),
        (3, w.token_account(mint, c.mover, 5), 3), (4, mint, 3), (5, RAYDIUM, Err.PROGRAM)]
    for place, key, error in wrong:
        metas = list(good.accounts)
        metas[place] = AccountMeta(key, False, metas[place].is_writable)
        reply = w.try_send([Instruction(good.program_id, bytes(good.data), metas)], [eve.key])
        assert reply.error == error, f"{key} at place {place}: {reply.error}\n" + "\n".join(reply.logs)
    w.send([good], [eve.key])
    return f"{len(wrong)} refused"


# sizes


def shared(w: World) -> list[Pubkey]:
    """The accounts of the move that are the same for every coin."""
    return [w.pad.config, AMM_CONFIG, RAYDIUM_AUTHORITY, SOL_MINT, RAYDIUM_FEES, TOKEN_PROGRAM, SYSTEM_PROGRAM, RAYDIUM]


def with_table(w: World, instructions: Sequence[Instruction], payer: User, keys: Sequence[Pubkey]) -> tuple[int, int]:
    """Sends a transaction that takes these keys from a lookup table. Returns its bytes and its units."""
    address, owner = w.new_key().pubkey(), Pubkey.from_string("AddressLookupTab1e1111111111111111111111111")
    head = bytearray(56)
    pack_into("<IQQBB", head, 0, 1, 2**64 - 1, 0, 0, 0)
    w.vm.set_account(address, Account(SOL, bytes(head) + b"".join(map(bytes, keys)), owner))
    w.next()
    message = MessageV0.try_compile(payer.id, list(instructions), [AddressLookupTableAccount(address, list(keys))], w.vm.latest_blockhash())
    transaction = VersionedTransaction(message, [payer.key])
    result = w.vm.send_transaction(transaction)
    assert hasattr(result, "compute_units_consumed"), result
    return len(bytes(transaction)), result.compute_units_consumed()


def test_sizes() -> str:
    """The move fits into a transaction, with and without a lookup table."""
    w, mint, _ = sold_out()
    eve = w.user()
    steps = [set_compute_unit_limit(200_000), *move_ixs(w, mint, eve.id)]
    plain = len(bytes(w.transaction(steps, [eve.key])))
    size, units = with_table(w, steps, eve, shared(w))
    assert w.coin(mint).pool == w.places(mint).pool and size < plain <= PACKET
    return f"{plain} bytes without a lookup table, {size} with one of {len(shared(w))} keys, {units:,} units"


def test_move_behind_the_last_buy() -> str:
    """Who buys the last coins moves the coin in the same transaction. Then the two pools start with one price, and nobody can trade them
    against each other. With a `tend` behind it that needs a lookup table."""
    w = World()
    ann, ben = w.user(1_000), w.user(1_000)
    mint = w.launch(ann)
    w.buy(ann, mint, 70 * SOL)
    w.next()
    w.tend(mint)
    w.next()
    before, coins = w.coin(mint), ata(ben.id, mint)
    steps = [set_compute_unit_limit(300_000), create_ata(ben.id, ben.id, mint), w.pad.buy(ben.id, mint, coins, 20 * SOL),
             *move_ixs(w, mint, ben.id), w.pad.tend(mint)]
    alone, all_three = (len(bytes(w.transaction(steps[:n], [ben.key]))) for n in (-1, len(steps)))
    size, units = with_table(w, steps, ben, shared(w))
    coin, (_, in_sol, in_coins) = w.coin(mint), pool_of(w, mint)
    used = coin.x - before.x + before.x0 + in_sol + cost_of(w)
    assert w.sol(ben) == 1_000 * SOL - 5_000 - used - used // 100 - w.rent(165) + FIRST_MONEY and w.tokens(coins) == before.y - before.y_end
    assert coin.pool == w.places(mint).pool and coin.mark > before.mark and abs(price(coin) / (in_sol * 10**10 / in_coins) - 1) < 0.005
    assert alone <= PACKET < all_three and size <= PACKET
    return f"{alone} bytes for the buy and the move, {all_three} with a tend behind them, or {size} with a lookup table, {units:,} units"


def main() -> int:
    if not raydium.is_here():
        print("skipped: build/raydium has no program of Raydium (node scripts/raydium.ts reads it)")
        return 0
    failed, part = 0, sys.argv[1] if len(sys.argv) > 1 else ""
    tests: dict[str, Callable[[], str]] = {name[5:]: test for name, test in globals().items() if name.startswith("test_") and part in name}
    for name, test in tests.items():
        try:
            print(f"ok    {name.replace('_', ' ')}: {test()}", flush=True)
        except AssertionError as problem:
            failed += 1
            print(f"FAIL  {name.replace('_', ' ')}: {problem}", flush=True)
    return failed


if __name__ == "__main__":
    sys.exit(main())
