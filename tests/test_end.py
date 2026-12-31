"""Everything that goes wrong in a market, from the first short lock to the last account, with both real programs.

    .venv/Scripts/python.exe tests/test_end.py                     every story, half a minute
    .venv/Scripts/python.exe tests/test_end.py exits 100 200       only the total exits of the random coins 100 to 199
    .venv/Scripts/python.exe tests/test_end.py histories 100 200   only the random histories 100 to 199

`Watched` compares the coin's books with Core's behind every tend (I5, I7), and Core's vault with its records behind every step.
"""
from __future__ import annotations

import random
import sys
from collections import Counter
from pathlib import Path
from struct import pack, pack_into

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.account import Account  # noqa: E402
from solders.instruction import Instruction  # noqa: E402
from solders.pubkey import Pubkey  # noqa: E402
from solders.system_program import TransferParams, transfer  # noqa: E402

from lib import core as c  # noqa: E402
from lib import keeper as k  # noqa: E402
from lib.core import Status  # noqa: E402
from lib.keeper import Watched, follow, portfolio_of  # noqa: E402
from lib.pad import Coin, Event  # noqa: E402
from lib.pad import Err as PadErr  # noqa: E402
from lib.world import COIN, PACKET, SU, USD, Reply, User, World  # noqa: E402

Err = c.Err
PLENTY = 10**10  # size units: more than any limit of the vault


def usd(n: float) -> str:
    return f"{n / USD:,.4f}"


def curve(w: World, mint: Pubkey) -> int:
    coin = w.coin(mint)
    return coin.x * c.CONTRACT * SU // coin.y


def sell_ix(w: World, user: User, mint: Pubkey, amount: int) -> Instruction:
    return w.pad.sell(user.id, mint, user.usdc, w.coins_of(user, mint), amount)


def dump(w: World, user: User, mint: Pubkey, percent: int) -> Reply:
    """A sale as a client sends it when the vault's money is out: tend with back = 1 in front."""
    sale = sell_ix(w, user, mint, w.tokens(w.coins_of(user, mint)) * percent // 100)
    return w.send([w.pad.tend(mint, 1), sale], [user.key])


def vault(w: World, mint: Pubkey) -> int:
    """All money of a coin's vault: at home, as collateral, and in the market's buffer."""
    return w.tokens(w.places(mint).usdc_vault) + w.maker(mint).money + w.market(mint).bankruptcyBuffer


def withdraw_all(w: World, user: User) -> None:
    w.refresh(user)
    if w.portfolio(user).withdrawable:
        w.withdraw(user, w.portfolio(user).withdrawable)


def scene(bought: int, positions: dict[str, int], tier: int = 1) -> tuple[Watched, Pubkey, User, dict[str, User]]:
    """ann buys coins for so many dollars. The others open positions of so many coins, below 0 for a short, and ben keeps no more
    money in Core than the initial margin."""
    w = Watched()
    ann = w.user(1_000_000)
    mint = w.launch(ann, tier)
    w.buy(ann, mint, bought * USD)
    w.next()
    w.tend(mint)
    people = {name: w.user(10_000) for name in positions}
    for name, coins in positions.items():
        w.deposit(people[name], 500 * USD)
        w.trade(people[name], mint, coins)
    follow(w, mint)
    withdraw_all(w, people["ben"])
    return w, mint, ann, people


def against(w: World, mint: Pubkey, ann: User, side: int) -> None:
    """The curve jumps against everybody on this side."""
    if side > 0:
        dump(w, ann, mint, 95)
    else:
        w.buy(ann, mint, 4 * w.coin(mint).x // 5)


# 1. under the maintenance margin


def takeover(side: int, slowly: bool) -> str:
    w, mint, ann, who = scene(1000, {"ben": 5_000_000 * side, "eva": 1_000_000 * side})
    ben, market, tim = who["ben"], w.places(mint).market, w.user(1000)
    w.deposit(tim, 500 * USD)

    def lock_is_short() -> bool:
        w.refresh(ben)
        place = w.portfolio(ben).in_market(market)
        return place.lockedMm < place.cachedMm

    if slowly:  # the mark stays at the curve
        while not lock_is_short():
            dump(w, ann, mint, 2) if side > 0 else w.buy(ann, mint, 40 * USD)
            follow(w, mint)
    else:
        against(w, mint, ann, side)
        follow(w, mint, lock_is_short)
    w.tend(mint)  # in the same slot: the vault gets what ben has lost so far

    m, place, coin = w.market(mint), w.portfolio(ben).in_market(market), w.coin(mint)
    had = [w.portfolio(ben).money, w.portfolio(tim).money, vault(w, mint)]
    gap = abs(curve(w, mint) - m.markPrice) / m.markPrice
    taken = k.liquidate(w, tim, portfolio_of(w, ben), mint)
    q = abs(taken.contracts)
    fee, distance = c.takeover_fee(place, m, q), c._up(q * abs(taken.price - m.markPrice), c.CONTRACT)
    assert taken.contracts == side * c.takeable(place, m).needed
    has = [w.portfolio(ben).money, w.portfolio(tim).money, vault(w, mint)]
    assert [b - a for a, b in zip(had, has)] == [-fee, fee - distance, distance]
    place = w.portfolio(ben).in_market(market)
    assert place.lockedMm == place.cachedMm and w.position(tim, mint) == 0 and taken.reply.size <= PACKET
    worth, all_, shares = c.value(q, m.markPrice), c.value(5 * 10**8, m.markPrice), w.coin(mint).owed - coin.owed
    return (f"the curve is {gap:.1%} away: {usd(worth)} of {usd(all_)} taken, ben pays {usd(fee)}, the keeper gets "
            f"{usd(fee - distance)} ({(fee - distance) / worth:+.2%}), the vault {usd(distance)}, {usd(shares)} of it for creator "
            f"and protocol; {taken.reply.units:,} CU, {taken.reply.size} bytes")


def test_takeover_of_a_long() -> str:
    return takeover(1, True)


def test_takeover_of_a_short() -> str:
    return takeover(-1, True)


def test_takeover_in_a_crash() -> str:
    """The keeper takes the position at the mark and closes it at the curve, so he waits until the two have met."""
    return takeover(1, False)


def test_takeover_in_a_pump() -> str:
    return takeover(-1, False)


def test_takeover_refused() -> str:
    w, mint, ann, who = scene(1000, {"ben": 5_000_000, "eva": 5_000_000, "fay": -1_000_000})
    loser, (poor, tim) = portfolio_of(w, who["ben"]), (w.user(1000), w.user(1000))
    w.deposit(poor, 1 * USD)
    w.deposit(tim, 500 * USD)
    w.send(k.takeover_ixs(w, tim, loser, mint), [tim.key], Err.POSITION_HEALTHY)
    dump(w, ann, mint, 60)
    follow(w, mint)
    steps = k.takeover_ixs(w, tim, loser, mint)
    w.send([steps[0], steps[3]], [tim.key], "InvalidAccountData")
    w.send(k.takeover_ixs(w, poor, loser, mint), [poor.key], Err.INSUFFICIENT_MARGIN)
    w.send(k.takeover_ixs(w, who["fay"], loser, mint), [who["fay"].key], Err.INVALID_PARAMS)
    w.send(k.takeover_ixs(w, tim, portfolio_of(w, who["eva"]), mint), [tim.key], Err.POSITION_HEALTHY)
    k.liquidate(w, tim, loser, mint)
    return "healthy 116, not refreshed InvalidAccountData, a keeper without the initial margin 107, a keeper on the other side 103"


# 2. broke before anybody acts


def broke(side: int) -> str:
    """ben and eva on one side, fay on the other."""
    w, mint, ann, who = scene(1000, {"ben": 5_000_000 * side, "eva": 1_000_000 * side, "fay": -2_000_000 * side})
    ben, eva, fay = who.values()
    against(w, mint, ann, side)
    prices = follow(w, mint, lambda: w.equity(ben) < 0)
    w.refresh(ben, fails=Err.INSUFFICIENT_MARGIN)
    debt, buffer, coin, m = -w.equity(ben), w.market(mint).bankruptcyBuffer, w.coin(mint), w.market(mint)
    reply = k.bury(w, portfolio_of(w, ben))
    after = w.market(mint)
    assert buffer - after.bankruptcyBuffer == debt and after.status == Status.ACTIVE
    assert w.portfolio(ben).money == 0 and w.portfolio(ben).bankrupt and not w.portfolio(ben).positions
    assert after.oiLong == after.oiShort == m.oiLong - 5 * 10**8
    w.tend(mint)  # in the same slot, so there is no new price: only step 1
    now = w.coin(mint)
    sold = coin.stock - now.stock
    assert sold == (coin.net_long - now.net_long) * SU and (side > 0 or now.net_short < coin.net_short)
    left = abs(w.position(fay, mint))
    assert 0 < left < 2 * 10**8 and abs(w.position(eva, mint)) == 10**8
    follow(w, mint)  # until then the gap between curve and mark is wider than Core's band
    cat = w.user(1000)
    w.deposit(cat, 100 * USD)
    w.trade(cat, mint, 1000)
    w.trade(cat, mint, -3000)
    for user in (cat, eva, fay):
        w.close(user, mint)
        withdraw_all(w, user)
        assert w.portfolio(user).money == 0
    k.close_emptied(w, portfolio_of(w, ben), cat.id)
    return (f"broke after {prices} prices, op 12 ({reply.units:,} CU): the buffer pays {usd(debt)} of {usd(buffer)}, fay's "
            f"position is cut from 2,000,000 to {left / 100:,.0f} coins, the next tend sells {sold / COIN:,.0f} coins, all others "
            "trade and leave")


def test_broke_long() -> str:
    return broke(1)


def test_broke_short() -> str:
    return broke(-1)


def whole_side_broke(side: int) -> str:
    """The broke one was alone on his side. Then the vault's units are worth no contract. While they are there Core lets nobody
    open anything on that side, so tend closes them (op 13)."""
    w, mint, ann, who = scene(1000, {"ben": 5_000_000 * side})
    against(w, mint, ann, side)
    follow(w, mint, lambda: w.equity(who["ben"]) < 0)
    k.bury(w, portfolio_of(w, who["ben"]))
    place, market = w.maker(mint).positions[0], w.market(mint)
    assert place.rawBasis and not c.contracts(place, market)
    units = w.tend(mint).units
    assert not any(place.rawBasis for place in w.maker(mint).positions)
    follow(w, mint)
    cat = w.user(1000)
    w.deposit(cat, 100 * USD)
    for coins in (1000, -3000):
        w.trade(cat, mint, coins)
    w.close(cat, mint)
    return f"the next tend ({units:,} CU) closes the vault's units, and the market goes on"


def test_trades_after_the_only_long_was_broke() -> str:
    return whole_side_broke(1)


def test_trades_after_the_only_short_was_broke() -> str:
    return whole_side_broke(-1)


# 3. the buffer is empty, or nobody gives a price


def to_the_end(w: Watched, mint: Pubkey, users: list[User]) -> str:
    """From the wind-down to a new market and everybody's money out. Behind every step a stranger sends money wherever Core takes
    it, and then comes a tend. If the vault has something to claim, tend refreshes it with op 10 also in the resolved market."""
    p, steps, taken = w.places(mint), Counter(), Counter()
    number, rent, eve = w.market(mint).marketId, w.vm.get_balance(p.coin), w.user(1000)

    def after(step: str) -> None:
        steps[step] += 1
        for op, gift in ((24, w.core.deposit_bankruptcy_buffer), (8, w.core.deposit_cross_margin_buffer), (6, w.core.deposit)):
            reply = w.try_send([gift(p.maker if op == 6 else p.market, eve.id, eve.usdc, 7)], [eve.key])
            taken[f"op {op}"] += reply.error is None
        waits, reply = w.maker(mint).positions, w.tend(mint)
        assert step != "op 16" or not waits or f"Program {w.core_id} invoke [2]" in reply.logs, "op 10 in a resolved market"

    w.tend(mint)
    k.end(w, mint, after)
    coin = w.coin(mint)
    assert w.data(p.market) is None and w.maker(mint).money == 0 and w.vm.get_balance(p.coin) > rent
    paid = [w.portfolio(user).money for user in users]
    for user in users:
        assert not w.portfolio(user).positions
        withdraw_all(w, user)
    assert w.tokens(w.pad.core_vault) == 0
    cat = w.user(1000)
    for address in (p.market, p.usdc_vault):
        w.send([transfer(TransferParams(from_pubkey=eve.id, to_pubkey=address, lamports=1_000_000))], [eve.key])
    w.send([w.pad.open(eve.id, mint)], [eve.key])
    w.next()
    w.tend(mint)
    assert w.market(mint).marketId > number and w.coin(mint).stock == coin.stock
    w.deposit(cat, 100 * USD)
    for coins in (1000, -3000):
        w.trade(cat, mint, coins)
        assert w.maker(mint).positions[0].place == 0
    w.close(cat, mint)
    return (", ".join(f"{n} x {step}" if n > 1 else step for step, n in steps.items())
            + f", open; the stranger's gifts that Core took: {dict(taken)}; the users leave with {', '.join(map(usd, paid))}")


def poke(w: World, address: Pubkey, numbers: dict[int, int]) -> None:
    account = w.vm.get_account(address)
    data = bytearray(account.data)
    for offset, number in numbers.items():
        pack_into("<Q", data, offset, number)
    w.vm.set_account(address, Account(account.lamports, bytes(data), account.owner))


def empty_buffer(side: int) -> str:
    """Nobody closes ben's position in time. If his side is the larger one, the price waits before he owes more than the buffer has. Here
    fay's side is larger: the vault loses with him, and the price goes on."""
    w, mint, ann, who = scene(5000, {"ben": 3_000_000 * side, "eva": 1_000_000 * side, "fay": -5_000_000 * side})
    ben = who["ben"]
    against(w, mint, ann, side)
    prices = follow(w, mint, lambda: -w.equity(ben) > w.market(mint).bankruptcyBuffer)
    debt, buffer = -w.equity(ben), w.market(mint).bankruptcyBuffer
    k.bury(w, portfolio_of(w, ben))
    m = w.market(mint)
    assert m.status == Status.WIND_DOWN and m.bankruptcyBuffer == 0
    order = [w.pad.tend(mint), w.trade_ix(who["fay"], mint, side > 0, 1000, reduce=True)]
    w.send(order, [who["fay"].key], PadErr.PRICE)
    k.resolve(w, mint, Err.NONZERO_STATE)
    where = "on the curve" if w.coin(mint).status == 1 else "in the pool"
    end = to_the_end(w, mint, list(who.values()))
    return f"{where}, after {prices} prices ben owes {usd(debt)} and the buffer has {usd(buffer)}; then {end}"


def test_empty_buffer_long() -> str:
    return empty_buffer(1)


def test_empty_buffer_short() -> str:
    return empty_buffer(-1)


def test_old_price() -> str:
    """Nobody gives a price for longer than maxStaleness."""
    w, mint, ann, who = scene(1000, {"ben": 5_000_000, "eva": -2_000_000})
    w.next(c.MAX_STALENESS)
    k.start_wind_down(w, mint, Err.ORACLE_NOT_STALE)
    w.next()
    w.send([w.trade_ix(who["ben"], mint, False, 1000, reduce=True)], [who["ben"].key], PadErr.PRICE)
    w.tend(mint)  # one tend, and the market is as young as before
    k.start_wind_down(w, mint, Err.ORACLE_NOT_STALE)
    w.next(c.MAX_STALENESS + 1)
    w.withdraw(who["eva"], 1, fails=Err.STALE_PORTFOLIO_LEG)
    k.start_wind_down(w, mint)
    return "op 14 after more than 1,512,000 slots, then " + to_the_end(w, mint, list(who.values()))


# 4. the vault's own portfolio


def test_drawing_the_money_back_does_not_hold_the_price() -> str:
    """A stranger sends tend with back = 1 first and last in every slot, while the vault loses. It leaves the price alone, and the mark goes
    the same way as without him."""
    ways = []
    for tends in ((0,), (1, 0, 1)):
        w, mint, ann, who = scene(1000, {"ben": 100_000_000})
        w.buy(ann, mint, 6000 * USD)
        marks, least = [w.market(mint).markPrice], w.maker(mint).money
        while marks[-1] < curve(w, mint):
            w.next(2)
            for back in tends:
                before = w.market(mint).markPrice
                w.tend(mint, back)
                maker, market = w.maker(mint), w.market(mint)
                assert maker.totalLockedMm == maker.totalMm and (not back or market.markPrice == before)
                least = min(least, maker.money)
            assert marks[-1] < market.markPrice
            marks.append(market.markPrice)
        ways.append((marks, least))
    (alone, with_all), (with_him, with_less) = ways
    assert alone == with_him and with_less < with_all
    return (f"from {alone[0]:,} to {alone[-1]:,} in {len(alone) - 1} prices, with him and without; the vault has at least {usd(with_less)} in "
            f"Core instead of {usd(with_all)}")


def stands(w: World, mint: Pubkey) -> int:
    """Prices without anybody who collects anything, until the mark stands still. Returns it."""
    marks = [0, 1]
    while len(set(marks[-4:])) > 1:
        w.next(2)
        w.tend(mint)
        marks.append(w.market(mint).markPrice)
    return marks[-1]


def test_the_price_waits_for_the_losers() -> str:
    """ben's long loses, and nobody books it. At 15 bps of x the price stops, until somebody refreshes him."""
    w, mint, ann, who = scene(1000, {"ben": 15_000_000})
    ben = who["ben"]
    w.deposit(ben, 500 * USD)
    first = w.market(mint).markPrice
    dump(w, ann, mint, 60)
    mark, late, x = stands(w, mint), k.late(w, mint), w.coin(mint).x
    assert late * 10**4 > 15 * x and mark > curve(w, mint) * 5 // 4
    w.refresh(ben)
    w.next(2)
    w.tend(mint)
    assert w.market(mint).markPrice < mark
    prices = follow(w, mint)
    w.close(ben, mint)
    return (f"it stops after a fall of {1 - mark / first:.1%}, where the vault waits for {usd(late)}, {late / x:.2%} of x. With "
            f"op 10 for the loser it is at the curve {prices + 1} prices later")


def test_the_price_waits_for_an_old_long() -> str:
    """ben's long is as old as the coin. The price rises until the long is worth 12% of x, and goes on when he closes some of it."""
    w, mint, ann, who = scene(100, {"ben": 22_000_000})
    ben, dollars = who["ben"], w.tokens(who["ben"].usdc) + w.portfolio(who["ben"]).money
    w.buy(ann, mint, 9_000 * USD)
    w.buy(ann, mint, 6_000 * USD)
    marks = [stands(w, mint)]
    while marks[-1] < curve(w, mint):
        assert 0.115 < c.value(w.position(ben, mint), marks[-1]) / w.coin(mint).x <= 0.12
        w.refresh(ben)
        w.trade(ben, mint, -w.position(ben, mint) // 100 // 10, reduce=True)
        marks.append(stands(w, mint))
    assert len(marks) > 2 and marks == sorted(set(marks))
    left = w.position(ben, mint) / 2_200_000_000
    w.refresh(ben)
    w.close(ben, mint)
    withdraw_all(w, ben)
    assert w.portfolio(ben).money == 0
    follow(w, mint)
    won = w.tokens(ben.usdc) - dollars
    return (f"it stops at {' and '.join(f'{mark:,}' for mark in marks[:-1])}, each time he closes a tenth, and with {left:.0%} of the "
            f"long left it is at the curve, {marks[-1]:,}. He leaves with {usd(won)} won")


def test_the_smallest_position_of_the_vault() -> str:
    """Core asks for ten cents for the smallest position. The vault has them, also when tend draws back what can be missed."""
    w, mint, ann, who = scene(1000, {"ben": 100_000_000})
    ben, eve, p = who["ben"], w.user(1000), w.places(mint)
    w.next(2)
    w.tend(mint)
    w.close(ben, mint)
    w.deposit(ben, 100 * USD)
    w.deposit(eve, 100 * USD)
    w.trade(ben, mint, 50_000)
    dump(w, ann, mint, 50)
    w.tend(mint, back=1)
    w.buy(ann, mint, 1000 * USD)
    for _ in range(4):
        w.next(2)
        for back in 0, 1:
            w.tend(mint, back)
            w.send(k.takeover_ixs(w, eve, p.maker, mint)[1:], [eve.key], Err.POSITION_HEALTHY)
    maker, worth = w.maker(mint), c.value(w.coin(mint).net_long, w.market(mint).markPrice)
    assert maker.totalMm == w.market(mint).minMm == maker.totalLockedMm
    w.tend(mint)
    w.close(ben, mint)
    return f"for a position worth {usd(worth)} it has {usd(maker.money)}, and nobody can take it over"


def broke_vault(side: int, buffer: int) -> str:
    """No way through the programs leads here, so the test writes the accounts: the vault's portfolio has ten cents left, the
    USDC vault three quarters of the claim, and Core's price went one step further against the vault."""
    w, mint, ann, who = scene(2000, {"ben": 6_000_000 * side, "eva": -1_000_000 * side})
    w.buy(ann, mint, 6000 * USD) if side > 0 else dump(w, ann, mint, 80)
    for _ in range(3):
        w.next(2)
        w.tend(mint)
    p, maker, m, coin, left = w.places(mint), w.maker(mint), w.market(mint), w.coin(mint), 100_000
    new = c.after_price(m, m.markPrice + side * m.step(w.slot + 2), w.slot + 2)
    w.checking = False  # I8 is broken by force
    poke(w, p.maker, {104: 0, 112: left, 136 + 88: left})
    poke(w, p.usdc_vault, {64: coin.claim * 3 // 4 + coin.owed})
    poke(w, p.market, {280: new.markPrice, 288: new.lastOracleSlot, 304: new.kLong, 312: new.kShort, 392: buffer})
    poke(w, w.pad.core_vault, {64: w.tokens(w.pad.core_vault) - maker.money + left - m.bankruptcyBuffer + buffer})
    w.next(4)

    ben, eva = who.values()
    due, had = w.equity(ben) - w.portfolio(ben).money, w.portfolio(ben).money
    blocked = w.try_send([w.pad.tend(mint)], [w.admin]).error
    k.bury(w, p.maker)
    goes_on = w.market(mint).status == Status.ACTIVE
    assert w.maker(mint).money == 0 and w.maker(mint).bankrupt and goes_on == (buffer > 0)
    w.refresh(eva)
    w.refresh(ben)
    paid, left = w.portfolio(ben).money - had, abs(w.position(ben, mint)) / 100
    k.close_emptied(w, p.maker, ann.id)
    w.tend(mint)
    w.send([w.pad.open(ann.id, mint)], [ann.key])
    w.tend(mint)
    if goes_on:
        assert paid == due
        w.buy(ann, mint, 1_000 * USD)  # the vault has nothing to spare before somebody brings money
        w.next(2)
        w.tend(mint)
        w.checking = True
        follow(w, mint)
        w.close(eva, mint)
        w.close(ben, mint)
    else:
        w.checking = True
        k.end(w, mint, lambda step: w.tend(mint))
        w.send([w.pad.open(ann.id, mint)], [ann.key])
        w.next()
        w.tend(mint)
        paid = w.portfolio(ben).money - had
        assert paid < due
    return (f"tend answers {blocked} until op 12 for the vault. Then the market {'goes on' if goes_on else 'ends'}, ben gets "
            f"{usd(paid)} of {usd(due)}" + f" and keeps {left:,.0f} of 6,000,000 coins" * goes_on)


def test_broke_vault_by_force() -> str:
    return " | ".join(broke_vault(side, buffer) for side in (1, -1) for buffer in (5 * USD, 0))


# 6. the last coin of the sale


def test_sold_out_with_open_positions() -> str:
    said = []
    for positions in ({"ben": 3_000_000}, {"ben": -3_000_000}, {"ben": 2_000_000, "eva": -3_000_000}):
        w, mint, ann, who = scene(6000, positions)
        cat = w.user(5000)
        w.deposit(cat, 500 * USD)
        before = curve(w, mint)
        last = w.buy(ann, mint, 20_000 * USD).of(Event.LAST_BUY)
        assert last and w.coin(mint).status == 2 and w.coin(mint).y_end == 0
        prices = follow(w, mint)
        w.buy(cat, mint, 500 * USD)
        dump(w, ann, mint, 10)
        follow(w, mint)
        k.clear_dead(w, mint)
        w.trade(cat, mint, -10_000)
        for user in (*who.values(), cat):
            if w.position(user, mint):  # a short can be broke before the price arrives
                w.close(user, mint)
            withdraw_all(w, user)
            assert w.portfolio(user).money == 0 and not w.portfolio(user).positions
        w.next(2)
        w.tend(mint)
        assert w.market(mint).is_empty and w.coin(mint).net_long == w.coin(mint).net_short == 0
        said.append(f"{'/'.join(f'{n:+,}' for n in positions.values())}: from {before:,} to the pool's price in {prices} prices")
    return "; ".join(said) + "; all closed there and left"


# 7. everybody sells


def payable(coin: Coin, have: int, amount: int) -> int:
    """The largest part of a sale that the vault can pay."""
    low, high = 0, amount + 1
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (middle, high) if coin.paid(middle) <= have else (low, middle)
    return low


def test_leaving_a_dead_coin() -> str:
    """A long and a short at the limit, and the only holder of coins sells what the vault can pay. Whoever closes first hands his position to
    the vault, which needs its margin for that. So this money stays in Core until both are gone, and he sells the rest then."""
    said = []
    for order in (("ben", "eva"), ("eva", "ben")):
        w, mint, ann, who = scene(1000, {"ben": 20_000_000, "eva": -20_000_000}, tier=0)
        w.deposit(who["ben"], 500 * USD)
        dump(w, ann, mint, 60)
        w.tend(mint, back=1)
        coins, all_ = w.coins_of(ann, mint), w.coin(mint).claim
        w.sell(ann, mint, payable(w.coin(mint), w.tokens(w.places(mint).usdc_vault), w.tokens(coins)))
        waits = w.coin(mint).claim
        assert 0 < waits < all_
        follow(w, mint)
        for name in order:
            w.close(who[name], mint)
            withdraw_all(w, who[name])
            assert w.portfolio(who[name]).money == 0
        assert w.send([w.pad.tend(mint, 1), sell_ix(w, ann, mint, w.tokens(coins))], [ann.key])
        said.append(f"{usd(waits)} of {usd(all_)} wait until {' and '.join(order)} have closed")
    return "; ".join(said)


class Exit(Counter):
    """A random coin of which everybody sells everything while longs and shorts are open. Then those close, and the rest is sold."""

    def __init__(self, seed: int):
        super().__init__()
        r = random.Random(seed)
        w = self.w = Watched()
        self.holders = [w.user(100_000) for _ in range(r.randint(1, 4))]
        self.traders = [w.user(100_000) for _ in range(r.randint(1, 4))]
        mint = self.mint = w.launch(self.holders[0], r.randrange(3))
        for user in self.holders:
            w.buy(user, mint, int(10 ** r.uniform(1, 3.5) * USD))
        w.next()
        w.tend(mint)
        for user in self.traders:
            w.deposit(user, 5000 * USD)
            size = r.choice((PLENTY, r.randrange(10**6, 10**9)))
            w.try_send([w.pad.tend(mint), w.trade_ix(user, mint, r.random() < 0.6, size)], [user.key])
        for _ in range(r.randrange(5)):
            user = r.choice(self.holders)
            have = w.tokens(w.coins_of(user, mint))
            if r.random() < 0.5 or not have:
                w.buy(user, mint, int(10 ** r.uniform(1, 3.5) * USD))
            else:
                w.try_send([w.pad.tend(mint, 1), sell_ix(w, user, mint, have * r.randint(10, 95) // 100)], [user.key])
            for _ in range(r.randrange(12)):
                w.next(2)
                w.tend(mint)
        r.shuffle(self.holders)

        self["claim"] = w.coin(mint).claim
        self.sell("first")
        coin, maker = w.coin(mint), w.maker(mint)
        self["missing"], self["in Core"], self["margin"] = coin.claim, maker.money, maker.totalIm
        self.prices()
        mark = w.market(mint).markPrice
        self["waits"] = (mark - curve(w, mint)) * 100 > curve(w, mint)
        self["shorts lack"] = self["waits"] * c.value(w.coin(mint).shorts, max(0, mark - curve(w, mint)))
        for _ in range(4):
            stuck = [user for user in self.traders if not self.leaves(user)]
            self.prices()
        assert not stuck, f"coin {seed}: {[w.position(user, mint) for user in stuck]} cannot be closed"
        self.sell("last")
        coin = w.coin(mint)
        self["never"], self["left"] = coin.claim, w.tokens(w.places(mint).usdc_vault) - coin.owed
        self["buffer"] = w.market(mint).bankruptcyBuffer

    def prices(self) -> None:
        """Until the mark stands still: it is at the curve, or it waits for the vault's money. The losers pay in time."""
        marks = [0, 1]
        while len(set(marks[-4:])) > 1:
            self.w.next(2)
            k.collect(self.w, self.mint)
            self.w.tend(self.mint)
            marks.append(self.w.market(self.mint).markPrice)

    def leaves(self, user: User) -> bool:
        w, mint = self.w, self.mint
        w.refresh(user)
        held = w.position(user, mint)
        close = [w.pad.tend(mint), w.trade_ix(user, mint, held < 0, abs(held), reduce=True)]
        return not held or w.try_send(close, [user.key]).error is None

    def sell(self, when: str) -> None:
        """Each holder tries it alone, then behind tend with back = 1, then after a refresh of everybody. If nothing helps he sells
        what the vault can pay."""
        w, mint = self.w, self.mint
        for user in self.holders:
            have = w.tokens(w.coins_of(user, mint))
            if not have:
                continue
            sale, brings = sell_ix(w, user, mint, have), w.pad.tend(mint, 1)
            alone = w.try_send([sale], [user.key]).error
            if alone in (None, PadErr.SMALL):
                continue
            assert alone == PadErr.CASH, alone
            self[when, "alone"] += 1
            if w.try_send([brings, sale], [user.key]).error is None:
                continue
            self[when, "tend"] += 1
            for trader in self.traders:
                w.refresh(trader)
            if w.try_send([brings, sale], [user.key]).error is None:
                continue
            self[when, "refresh"] += 1
            w.tend(mint, back=1)
            part = payable(w.coin(mint), w.tokens(w.places(mint).usdc_vault), have)
            assert w.try_send([sell_ix(w, user, mint, part)], [user.key]).error in (None, PadErr.SMALL)


def exits(first: int, last: int) -> str:
    runs = [Exit(seed) for seed in range(first, last)]

    def coins(key) -> int:
        return sum(run[key] > 0 for run in runs)

    def shares(key: str) -> str:
        """Of the claim at the start: the worst three, the ninth decile, the median. Then the most in dollars."""
        all_ = sorted((run[key] / run["claim"] for run in runs), reverse=True)
        worst, tenth, middle = ", ".join(f"{x:.1%}" for x in all_[:3]), all_[len(all_) // 10], all_[len(all_) // 2]
        return f"{worst} at worst, one in ten above {tenth:.2%}, median {middle:.2%}, at most {most(key)}"

    def most(key: str) -> str:
        return usd(max(run[key] for run in runs))

    alone, tend, refresh = (coins(("first", by)) for by in ("alone", "tend", "refresh"))
    return (f"{len(runs)} coins. A sale answers 1022 in {alone}, behind tend with back = 1 in {tend}, after a refresh of all in "
            f"{refresh}. Missing of the claim until the positions close: {shares('missing')}. Missing behind the last close, in "
            f"{coins('never')} coins: {shares('never')}; the vault keeps {usd(min(run['left'] for run in runs))} to {most('left')}, "
            f"and at most {most('buffer')} are in the buffer. The price waits above the curve in {coins('waits')}, where the shorts "
            f"lack at most {most('shorts lack')}. Everybody can close his position")


def test_everybody_sells() -> str:
    return exits(0, 25)


# 8. nothing to do


def test_tend_with_nothing_to_do() -> str:
    w = Watched()
    ann, ben, eva = w.user(10_000), w.user(1000), w.user(1000)
    mint = w.launch(ann)
    p = w.places(mint)

    def accounts() -> dict[str, bytes]:
        kept = {name: address for name, address in vars(p).items() if name not in ("hand", "mint")}
        return {name: w.data(address) for name, address in (kept | {"Core's vault": w.pad.core_vault}).items()}

    w.tend(mint)  # in the slot of the launch
    w.buy(ann, mint, 1000 * USD)
    w.next()
    said = []
    for user, coins in ((None, 0), (ben, 5_000_000), (eva, -2_000_000)):
        if user:
            w.deposit(user, 100 * USD)
            w.trade(user, mint, coins)
        for _ in range(3):
            follow(w, mint)
        still, units = accounts(), set()
        for _ in range(30):
            units.add(w.tend(mint).units)
        assert accounts() == still, "30 tends in one slot"
        slot = w.market(mint).lastOracleSlot
        for _ in range(30):
            w.next()
            w.tend(mint)
        moved = {name for name, data in accounts().items() if data != still[name]}
        assert moved == {"market"} and w.market(mint).lastOracleSlot == slot + 30, moved
        market = bytearray(accounts()["market"])
        pack_into("<Q", market, 288, slot)
        assert market == still["market"], "30 tends in a row"
        said.append(f"{max(units):,} CU")
    return ("30 in one slot change no byte, 30 in a row only the slot of the price; "
            f"{said[0]} without a position, {said[1]} with a long, {said[2]} with a short too")


# what a stranger can do


def test_strangers() -> str:
    w, mint, ann, who = scene(1000, {"ben": 5_000_000, "fay": -1_000_000})
    ben, eve, p = who["ben"], w.user(10_000), w.places(mint)
    w.deposit(eve, 1000 * USD)
    w.buy(eve, mint, 100 * USD)
    own, mine = portfolio_of(w, eve), eve.usdc

    transfers = (mine, w.usdc_mint, p.usdc_vault, 50 * USD), (eve.coins[mint], mint, p.coin_vault, 10**12)
    deposits = (p.maker, 500 * USD), (p.maker, 1), (portfolio_of(w, ben), 1)
    gifts = [Instruction(c.TOKEN_PROGRAM, pack("<BQB", 12, amount, 6), [c._w(source), c._r(of), c._w(to), c._s(eve.id)])
             for source, of, to, amount in transfers]  # 12 is TransferChecked
    gifts += [w.core.deposit(to, eve.id, mine, amount) for to, amount in deposits]
    gifts += [op(p.market, eve.id, mine, 5 * USD) for op in (w.core.deposit_bankruptcy_buffer, w.core.deposit_cross_margin_buffer)]
    for gift in gifts:
        w.send([gift], [eve.key])
        w.next(2)
        w.tend(mint)
    assert w.maker(mint).money < 100 * USD, "what is too much comes back"
    w.refresh(ben)
    refused = {4: w.core.update_oracle(p.market, eve.id, 1000), 7: w.core.withdraw(p.maker, eve.id, mine, 1, [p.market]),
               9: w.core.withdraw_cross_margin_buffer(p.market, eve.id, mine, 1), 12: w.core.liquidate(p.maker, [p.market]),
               13: w.core.clear_dead_leg(p.market, p.maker), 14: w.core.start_wind_down(p.market),
               15: w.core.takeover(p.maker, own, eve.id, [p.market], p.market), 16: w.core.resolve_market(p.market),
               17: w.core.claim_resolved(p.market, p.maker, 0), 19: w.core.close_portfolio(p.maker, eve.id),
               21: w.core.claim_reward(p.market, eve.id, mine), 25: w.core.withdraw_bankruptcy_buffer(p.market, eve.id, mine, 1),
               26: w.core.close_market(p.market, eve.id), 27: w.core.close_emptied(p.maker, eve.id)}
    errors = {op: w.try_send([ix], [eve.key]).error for op, ix in refused.items()}
    assert None not in errors.values(), errors
    # A tend with back = 1 takes the vault's money home in front of somebody's trade. The trade's own tend brings it back.
    for user in who.values():
        w.next(2)
        w.send([w.pad.tend(mint, 1)], [eve.key])
        w.close(user, mint)
        withdraw_all(w, user)
        assert w.portfolio(user).money == 0
    return (f"{len(gifts)} gifts to the coin and to a user change nothing, everybody leaves; refused "
            + ", ".join(f"op {op}: {error}" for op, error in errors.items()))


def test_dust_behind_a_broke_one() -> str:
    """Forty strangers hold the smallest positions on the side of the one who goes broke."""
    w, mint, ann, who = scene(1000, {"ben": 5_000_000})
    crowd = [w.user(10) for _ in range(40)]
    for user in crowd:
        w.deposit(user, USD // 2)
        w.send([w.pad.tend(mint), w.trade_ix(user, mint, True, 1)], [user.key])
    against(w, mint, ann, 1)
    follow(w, mint, lambda: w.equity(who["ben"]) < 0)
    k.bury(w, portfolio_of(w, who["ben"]))
    w.tend(mint)
    cat = w.user(1000)
    w.deposit(cat, 100 * USD)
    refused = w.try_send([w.pad.tend(mint), w.trade_ix(cat, mint, True, 1000)], [cat.key]).error
    dead = k.clear_dead(w, mint)
    follow(w, mint)
    w.trade(cat, mint, 1000)
    return f"a new long answers {refused} until each of {dead} portfolios has got ops 10 and 13"


# everything at random


class History(Counter):
    """Whales pump and dump, users open, close, withdraw and go broke, in any order. `Watched` checks every tend."""

    def __init__(self, seed: int, steps: int = 60):
        super().__init__()
        r = self.r = random.Random(seed)
        w = self.w = Watched()
        self.whales, self.users = [w.user(1_000_000) for _ in range(2)], [w.user(100_000) for _ in range(r.randint(2, 6))]
        mint = self.mint = w.launch(self.whales[0], r.randrange(3))
        self.market = w.places(mint).market
        w.buy(self.whales[0], mint, int(10 ** r.uniform(1, 3.8) * USD))
        w.next()
        w.tend(mint)
        for user in self.users:
            w.deposit(user, int(10 ** r.uniform(0.3, 2) * USD))
        for _ in range(steps):
            r.choice((self.spot, self.prices, self.order) * 2 + (self.order, self.leave, self.take_out, self.keep))()
            w.check()

    def live(self) -> bool:
        return self.w.market(self.mint).status == Status.ACTIVE

    def spot(self) -> None:
        w, r, whale = self.w, self.r, self.r.choice(self.whales)
        have = w.tokens(w.coins_of(whale, self.mint))
        if r.random() < 0.5 or not have:
            w.buy(whale, self.mint, int(10 ** r.uniform(0.5, 3.8) * USD))
        else:
            sale = sell_ix(w, whale, self.mint, have * r.randint(5, 100) // 100)
            self["sell", w.try_send([w.pad.tend(self.mint, 1), sale], [whale.key]).error] += 1

    def prices(self) -> None:
        for _ in range(self.r.choice((1, 3, 10, 30))):
            self.w.next(self.r.choice((1, 2, 2, 5)))
            self.w.tend(self.mint, back=self.r.random() < 0.1)
            maker = self.w.maker(self.mint)
            assert not self.live() or maker.totalLockedMm == maker.totalMm, "the vault is under its maintenance margin"

    def order(self) -> None:
        if self.live():
            w, user = self.w, self.r.choice(self.users)
            order = w.trade_ix(user, self.mint, self.r.random() < 0.5, int(10 ** self.r.uniform(4, 10)))
            self["open", w.try_send([w.pad.tend(self.mint), order], [user.key]).error] += 1

    def leave(self) -> None:
        w, user = self.w, self.r.choice(self.users)
        held = w.position(user, self.mint) if self.live() else 0
        if held:
            part = self.r.choice((abs(held), self.r.randint(1, abs(held))))
            order = w.trade_ix(user, self.mint, held < 0, part, reduce=True)
            self["close", w.try_send([w.pad.tend(self.mint), order], [user.key]).error] += 1

    def take_out(self) -> None:
        user = self.r.choice(self.users)
        if self.w.try_send([self.w.refresh_ix(user)], [user.key]).error is None:
            withdraw_all(self.w, user)

    def keep(self) -> None:
        self["op", k.settle(self.w, portfolio_of(self.w, self.r.choice(self.users)))] += 1

    def finish(self) -> None:
        """The price arrives and everybody leaves, or the market ends."""
        w, mint = self.w, self.mint
        for _ in range(8):
            if self.live():
                follow(w, mint, lambda: not self.live() or abs(curve(w, mint) - w.market(mint).markPrice) * 100 < curve(w, mint))
            for user in self.users:
                k.settle(w, portfolio_of(w, user))
                held = w.position(user, mint) if self.live() else 0
                if held:
                    order = w.trade_ix(user, mint, held < 0, abs(held), reduce=True)
                    if w.try_send([w.pad.tend(mint), order], [user.key]).error == Err.INSUFFICIENT_FUNDS:
                        w.try_send([k.bury_ix(w, portfolio_of(w, user))], [w.admin])  # he cannot pay the spread, his lock is thin
        if self.live():
            k.clear_dead(w, mint)
            self["held to the end"] = sum(w.position(user, mint) != 0 for user in self.users)
        else:
            k.end(w, mint, lambda step: w.tend(mint))
        w.next()
        if w.data(self.market):
            w.tend(mint)
            assert self["held to the end"] or w.market(mint).is_empty, "somebody's contracts are left"
            self["alive"] += 1
        else:
            assert all(not w.portfolio(user).positions for user in self.users)
            self["ended"] += 1


def histories(first: int, last: int) -> str:
    total = Counter()
    for seed in range(first, last):
        history = History(seed)
        history.finish()
        total.update(history)
    answers = ", ".join(f"{key[0]} {key[1]}: {n}" for key, n in sorted(total.items(), key=str) if isinstance(key, tuple))
    return (f"{last - first} random histories, {total['ended']} of them to the end of the market, {total['held to the end']} "
            f"positions that could not leave; answers {answers}")


def test_random_histories() -> str:
    return histories(0, 12)


def main() -> int:
    failed = 0
    if len(sys.argv) > 1:
        print({"exits": exits, "histories": histories}[sys.argv[1]](int(sys.argv[2]), int(sys.argv[3])))
    for name, test in list(globals().items()) if len(sys.argv) == 1 else ():
        if name.startswith("test_"):
            try:
                print(f"ok    {name[5:].replace('_', ' ')}: {test()}", flush=True)
            except AssertionError as problem:
                failed += 1
                print(f"FAIL  {name[5:].replace('_', ' ')}: {problem}", flush=True)
    print(f"      {Watched.extremes()}")
    return failed


if __name__ == "__main__":
    sys.exit(main())
