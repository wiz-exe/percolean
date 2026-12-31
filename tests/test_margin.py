"""One portfolio with positions in many coins, with both real programs: what carries what, what happens to the others when one
market dies, and which accounts a client has to pass.

    .venv/Scripts/python.exe tests/test_margin.py
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.instruction import Instruction  # noqa: E402
from solders.pubkey import Pubkey  # noqa: E402

from lib import core as c  # noqa: E402
from lib import keeper as k  # noqa: E402
from lib.core import MAX_STALENESS, Portfolio, Status, markets_of  # noqa: E402
from lib.keeper import Watched, follow, portfolio_of  # noqa: E402
from lib.pad import Err as PadErr  # noqa: E402
from lib.world import COIN, PACKET, SU, USD, Reply, User  # noqa: E402
from test_end import dump, usd, withdraw_all  # noqa: E402

Err = c.Err
PLACES = Portfolio.PLACES
MILLION = 10**6 * COIN // SU  # size units


def launched(coins: int, bought: int = 1000) -> tuple[Watched, User, list[Pubkey]]:
    """ann has bought coins for so many dollars of each."""
    w = Watched()
    ann = w.user(1_000_000)
    mints = [w.launch(ann) for _ in range(coins)]
    for mint in mints:
        w.buy(ann, mint, bought * USD)
    w.next()
    for mint in mints:
        w.tend(mint)
    return w, ann, mints


def order(w: Watched, user: User, mint: Pubkey, size: int, refresh: bool = False, reduce: bool = False) -> list[Instruction]:
    """What a client sends: tend, op 10 if another market of the user has a new price, op 23. `size` below 0 sells."""
    first = [w.pad.tend(mint), w.refresh_ix(user)] if refresh else [w.pad.tend(mint)]
    return first + [w.trade_ix(user, mint, size > 0, abs(size), reduce=reduce)]


def told(reply: Reply) -> str:
    assert reply.size <= PACKET
    return f"{reply.size} bytes, {reply.units:,} CU"


def test_eight_coins() -> str:
    w, ann, mints = launched(PLACES + 1)
    zoe = w.user(5000)
    w.deposit(zoe, 300 * USD)
    sizes = []
    for i, mint in enumerate(mints[:PLACES]):
        sizes.append(w.send(order(w, zoe, mint, 2 * MILLION * (-1) ** i), [zoe.key]))
    ninth = mints[PLACES]
    w.send(order(w, zoe, ninth, MILLION), [zoe.key], "InvalidArgument")
    w.close(zoe, mints[3])
    assert len(w.portfolio(zoe).positions) == PLACES - 1
    w.send(order(w, zoe, ninth, MILLION), [zoe.key])
    for mint in mints[:3] + mints[4:]:
        w.close(zoe, mint)
    withdraw_all(w, zoe)
    assert w.portfolio(zoe).money == 0 and not w.portfolio(zoe).positions
    return (f"tend and op 23 with 1 to 8 markets: {', '.join(told(reply) for reply in sizes)}; the ninth is refused with "
            "InvalidArgument until a place is free, which a close does at once")


def test_what_a_client_passes() -> str:
    w, ann, mints = launched(PLACES)
    zoe = w.user(5000)
    w.deposit(zoe, 300 * USD)
    for mint in mints:
        w.send(order(w, zoe, mint, 2 * MILLION), [zoe.key])
    first, second, third, own, markets = *mints[:3], portfolio_of(w, zoe), markets_of(w.portfolio(zoe))

    def another_price() -> None:
        w.buy(ann, second, 500 * USD)
        w.next(2)
        w.tend(second)

    another_price()
    w.send(order(w, zoe, first, MILLION), [zoe.key], "InvalidAccountData")
    w.send(order(w, zoe, first, -MILLION, reduce=True), [zoe.key], "InvalidAccountData")
    w.send([w.core.withdraw(own, zoe.id, zoe.usdc, USD, markets)], [zoe.key], Err.STALE_PORTFOLIO_LEG)
    w.send([w.core.refresh(own, markets[:-1])], [zoe.key], Err.STALE_PORTFOLIO_LEG)
    w.send([w.core.refresh(own, markets[::-1])], [zoe.key], Err.MARKET_MISMATCH)
    w.send([w.refresh_ix(zoe), w.core.withdraw(own, zoe.id, zoe.usdc, USD, markets[1:])], [zoe.key], Err.STALE_PORTFOLIO_LEG)

    another_price()
    trade = w.send(order(w, zoe, first, -MILLION, refresh=True, reduce=True), [zoe.key])
    out = w.withdraw(zoe, USD)
    more = order(w, zoe, first, MILLION, refresh=True)
    two = w.send([w.pad.tend(second), *more], [zoe.key])
    three = len(bytes(w.transaction([w.pad.tend(third), w.pad.tend(second), *more], [zoe.key])))
    assert three > PACKET
    return ("when another market of the user has a new price: op 23 InvalidAccountData and op 7 122 until op 10; a market left out "
            f"122, another order 110. With 8 markets: tend, op 10, op 23 {told(trade)}; op 10, op 7 {told(out)}; a tend for a "
            f"second coin in front {told(two)}, for a third {three} bytes, too many")


def test_a_gain_carries_a_loss() -> str:
    """zoe is long in both coins, tom only in the one that falls, with the same money."""
    w, ann, (up, down) = launched(2, 3000)
    zoe, tom = w.user(5000), w.user(5000)
    for user, mints in ((zoe, (up, down)), (tom, (down,))):
        w.deposit(user, 500 * USD)
        for mint in mints:
            w.send(order(w, user, mint, 2 * MILLION), [user.key])
    follow(w, down)
    withdraw_all(w, zoe)
    withdraw_all(w, tom)
    spare = w.portfolio(zoe).money - w.portfolio(tom).money
    w.deposit(tom, spare)
    money = w.portfolio(zoe).money
    w.buy(ann, up, 6000 * USD)
    dump(w, ann, down, 95)
    n = 0
    while w.position(tom, down):
        n += 1
        w.next(2)
        w.tend(up)
        w.tend(down)
        k.collect(w, down)  # op 10 for both, and op 12 for tom as soon as he is broke
        p = w.portfolio(zoe)
        assert p.totalLockedMm == p.totalMm
    assert w.portfolio(tom).money == 0
    for mint in (down, up):
        follow(w, mint)
        w.refresh(zoe)
        w.close(zoe, mint)
    withdraw_all(w, zoe)
    return (f"both have {usd(money)}; after {n} prices tom is broke and zoe's locks are full, because the vault pays her gain at "
            f"once. She closes both, and has won {usd(w.tokens(zoe.usdc) - 5000 * USD)}")


def test_a_gain_that_nobody_has_paid_yet() -> str:
    """The other side of zoe's gain is not the vault but cat, and nobody has refreshed cat."""
    w, ann, (up, down) = launched(2, 5000)
    zoe, cat, tim = (w.user(5000) for _ in range(3))
    for user, orders in ((cat, ((up, -3),)), (zoe, ((up, 3), (down, 3))), (tim, ())):
        w.deposit(user, 500 * USD)
        for mint, millions in orders:
            w.send(order(w, user, mint, millions * MILLION), [user.key])
    withdraw_all(w, zoe)
    w.buy(ann, up, 3000 * USD)
    dump(w, ann, down, 95)

    own, takeable = portfolio_of(w, zoe), None
    while w.try_send([w.refresh_ix(zoe)], [w.admin]).error is None:
        place = w.portfolio(zoe).in_market(w.places(down).market)
        if not takeable and place.lockedMm * 5 < place.cachedMm * 3:
            steps = k.takeover_ixs(w, tim, own, down)
            k.look(w, steps, [tim.key])
            w.send([w.refresh_ix(cat), *steps], [tim.key], Err.POSITION_HEALTHY)
            takeable = f"an equity of {usd(w.equity(zoe))} for {usd(w.portfolio(zoe).totalMm)} of maintenance margin"
        w.next(2)
        w.tend(up)
        w.tend(down)
    k.look(w, [w.refresh_ix(cat), w.refresh_ix(zoe)], [w.admin])

    equity, buffer = w.equity(zoe), w.market(down).bankruptcyBuffer
    k.bury(w, own)
    paid = buffer - w.market(down).bankruptcyBuffer
    w.refresh(cat)
    w.refresh(zoe)
    assert paid > 0 and w.portfolio(zoe).money == equity + paid
    return (f"with {takeable} a keeper can take her position, later op 10 answers 107, and op 12 closes it with an equity of "
            f"{usd(equity)}: the buffer pays {usd(paid)}, and then zoe gets her whole gain. If cat is refreshed first, neither is "
            "possible")


def test_one_market_dies() -> str:
    """ben goes broke in the first coin and owes more than its buffer has. zoe is short there, with less than cat, and has seven other
    coins."""
    w, ann, mints = launched(PLACES + 1, 5000)
    dying, alive, another, ninth = mints[0], mints[1], mints[2], mints[PLACES]
    zoe, ben, cat = w.user(5000), w.user(5000), w.user(5000)
    for user, orders in ((ben, ((dying, 3),)), (cat, ((dying, -4),)), (zoe, [(dying, -2)] + [(mint, 1) for mint in mints[1:PLACES]])):
        w.deposit(user, 500 * USD)
        for mint, millions in orders:
            w.send(order(w, user, mint, millions * MILLION), [user.key])
    withdraw_all(w, ben)
    dump(w, ann, dying, 95)
    follow(w, dying, lambda: -w.equity(ben) > w.market(dying).bankruptcyBuffer)
    due = w.equity(zoe) - w.portfolio(zoe).money
    k.bury(w, portfolio_of(w, ben))
    assert w.market(dying).status == Status.WIND_DOWN
    said = []

    def goes_on(when: str) -> None:
        """Trade, withdraw, close and open again elsewhere."""
        w.next(2)
        trade = w.send(order(w, zoe, alive, MILLION // 10, refresh=True), [zoe.key])
        w.withdraw(zoe, USD)
        w.send(order(w, zoe, another, -w.position(zoe, another), refresh=True, reduce=True), [zoe.key])
        w.send(order(w, zoe, another, MILLION, refresh=True), [zoe.key])
        w.tend(dying)
        said.append(f"{when} {told(trade)}")

    stale = w.try_send(order(w, zoe, alive, MILLION // 10), [zoe.key]).error
    w.send(order(w, zoe, dying, MILLION, refresh=True, reduce=True), [zoe.key], PadErr.PRICE)
    goes_on("in the wind-down")
    old = w.trade_ix(zoe, alive, True, MILLION // 10)
    for owner in portfolio_of(w, zoe), portfolio_of(w, cat), w.places(dying).maker:
        k.settle(w, owner)
        k.clear(w, dying, owner)
    goes_on("behind op 13")
    k.resolve(w, dying)
    goes_on("behind op 16")
    k.close_market(w, dying, Err.NONZERO_STATE)
    w.send(order(w, zoe, ninth, MILLION, refresh=True), [zoe.key], "InvalidArgument")
    before = w.portfolio(zoe).money
    k.claim(w, dying, portfolio_of(w, zoe))
    got = w.portfolio(zoe).money - before
    w.send(order(w, zoe, ninth, MILLION, refresh=True), [zoe.key])
    k.claim(w, dying, portfolio_of(w, cat))
    w.tend(dying)
    k.close_market(w, dying)
    gone = w.try_send([w.pad.tend(alive), old], [zoe.key]).error
    w.tend(dying)
    for mint in mints[1:]:
        w.refresh(zoe)
        w.close(zoe, mint)
    withdraw_all(w, zoe)
    assert w.portfolio(zoe).money == 0 and 0 < got < due
    return (f"zoe trades, withdraws, closes and opens elsewhere: {', '.join(said)}; without op 10 {stale}, an order in the dead "
            f"market 1033, a list with the closed market {gone}; op 17 pays {usd(got)} of her gain of {usd(due)}")


def test_broke_in_one_of_two() -> str:
    """Only free money is there for all positions. The lock of one position never pays for another."""
    w, ann, (down, still) = launched(2, 3000)
    zoe = w.user(5000)
    w.deposit(zoe, 500 * USD)
    for mint in (down, still):
        w.send(order(w, zoe, mint, 2 * MILLION), [zoe.key])
    withdraw_all(w, zoe)
    dump(w, ann, down, 95)
    follow(w, down, lambda: w.try_send([w.refresh_ix(zoe)], [w.admin]).error == Err.INSUFFICIENT_MARGIN)
    equity, buffer = w.equity(zoe), w.market(down).bankruptcyBuffer
    k.bury(w, portfolio_of(w, zoe))
    paid, (left,) = buffer - w.market(down).bankruptcyBuffer, w.portfolio(zoe).positions
    assert left.market == w.places(still).market and left.lockedMm == left.cachedMm == equity + paid
    assert w.position(zoe, still) == 2 * MILLION and w.position(zoe, down) == 0
    w.close(zoe, still)
    withdraw_all(w, zoe)
    return (f"op 12 closes the position that fell and nothing else, with an equity of {usd(equity)}: the lock of the other one "
            f"stays, and the buffer pays {usd(paid)}")


def test_an_old_price_elsewhere() -> str:
    """One of zoe's coins has had no price for longer than maxStaleness, and nobody has called op 14."""
    w, ann, (forgotten, alive) = launched(2)
    zoe = w.user(5000)
    w.deposit(zoe, 200 * USD)
    for mint in (forgotten, alive):
        w.send(order(w, zoe, mint, MILLION), [zoe.key])
    w.next(MAX_STALENESS + 1)
    w.tend(alive)
    for size in (MILLION, -MILLION):
        w.send(order(w, zoe, alive, size, refresh=True, reduce=size < 0), [zoe.key], Err.ORACLE_STALE)
    w.withdraw(zoe, USD, fails=Err.STALE_PORTFOLIO_LEG)
    w.tend(forgotten)
    w.withdraw(zoe, USD)
    w.send(order(w, zoe, alive, -MILLION, refresh=True, reduce=True), [zoe.key])
    return "no trade, no close (106) and no withdrawal (122) in any coin, until somebody sends tend for the forgotten one"


def main() -> int:
    failed = 0
    for name, test in list(globals().items()):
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
