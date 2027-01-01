"""The two pots of fees in a coin. `fund` is all that may go into the market's bankruptcy buffer, `relief` pays for closings beyond Core's
band. And what keeps both small: the pace of the price, and the limit that the other side sets. Only the spread of longs and shorts fills
them with the terms that we use. With `SHARED` a part of the spot fee does too, and creator and protocol have a part of the spread.

    .venv/Scripts/python.exe tests/test_pots.py [part of a test's name]
"""
from __future__ import annotations

import sys
from itertools import product
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.pubkey import Pubkey  # noqa: E402

from lib import core as c  # noqa: E402
from lib import keeper as k  # noqa: E402
from lib.core import Status  # noqa: E402
from lib.keeper import Watched, follow, portfolio_of  # noqa: E402
from lib.pad import FIRST_MONEY, ConfigTerms, Event  # noqa: E402
from lib.pad import Err as PadErr  # noqa: E402
from lib.world import COIN, MILLI, SOL, Reply, User, World  # noqa: E402
from test_end import dump, poke, sell_ix, sol, vault, withdraw_all  # noqa: E402

RELIEF = 688  # where it is in the coin account
SHARED = ConfigTerms(fee_vault_bps=4_000, fee_creator_bps=3_000, spread_creator_bps=2_000, spread_protocol_bps=2_000)
OWN_TRADES = Event.PERP_BUY, Event.PERP_SELL, Event.PERP_BUY_REDUCES, Event.PERP_SELL_REDUCES


def started(tier: int, bought: int, terms: ConfigTerms = ConfigTerms(), world: type = Watched) -> tuple[Watched, Pubkey, User]:
    """ann has bought for so many SOL."""
    w = world(terms)
    ann = w.user(100_000)
    mint = w.launch(ann, tier)
    assert (w.coin(mint).fund, w.coin(mint).relief) == (FIRST_MONEY, 0)
    w.buy(ann, mint, bought * SOL)
    w.next()
    w.tend(mint)
    return w, mint, ann


def jump(w: World, mint: Pubkey, ann: User, times: float) -> None:
    """The price of the coin is so many times higher at once. That can end the sale."""
    goal = w.coin(mint).exit() * times
    if w.coin(mint).status == 1:
        w.buy(ann, mint, 100 * SOL)
    coin = w.coin(mint)
    w.buy(ann, mint, int(coin.x * ((goal / coin.exit()) ** 0.5 - 1)))


def rise(w: World, mint: Pubkey, ann: User, times: float) -> None:
    """The price of the coin goes up, and the price for Core with it, in steps that a keeper can follow."""
    goal = w.coin(mint).exit() * times
    while (now := w.coin(mint).exit()) < goal * 0.999:
        x = w.coin(mint).x
        w.buy(ann, mint, int(x * ((min(goal, now * 1.1) / now) ** 0.5 - 1) * 1.02) + 10 * MILLI)
        follow(w, mint)


def test_who_fills_them() -> str:
    """Half of what the vault earns goes to `fund`, a quarter to `relief`. Before the next tend nothing is cut off."""
    lines = []
    for tier, terms in product(range(3), (ConfigTerms(), SHARED)):
        w, mint, ann = started(tier, 20, terms)
        eva = w.user(100)
        w.deposit(eva, 10 * SOL)
        before, kept = w.coin(mint), 0
        for step in range(12):
            old, had = w.coin(mint), w.sol(ann)
            if step % 3 == 2:
                buys, size = step % 2 == 1, 25_000_000
                fair, price, _ = quoted(w, mint, buys, size)
                reply = w.trade(eva, mint, 250_000 * (1 if buys else -1), tend=False)
                (n, got, _, _), = reply.of(Event.PERP_BUY if buys else Event.PERP_SELL)
                assert (n, got) == (size, price)
                all_, others = size * abs(price - fair) // c.CONTRACT, (terms.spread_creator_bps, terms.spread_protocol_bps)
            else:
                if step % 3 == 0:
                    w.buy(ann, mint, 200 * MILLI)
                    all_ = had - w.sol(ann) - (w.coin(mint).x - old.x)
                else:
                    reply = w.sell(ann, mint, w.tokens(w.coins_of(ann, mint)) // 150)
                    extra = sum(paid for paid, *_ in reply.of(Event.EXTRA))
                    all_ = old.x - w.coin(mint).x - (w.sol(ann) - had) - extra
                others = terms.fee_creator_bps, 10**4 - terms.fee_vault_bps - terms.fee_creator_bps
            new = w.coin(mint)
            part = all_ - (new.owed - old.owed)
            assert abs(part - all_ * (10**4 - sum(others)) // 10**4) <= 1
            assert new.creator_owed - old.creator_owed == all_ * others[0] // 10**4
            assert (new.fund - old.fund, new.relief - old.relief) == (part // 2, part // 4), step
            kept += part
        after, had = w.coin(mint), w.market(mint).bankruptcyBuffer
        assert kept and (terms == SHARED or all_)
        lines.append(f"{sol(kept)} earned, {sol(after.fund - before.fund)} and {sol(after.relief - before.relief)} of it")
        w.next()
        w.tend(mint)
        coin, buffer = w.coin(mint), w.market(mint).bankruptcyBuffer
        assert coin.fund == min(after.fund - (buffer - had), coin.x * coin.im // 2_000_000 - buffer)
        assert coin.relief == min(after.relief, coin.x // 1_000)
    return "; ".join(lines)


class Counted(Watched):
    """Adds up what the vault has earned at most, from the log lines of all trades."""

    earned = 0

    def try_send(self, *transaction) -> Reply:
        reply, t = super().try_send(*transaction), self.terms
        if reply.error is None:
            for event, n, price, *_ in reply.events:
                if event in (Event.BUY, Event.LAST_BUY, Event.SELL):
                    self.earned += max(n * t.fee_bps // 10**4, t.min_fee) * t.fee_vault_bps // 10**4
                elif event in OWN_TRADES:
                    spread = n * price // c.CONTRACT * t.spread_bps // 10**4 + 1
                    self.earned += spread * (10**4 - t.spread_creator_bps - t.spread_protocol_bps) // 10**4
        return reply


def test_only_fees_pay() -> str:
    """Somebody opens a long and a short of the same size again and again, moves the price until the short is broke, and nobody closes it
    in time. All that the market's buffer pays comes from fees. The last time he owes more than it has: the market ends, and the curve's
    money is there, but for the 0.01 SOL that it lends to the market at the launch. A part of the spot fee brings that back."""
    lines = []
    for tier, (terms, debts) in product(range(3), ((SHARED, 8), (ConfigTerms(), 1))):
        w, mint, ann = started(tier, 20, terms, Counted)
        eva, coin = w.user(1000), w.coin(mint)
        w.deposit(eva, 200 * SOL)
        paid, w.earned, begun = 0, 0, w.market(mint).bankruptcyBuffer + coin.fund
        for late in *[0.06] * debts, 0.6:
            ben, mark, coin = w.user(11), w.market(mint).markPrice, w.coin(mint)
            w.deposit(ben, 10 * SOL)
            size, up = coin.base() // 50 // COIN, 1 + coin.im / 10**4 + late
            w.trade(ben, mint, -size)
            w.trade(eva, mint, size)
            withdraw_all(w, ben)
            w.buy(ann, mint, int(w.coin(mint).x * (up**0.5 - 1)))
            while w.market(mint).markPrice < mark * (up - 0.005):
                w.next(4)
                w.tend(mint)
            debt, buffer = -w.equity(ben), w.market(mint).bankruptcyBuffer
            k.bury(w, portfolio_of(w, ben))
            assert debt > 0 and (w.market(mint).status == Status.ACTIVE) == (debt < buffer) == (late < 0.5), (debt, buffer)
            paid += min(debt, buffer)
            assert paid <= begun + w.earned // 2, late
            w.refresh(eva)
            if w.market(mint).status == Status.ACTIVE:
                if w.position(eva, mint):
                    w.close(eva, mint)
                k.clear_dead(w, mint)
                dump(w, ann, mint, int(100 - 100 * mark**0.5 / w.coin(mint).exit() ** 0.5))
                follow(w, mint)
            coin = w.coin(mint)
            assert vault(w, mint) + (0 if terms == SHARED else FIRST_MONEY) >= coin.claim + coin.owed + coin.aside
        lines.append(f"{debts + 1} debts, {sol(paid)} paid, {sol(begun)} at the start and {sol(w.earned)} earned since then")
    return "; ".join(lines)


def outgrown(tier: int, side: int, terms: ConfigTerms = ConfigTerms()) -> tuple[Watched, Pubkey, User, User, User, int]:
    """Everybody on one side took the whole limit long ago, and ben a little on the other side. Then the price rose until the large side
    has more of the curve's coins than Core's band, im - mm, allows for."""
    w, mint, ann = started(tier, 1, terms)
    ben, eva = w.user(10_000), w.user(10_000)
    for user in ben, eva:
        w.deposit(user, 9000 * SOL)
    w.buy(ann, mint, 60 * SOL)
    follow(w, mint)
    w.trade(eva, mint, 1_450_000 * side)
    w.trade(ben, mint, -25_000 * side)
    follow(w, mint)
    return w, mint, ann, ben, eva, w.market(mint).markPrice


def push(w: World, mint: Pubkey, ann: User, up: bool, part: float) -> None:
    """Somebody moves the curve away from the mark, by a trade for this part of its money, or for 0.0003 SOL."""
    amount = max(300_000, int(w.coin(mint).x * part))
    if up:
        w.buy(ann, mint, amount)
    else:
        w.sell(ann, mint, amount * 10**10 // w.coin(mint).exit())


def quoted(w: World, mint: Pubkey, buys: bool, contracts: int) -> tuple[int, int, int]:
    """SPEC 7: the fair price of a closing, the price with the spread, and the edge of Core's band."""
    coin, mark = w.coin(mint), w.market(mint).markPrice
    band = mark * (coin.im - coin.mm) // 10**4
    if buys:
        average = -(-coin.x * 10**10 // (coin.y - contracts * 10**4))
        fair = max(average, -(-average * mark // coin.exit()))
        return fair, -(-fair * (10**4 + coin.spread_bps) // 10**4), mark + band
    average = coin.x * 10**10 // (coin.y + contracts * 10**4)
    fair = min(average, average * mark // coin.exit())
    return fair, fair * (10**4 - coin.spread_bps) // 10**4, mark - band


def test_the_smaller_side_gets_out() -> str:
    """Where the larger side has too many of the curve's coins a closing of the smaller one is further from the mark than Core accepts.
    Then the price is the edge of Core's band, and `relief` pays the rest. With one unit less in it Core refuses, until somebody has paid a
    fee. A very small trade in front of the closing does not stop it. One that moves the curve by more than four steps does, until the mark
    is there."""
    lines = []
    for side in 1, -1:
        w, mint, ann, ben, eva, first = outgrown(2, side, SHARED)
        buys, coin_account = side > 0, w.places(mint).coin  # ben closes the other side
        held = abs(w.position(ben, mint))
        order = w.trade_ix(ben, mint, buys, held, reduce=True)

        def costs() -> tuple[int, int]:
            """What `relief` has to pay for the closing now, and the edge of Core's band."""
            fair, price, edge = quoted(w, mint, buys, held)
            return -(-held * max(0, (fair - edge) * side) // 10**6), edge

        def beyond() -> int:
            """The price goes up until the closing needs `relief`."""
            while True:
                w.next(4)
                w.tend(mint)
                if w.coin(mint).exit() == w.market(mint).markPrice and costs()[0]:
                    return costs()[0]
                rise(w, mint, ann, 1.05)

        cost, had = beyond(), w.coin(mint).relief
        assert cost < had, (cost, had)
        poke(w, coin_account, {RELIEF: cost - 1})
        w.send([order], [ben.key], c.Err.EXEC_PRICE_CLAMP)
        w.buy(ann, mint, 10 * MILLI)
        w.sell(ann, mint, w.tokens(w.coins_of(ann, mint)) // 10_000)
        assert w.coin(mint).relief >= cost + 1_000
        poke(w, coin_account, {RELIEF: had})
        push(w, mint, ann, buys, 0.03)
        coin, mark = w.coin(mint), w.market(mint).markPrice
        assert abs(coin.exit() - mark) * 10**4 > 4 * coin.step * mark
        w.send([order], [ben.key], c.Err.EXEC_PRICE_CLAMP)
        follow(w, mint)
        beyond()
        push(w, mint, ann, buys, 0)
        coin, mark, (cost, edge) = w.coin(mint), w.market(mint).markPrice, costs()
        assert cost and (coin.exit() > mark if buys else coin.exit() < mark)
        (_, got, _, _), = w.send([order], [ben.key]).of(Event.PERP_BUY_REDUCES if buys else Event.PERP_SELL_REDUCES)
        assert (got, w.coin(mint).relief, w.position(ben, mint)) == (edge, coin.relief - cost, 0)
        lines.append(f"{'longs' if side > 0 else 'shorts'} of {max(coin.longs, coin.shorts) * 10**4 / coin.y:.1%} of the coins, "
                     f"{mark / first:.1f} times the price: {sol(cost)} for a closing worth {sol(c.value(held, edge))}, "
                     f"{sol(coin.relief)} are there")
    return "; ".join(lines)


def test_the_pace() -> str:
    """The price for Core moves by a quarter of a step for each slot, by one step at most, and it comes to where the curve is."""
    lines = []
    for tier in range(3):
        w, mint, ann = started(tier, 20)
        eva = w.user(10)
        w.deposit(eva, 5 * SOL)
        w.trade(eva, mint, 50_000)
        follow(w, mint)
        for up in True, False:
            jump(w, mint, ann, 16) if up else w.send([w.pad.tend(mint, 1), sell_ix(w, ann, mint, w.coin(mint).y * 3)], [ann.key])
            for slots in 1, 2, 3, 4, 5, 100, 1:
                mark, step = w.market(mint).markPrice, w.coin(mint).step
                w.next(slots)
                w.tend(mint)
                reach = mark * step * min(slots, 4) // 40_000
                assert w.market(mint).markPrice == mark + (reach if up else -reach), (tier, up, slots)
                w.tend(mint)  # a second one in the same slot changes nothing
                assert w.market(mint).markPrice == mark + (reach if up else -reach)
            slots = 0
            while abs(w.market(mint).markPrice - w.coin(mint).exit()) * 1_000 > w.coin(mint).exit():
                w.refresh(eva)
                w.next(4)
                w.tend(mint)
                slots += 4
            lines.append(slots)
    return f"slots to get there after the coin's price went up 16 times, and down again: {lines}"


def test_time_for_a_keeper() -> str:
    """A position that has just lost its maintenance margin has something left for about ten seconds, however fast the price goes."""
    lines = []
    for tier in range(3):
        for side in 1, -1:
            w, mint, ann = started(tier, 20)
            ben, eva = w.user(20), w.user(20)
            for user in ben, eva:
                w.deposit(user, 10 * SOL)
            w.trade(ben, mint, 250_000 * side)
            w.trade(eva, mint, -750_000 * side)
            follow(w, mint)
            w.refresh(ben)
            w.withdraw(ben, w.portfolio(ben).withdrawable)
            dump(w, ann, mint, 90) if side > 0 else jump(w, mint, ann, 25)
            thin = broke = None
            while broke is None:
                w.next(1)
                w.tend(mint)
                w.refresh(eva)
                m = w.market(mint)
                worth = c.value(abs(w.position(ben, mint)), m.markPrice)
                if thin is None and w.equity(ben) * 10**4 < worth * w.coin(mint).mm:
                    thin = w.slot
                if w.equity(ben) <= 0:
                    broke = w.slot
            assert broke - thin >= (48 if side > 0 else 44), (tier, side, broke - thin)
            lines.append(broke - thin)
    return f"slots from the maintenance margin to nothing, a long and a short of each tier: {lines}"


def test_nobody_opens_what_nobody_could_close() -> str:
    """While one side has more than three quarters of Core's band of the curve's coins, nobody gets a new position on the other side. Who
    has one can close it, and the large side can close too."""
    lines = []
    for side in 1, -1:
        w, mint, ann, ben, eva, _ = outgrown(2, side)
        while True:
            coin = w.coin(mint)
            most = coin.y * 3 * (coin.im - coin.mm) // 400_000_000
            large = coin.longs if side > 0 else coin.shorts
            order = w.trade_ix(ben, mint, side < 0, 1_000)
            if large > most:
                break
            reply = w.try_send([order], [ben.key])
            assert reply.error is None, reply.error
            w.next()
            w.tend(mint)
            rise(w, mint, ann, 1.02)
        w.send([order], [ben.key], PadErr.LIMIT)
        for user in ben, eva:
            w.send([w.trade_ix(user, mint, (user is ben) == (side > 0), 1_000, reduce=True)], [user.key])
        lines.append(f"{'shorts' if side > 0 else 'longs'} at {large * 10**4 / coin.y:.2%} on the other side")
    return "refused: " + ", ".join(lines)


if __name__ == "__main__":
    failed = 0
    for name, test in [*globals().items()]:
        if name.startswith("test_") and callable(test) and (len(sys.argv) < 2 or sys.argv[1] in name):
            try:
                print("ok  ", name, "-", test(), flush=True)
            except AssertionError as wrong:
                failed += 1
                import traceback
                traceback.print_exc()
                print("FAIL", name, "-", str(wrong)[:1500], flush=True)
    sys.exit(1 if failed else 0)
