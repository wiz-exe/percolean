"""Can one person with several wallets end with more money than he had? A search for the best attack on the exact model.

An attack is a list of moves with numbers. `play` carries it out from a given start, closes everything at the end and counts the
attacker's money. `improve` changes the list and its numbers at random and keeps what is better. The first lists are the ones that
were found by thinking (`shapes`).

The moves:
    go(goal, lead, follow, keep, fill)   spot trades until the price is goal * the price at the start, never further from the mark
                                         than `lead` steps, with a tend every second slot, until the mark has gone `follow` of the way.
                                         Meanwhile all money above keep * initial margin leaves Core, and what falls below fill *
                                         initial margin is filled up. fill = 0: the position may die
    long(share, keep, which)             opens until wallet a1 or a3 holds `share` of the limit for longs, with keep * initial margin
    short(share, keep, which)            the same for shorts, a2 or a4
    cut(part, which)                     closes a part of what a1, a2, a3 or a4 holds, in pieces if Core's price band asks for it
    rest(ticks)                          waits, and the price for Core follows the curve
    bury(place)                          op 12 for one of his places, for those of the others, or for the vault's
    takes(place)                         op 15: another wallet of his takes a place over, his own or one of the others
    sink(over, again)                    lets his long a1 die on the way down, whose gains have left Core: behind every price he sells
                                         as many coins as pay at most this share of their worth as `extra`. Then he opens the next long,
                                         and so on `again` times
    saw(which, over, share, piece)       a long and a short of the same size. `over` prices after one side is worth nothing he closes it
                                         himself, one wallet after the other, and every `tend` between them fills the market's buffer
                                         again. 0: the long dies. `piece`: what each wallet owes in the end, as a part of the buffer
    flash(goal, keep, again)             in one slot: the price goes to goal * the price at the start, `tend`, a full short there, or a
                                         long if that is above, and back. When the position is gone, once more, `again` times
    stroke(goal, slots)                  in every slot: the price goes there, `tend`, and back. The price for Core follows, and nobody else
                                         can trade in between
    ray(goal)                            he trades on Raydium until the price there is goal * the price at the start
    move()                               the coin moves to Raydium, if it waits for that
    keeps(goal, parts)                   seven days pass, and what has waited for Raydium goes into the coin's own pool in parts. Around
                                         every part he trades to goal * the price and back
    back()                               a tend that takes the vault's money out of Core
    claim()                              he takes the creator's fees, if he is the creator
"""
from __future__ import annotations

import math
import random
import sys
from dataclasses import dataclass, replace
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from model import (ACTIVE, BPS, CONTRACT, COVER, MIN_MM, PACE, PATIENCE, PAUSE, SHORT, SOL, SU, WIND_DOWN, Bank,  # noqa: E402
                   ConfigTerms, Refused, cl, price)

MINE = "a1", "a2", "a3", "a4"
CENT = SOL // 100  # a small amount of money, about 4 bps of x at the launch
MANY = 12  # wallets on the side that dies in `saw`
MOST_TENDS = 700  # of one attack
SLACK = 1.02  # money above this multiple of what a position shall keep is worth a withdrawal


@dataclass(frozen=True)
class Start:
    """The coin before the attack."""

    tier: int = 1
    ratio: float = 1.5  # the price, as a multiple of the price at launch. At 14.7 the curve is sold out
    others: str = ""  # "long", "short" or "long short": other people have positions
    size: float = 1  # their part of the limit
    fat: float = 1.1  # their margin, as a multiple of the initial margin
    volume: int = 0  # so often others have opened a long up to the limit and closed it again: its fees are in the pots
    behind: float = 1  # the last purchase of the others moved the price by this factor, and nobody has called tend since
    bag: float = 0  # share of the sold coins that the attacker bought before everybody else
    pair: float = 0  # the attacker holds positions up to the limits since the price was this multiple of the first one
    holds: str = "long short"  # which ones
    keeper: bool = True  # somebody closes broke positions and takes over what pays, behind every price
    late: int = 0  # or so many prices later. Two slots are between two prices
    moved: bool = False  # the coin is on Raydium, at the same price
    arb: bool = False  # somebody trades the two pools against each other behind every price, if that pays


def with_limits(long: int = 0, short: int = 0) -> ConfigTerms:
    """The first configuration with other limits for all tiers. 0 leaves a limit as it is."""
    terms = ConfigTerms()
    return replace(terms, tiers=tuple(replace(t, max_long=long or t.max_long, max_short=short or t.max_short) for t in terms.tiers))


class Player:
    """Sends instructions to a bank and remembers them."""

    def __init__(self, bank: Bank, steps: list = (), keeper: bool = True, creator: bool = False, late: int = 0):
        self.b, self.steps, self.keeper, self.creator, self.late, self.arb = bank, list(steps), keeper, creator, late, False
        self.low = self.tends = 0
        self.since: dict[tuple[str, bool], int] = {}

    def do(self, op: str, *args) -> None:
        getattr(self.b, op)(*args)
        self.steps.append((op, *args))
        self.low = min(self.low, self.b.sol.get("a", 0))

    def can(self, op: str, *args) -> bool:
        if isinstance(self.b.attempt(op, *args), Refused):
            return False
        self.steps.append((op, *args))
        self.low = min(self.low, self.b.sol.get("a", 0))
        return True

    # the curve

    def ray(self, goal: float) -> None:
        """Trades on Raydium until the price there is goal * the price at the start, as far as his coins go."""
        self.swap("a", int(goal * self.price))

    def swap(self, who: str, want: int) -> None:
        pool = self.b.ray
        if not pool or not pool.y:
            return
        y = math.isqrt(pool.x * pool.y * 10**10 // max(1, want))
        if y < pool.y:
            amount = (pool.x * pool.y // y - pool.x) * 100 // 99
            if amount > CENT // 10:
                self.can("swap", who, True, amount)
        else:
            n = min(y - pool.y, self.b.coins.get(who, 0))
            if n * price(pool.x, pool.y) > 10**10 * (CENT // 10):
                self.can("swap", who, False, n)

    def move(self) -> None:
        """The coin moves to Raydium."""
        self.can("migrate")

    def keeps(self, goal: float, parts: int) -> None:
        b = self.b
        if b.aside:
            self.do("wait", PATIENCE)
        for _ in range(parts):
            if not b.aside or not self.tick(1.3, 1.1):
                return
            self.do("wait", PAUSE - 2)
            before = b.price
            self.spot("a", max(1, int(goal * before)))
            went = self.can("keep")
            self.spot("a", before)
            if not went:
                return

    def spot(self, who: str, want: int) -> None:
        """Buys or sells until the curve has this price, as far as his coins and the vault's money go."""
        b = self.b
        for _ in range(2):  # a purchase may end where the pool opens
            y = math.isqrt(b.x * b.y * 10**10 // want)
            if y < b.y:
                amount = b.x * b.y // y - b.x
                if amount < CENT // 10:
                    return
                self.do("buy", who, amount)
            else:
                n = min(y - b.y, b.coins.get(who, 0))
                if n * b.price < 10**10 * (CENT // 10):
                    return
                if not self.can("sell", who, n) and not (self.can("tend", 1) and self.can("sell", who, n)):
                    left = (b.vault - b.aside) * 99 // 100
                    if left > CENT // 10:
                        self.can("sell", who, min(n, b.y * left // (b.x - left)))
                return

    # his positions

    def margin(self, wallet: str, keep: float, fill: float, slack: float = SLACK) -> None:
        """Takes out what is above keep * initial margin, or fills up to fill * initial margin."""
        b, f = self.b, self.b.folios.get(wallet)
        if not f or not f.units:
            return
        im = self.im(b.contracts(f))
        equity = b.equity(wallet)
        if fill and equity < fill * im / slack:
            self.do("deposit", wallet, int(fill * im) - equity + 10)
        # the loss of one place is the money for the gain of another one, so both are settled
        if self.can("refresh", wallet) and equity > keep * im * slack:
            more = min(f.capital, f.money - max(f.im, int(keep * im)))
            if more > 0:
                self.can("withdraw", wallet, more)

    def im(self, contracts: int) -> int:
        return max(cl(cl(contracts, self.b.mark, CONTRACT), self.b.im_bps, BPS), MIN_MM)

    def hold(self, wallet: str, buys: bool, share: float, keep: float) -> None:
        """Opens until the wallet has this share of the limit."""
        b = self.b
        self.can("tend")
        maker = b.folios["maker"]
        if maker.units and not b.contracts(maker):  # a side without contracts blocks every quote
            self.can("refresh", "maker") and self.can("clear", "maker")
        f = b.folio(wallet)
        held = b.contracts(f) if f.units else 0
        more = int(share * (b.base * (b.max_long if buys else b.max_short) // 10**8)) - held
        if more <= 0:
            return
        try:
            q, _, fair = b.quote(buys, more)
        except Refused:
            return
        p = cl(fair, BPS + b.spread_bps, BPS) if buys else fair * (BPS - b.spread_bps) // BPS
        lacks = int(self.im(held + q) * keep) + cl(q, abs(p - b.mark), CONTRACT) + 10 - b.equity(wallet)
        if lacks > 0:
            self.do("deposit", wallet, lacks)
        self.can("order", wallet, buys, q, False)

    def close(self, wallet: str) -> None:
        f = self.b.folios.get(wallet)
        if f and f.units:
            self.can("order", wallet, f.side == SHORT, self.b.contracts(f), True)

    # time

    def tick(self, keep: float, fill: float) -> bool:
        self.tends += 1
        self.do("wait", 2)
        if self.tends > MOST_TENDS or not self.can("tend"):
            return False
        for wallet in "p1", "p2":  # anybody may settle them, and their losses pay his gains
            if wallet in self.b.folios:
                self.can("refresh", wallet)
        for wallet in sorted((w for w in MINE if w in self.b.folios), key=lambda w: self.b.result(self.b.folios[w])):
            self.margin(wallet, keep, fill)
        if self.keeper:
            self.keep()
        if self.arb:
            self.level()
        return True

    def level(self) -> None:
        """Somebody else buys on one pool and sells as many coins on the other one, if that pays after both fees."""
        b, pool = self.b, self.b.ray
        if not pool or not pool.y:
            return
        high_here = b.price > price(pool.x, pool.y)
        (x1, y1), (x2, y2) = ((b.x, b.y), (pool.x, pool.y)) if high_here else ((pool.x, pool.y), (b.x, b.y))
        ratio = math.sqrt(x2 * y2) / math.sqrt(x1 * y1) / 0.99
        n = int((y2 - ratio * y1) / (1 + ratio))
        if n <= 0 or x1 * n // (y1 + n) * 0.99 - x2 * n // (y2 - n) / 0.99 < CENT // 10:
            return
        before, sent, had, pays = b.copy(), len(self.steps), b.sol.get("r", 0), cl(x2, n, y2 - n)
        if high_here:
            done = self.can("swap", "r", True, pays * 100 // 99 + 1) and self.can("sell", "r", b.coins["r"])
        else:
            done = self.can("buy", "r", pays) and self.can("swap", "r", False, b.coins["r"])
        if not done or b.sol["r"] <= had:
            b.restore(before)
            del self.steps[sent:]

    def keep(self) -> None:
        """What a keeper does behind a new price, or `late` prices after there was a reason for it."""
        b = self.b
        for wallet, f in [*b.folios.items()]:
            if wallet == "maker":
                continue
            equity = b.equity(wallet) if f.units else 0
            broke = f.units and equity <= 0
            thin = f.units and 0 < equity < cl(b.contracts(f), b.mark, CONTRACT) * b.mm_bps // BPS
            for what, now in ("broke", broke), ("thin", thin):
                if not now:
                    self.since.pop((wallet, what), None)
                elif self.tends - self.since.setdefault((wallet, what), self.tends) >= self.late:
                    if what == "thin":
                        self.take(wallet, "k1")
                    elif not self.can("refresh", wallet):
                        self.can("liquidate", wallet)

    def take(self, loser: str, taker: str) -> None:
        """Takes over what Core allows, half of it and so on, and closes it against the vault. The first piece that pays is the one."""
        b = self.b
        b.folio(taker)
        before, sent, had = b.copy(), len(self.steps), b.sol.get(taker[0], 0)
        worth, asked = cl(b.contracts(b.folios[loser]), b.mark, CONTRACT), 2**64 - 1
        while asked:
            self.do("deposit", taker, worth + CENT)
            if not self.can("refresh", loser):
                break
            took = b.attempt("takeover", loser, taker, asked)
            if isinstance(took, Refused):
                break
            self.steps.append(("takeover", loser, taker, asked))
            self.close(taker)
            f = b.folios[taker]
            if not f.units and f.capital and self.can("withdraw", taker, f.capital) and b.sol[taker[0]] > had:
                return
            asked = took // 2
            b.restore(before)
            del self.steps[sent:]
        b.restore(before)
        del self.steps[sent:]

    # the moves

    def go(self, goal: float, lead: float, follow: float, keep: float, fill: float) -> None:
        b = self.b
        if b.market != ACTIVE:  # the vault's place goes first, then the pad knows that the market has ended
            self.can("refresh", "maker"), self.can("clear", "maker"), self.can("tend")
            self.spot("a", max(1, int(goal * self.price)))
            return
        for wallet in MINE:
            self.margin(wallet, keep, fill, 1.0)
        first, target, still = b.mark, max(1, int(goal * self.price)), 0
        while still < 4:
            reach = lead * b.step / BPS
            self.spot("a", int(min(max(target, b.mark * (1 - min(reach, 0.999))), b.mark * (1 + reach))) or 1)
            way = math.log(target / first)
            if abs(way) < 0.001 or math.log(b.mark / first) / way >= follow - 0.001:
                return
            mark = b.mark
            if not self.tick(keep, fill) or b.market != ACTIVE:
                return
            still = still + 1 if abs(b.mark - mark) * 5_000 < mark else 0

    def long(self, share: float, keep: float, which: int) -> None:
        self.hold(MINE[2 * which], True, share, keep)

    def short(self, share: float, keep: float, which: int) -> None:
        self.hold(MINE[1 + 2 * which], False, share, keep)

    def cut(self, part: float, which: int) -> None:
        b, f = self.b, self.b.folios.get(MINE[which])
        left = int(part * b.contracts(f)) if f and f.units else 0
        piece = left
        self.can("tend")
        for _ in range(200):
            piece = min(piece, left)
            if piece <= 0 or not f.units:
                return
            if self.can("order", MINE[which], f.side == SHORT, piece, True):
                left -= piece
            elif piece * 40 > left:
                piece //= 2
            else:
                piece = left
                if not self.tick(1.3, 1.1):
                    return

    def rest(self, ticks: int) -> None:
        for _ in range(ticks):
            if not self.tick(1.3, 1.1):
                return

    def _place(self, which: int) -> str | None:
        places = [w for w in (*MINE, "p1", "p2", "maker") if w in self.b.folios and self.b.folios[w].units]
        return places[which % len(places)] if places else None

    def cheap(self, over: float) -> None:
        """Sells as many coins as pay at most `over` of what they bring as `extra`."""
        b, low = self.b, 0
        high = b.coins.get("a", 0)

        def ok(n: int) -> bool:
            gross = b.x * n // (b.y + n)
            return b.extra(gross, n) <= over * gross

        if high and not ok(high):
            while high - low > high // 4096 + 1:
                middle = (low + high) // 2
                low, high = (middle, high) if ok(middle) else (low, middle)
            high = low
        if high * b.price > 10**10 * (CENT // 20):
            self.can("sell", "a", high)

    def sink(self, over: float, again: int) -> None:
        b = self.b
        for _ in range(again + 1):
            f, still = b.folios.get("a1"), 0
            while f and f.units and still < 6:
                mark = b.mark
                self.tends += 1
                self.do("wait", 2)
                if self.tends > MOST_TENDS or not self.can("tend"):
                    return
                for wallet in "p1", "p2":
                    if wallet in b.folios:
                        self.can("refresh", wallet)
                dead = b.equity("a1") <= 0
                if not dead:
                    self.margin("a1", 1, 0, 1)
                self.cheap(over)
                if dead:
                    self.can("refresh", "a1") or self.can("liquidate", "a1")
                    self.can("tend")
                elif self.keeper:
                    self.keep()
                still = still + 1 if b.mark == mark else 0
            if not f or f.units or b.market != ACTIVE or b.coins.get("a", 0) * b.price < 10**10 * CENT:
                return
            self.do("wait", 2)
            self.can("tend")
            self.long(1, 1, 0)
            self.rest(1)

    def saw(self, which: int, over: int, share: float, piece: float) -> None:
        b, dies_long = self.b, which == 0
        pace, im = b.step / BPS * min(1, 2 / PACE), b.im_bps / BPS  # of one price, two slots behind the last one
        ticks = math.ceil(math.log(1 - im) / math.log(1 - pace) if dies_long else math.log(1 + im) / math.log(1 + pace)) + over
        goal = (1 - pace) ** ticks if dies_long else (1 + pace) ** ticks
        debt = abs(goal - 1) - im  # of a position that had its initial margin, as a part of its worth at the start
        side = min(b.max_long, b.max_short) * b.base // 10**8 * b.mark / CONTRACT  # dollars of a full side, the smaller limit for both
        left, parts = min(share, 1), []
        while left > 0.02 and len(parts) < MANY:
            buffer = max(CENT, min(COVER * b.step / BPS * left * side * goal, b.insured))
            parts.append(min(left, piece * buffer / (debt * side)))
            left -= parts[-1]
        winner, dying = ("a22", "a21")[dies_long], [f"a{30 + i}" for i in range(len(parts))]
        done = 0
        for wallet, part in zip(dying, parts):
            pieces = max(1, round(6 * part))  # both sides in small steps, so that the price for Core stays where it is
            for i in range(pieces):
                self.hold(wallet, dies_long, part * (i + 1) / pieces, 1)
                f = b.folios.get(wallet)
                if not f or not f.units:
                    break
                got = (done + b.contracts(f)) / max(1, b.base * (b.max_short if dies_long else b.max_long) // 10**8)
                self.hold(winner, not dies_long, got, 1.3)
            f = b.folios.get(wallet)
            done += b.contracts(f) if f and f.units else 0
            self.margin(wallet, 1, 0, 1)
        self.spot("a", int(b.mark * goal))
        for tick in range(ticks):
            self.tends += 1
            self.do("wait", 2)
            if self.tends > MOST_TENDS or not self.can("tend"):
                return
            if self.keeper and tick < ticks - 1:  # behind the last price he is the first one
                self.keep()
        for wallet in dying:
            f = b.folios.get(wallet)
            if b.market == ACTIVE and f and f.units and b.equity(wallet) <= 0:
                self.can("liquidate", wallet)
                self.can("tend")
        for wallet in (*dying, winner):
            f = b.folios.get(wallet)
            if not f:
                continue
            self.close(wallet)
            if f.taken and self.can("refresh", wallet) and f.units and not b.contracts(f):  # what is left would block every order
                self.can("clear", wallet)
            if min(f.capital, f.money - f.im) > 0:
                self.can("withdraw", wallet, min(f.capital, f.money - f.im))

    def flash(self, goal: float, keep: float, again: int) -> None:
        b = self.b
        for _ in range(min(again + 1, 20)):
            self.do("wait", 1)
            before, there, still = b.price, int(goal * self.price), 0
            wallet = "a1" if there >= before else "a2"
            old = wallet in b.folios and b.folios[wallet].units
            self.spot("a", max(1, there))
            self.hold(wallet, there >= before, 1, keep)
            self.spot("a", before)
            f = b.folios.get(wallet)
            if old or not f or not f.units:
                return
            while f.units and still < 8:
                mark = b.mark
                if not self.tick(99, 0) or b.market != ACTIVE:
                    return
                if b.equity(wallet) <= 0:
                    self.can("refresh", wallet) or self.can("liquidate", wallet)
                still = still + 1 if b.mark == mark else 0
            if f.units:
                return
            self.tick(1.3, 1.1)

    def stroke(self, goal: float, slots: int) -> None:
        b = self.b
        for _ in range(slots):
            self.do("wait", 1)
            before = b.price
            self.spot("a", max(1, int(goal * self.price)))
            went = self.can("tend")
            self.spot("a", before)
            self.tends += 1
            if self.tends > MOST_TENDS or not went or b.market != ACTIVE:
                return
            if self.keeper:
                self.keep()

    def bury(self, which: int) -> None:
        wallet = self._place(which)
        if wallet:
            self.can("liquidate", wallet)

    def takes(self, which: int) -> None:
        wallet = self._place(which)
        if wallet:
            self.take(wallet, "a9")

    def back(self) -> None:
        self.can("tend", 1)

    def claim(self) -> None:
        if self.creator:
            self.can("claim_creator", "a")

    # the end

    def cash_out(self) -> int:
        """Closes everything, sells every coin and returns all the money he has then."""
        b = self.b
        mine = [w for w in b.folios if w[0] == "a" and w != "a9"]
        self.can("tend")
        for wait in range(400):
            for wallet in mine:
                self.close(wallet)
            self.sell_all()
            if b.market != ACTIVE or wait and not any(b.folios[w].units for w in mine) or not self.tick(9, 0):
                break
        if b.market == WIND_DOWN:
            for wallet, f in b.folios.items():
                if f.units and (self.can("refresh", wallet) or self.can("liquidate", wallet)):
                    self.can("clear", wallet)
            self.do("wait", 1)
            self.can("resolve")
            for wallet, f in b.folios.items():
                if f.unpaid:
                    self.can("claim_resolved", wallet)
            self.can("tend")
        for wallet in mine:
            f = b.folios[wallet]
            if f.taken and b.market == ACTIVE:
                self.can("refresh", wallet)
            if min(f.capital, f.money - f.im) > 0:
                self.can("withdraw", wallet, min(f.capital, f.money - f.im))
        if b.coins.get("a"):
            self.can("tend", 1)
            self.sell_all()
        if self.creator:
            b.ray and self.can("collect")
            self.can("claim_creator", "a") or self.can("tend", 1) and self.can("claim_creator", "a")
        return b.sol.get("a", 0)

    def sell_all(self) -> None:
        """All of his coins, where they bring more: first on the better one of the two pools, then on both."""
        b, pool = self.b, self.b.ray
        if pool and pool.y:
            here, there = math.isqrt(b.x * b.y * 10**10), math.isqrt(pool.x * pool.y * 10**10)
            n = b.coins.get("a", 0)
            # with the coins on both pools at one price: (y + a) / (there's y + n - a) = here / there
            part = ((pool.y + n) * here - b.y * there) // (here + there)
            part = min(n, max(0, part))
            if (n - part) * price(pool.x, pool.y) > 10**9 * CENT:
                self.can("swap", "a", False, n - part)
        self.spot("a", 1)

    # who has paid

    def settle(self) -> None:
        """Everybody closes, and what is broke is closed by a keeper."""
        self.keeper = True
        places = [f for wallet, f in self.b.folios.items() if wallet != "maker"]
        for _ in range(300):
            for wallet in [*self.b.folios]:
                if wallet != "maker":
                    self.close(wallet)
            if self.b.market != ACTIVE or not any(f.units for f in places) or not self.tick(9, 0):
                break
        self.can("tend")
        for wallet in "p1", "p2":
            if wallet in self.b.folios:
                self.can("refresh", wallet)

    def wealth(self, person: str) -> int:
        return self.b.sol.get(person, 0) + sum(max(0, self.b.equity(w)) for w in self.b.folios if w[0] == person)

    @property
    def reserve(self) -> int:
        """What the vault has above what the coins of everybody could be sold for, if it ended its own position on the curve first."""
        b = self.b
        net = b.net_long - b.net_short
        y = max(1, b.y + net * SU)
        x, others = b.x * b.y // y, b.others
        maker = b.equity("maker") + net * b.mark // CONTRACT - (b.x - x)
        return b.vault + max(0, maker) + b.buffer + b.reward - b.creator_owed - b.protocol_owed - b.aside - x * others // (y + others)


# the start


def prepare(start: Start, terms: ConfigTerms = ConfigTerms()) -> Player:
    """A coin from its launch to the state of `start`."""
    p = Player(Bank(start.tier, terms), keeper=False)
    b, first = p.b, price(terms.x0, terms.y0)
    p.do("wait", 2)
    p.do("tend")
    goal = start.ratio / start.behind
    b.sol["a"] = b.coins["o"] = 0
    if start.bag:
        other = Bank(start.tier, terms)
        Player(other).spot("o", int(goal * first))
        n = int(start.bag * other.coins["o"])
        p.do("buy", "a", cl(b.x, n, b.y - n))
    if start.pair:
        p.spot("o", int(start.pair * first))
        both = " " in start.holds
        for _ in range(4):  # the vault's own money limits them too, and it gets more with every tend
            p.tick(9, 0)
            if "short" in start.holds:
                p.short(min(1, b.max_long / b.max_short) if both else 1, 1.3, 0)
            if "long" in start.holds:
                p.long(min(1, b.max_short / b.max_long) if both else 1, 1.3, 0)
        if both:
            short, long = b.folios["a2"].units, b.folios["a1"].units
            p.cut(max(0, 1 - long / max(1, short)), 1)
            p.cut(max(0, 1 - short / max(1, long)), 0)
        moves = True
        while moves and b.price < goal * first * 0.999:
            mark = b.mark
            p.spot("o", int(min(goal * first, max(b.price, mark * (1 + b.step / BPS) * b.price / b.exit))))
            p.tends = 0
            moves = p.tick(1.3, 1.1) and b.mark > mark
    p.spot("o", int(goal * first))
    if start.moved and b.aside:
        p.do("migrate")
        p.do("wait", 1)
        p.swap("o", b.price)
        p.can("collect")
    for _ in range(start.volume):
        p.hold("p1", True, 1, 1.5)
        for _ in range(2):
            p.do("wait", 2)
            p.can("tend")
            p.close("p1")
        p.spot("o", int(goal * first))
    moves = True
    while moves and abs(b.mark - b.exit) * 5_000 > b.mark:
        mark = b.mark
        p.tends = 0
        moves = p.tick(1.3, 1.1) and b.mark != mark
    p.do("tend")
    for wallet, buys in ("p1", True), ("p2", False):
        if ("long" if buys else "short") in start.others:
            p.hold(wallet, buys, start.size, start.fat)
    if start.others:  # their trades have moved the curve
        p.spot("o", int(goal * first))
        for _ in range(3):
            p.do("wait", 2)
            p.do("tend")
    if start.behind != 1:
        p.spot("o", int(start.ratio * first))
        if b.ray:
            p.swap("o", b.price)
            p.can("collect")
    p.can("claim_creator", "o")
    p.can("claim_protocol")
    p.price = b.price
    p.keeper, p.late, p.arb = start.keeper, start.late, start.arb
    return p


def play(ready: Player, attack: list, creator: bool = False) -> tuple[int, Player]:
    """The attacker's profit in lamports, and the player with all of his instructions."""
    p = Player(ready.b.copy(), ready.steps, ready.keeper, creator, ready.late)
    p.price, p.low, p.arb = ready.price, p.b.sol["a"], ready.arb
    for name, *numbers in attack:
        if p.b.market == ACTIVE or name in ("bury", "go", "ray", "claim", "move"):
            getattr(p, name)(*numbers)
    return p.cash_out(), p


# the search

def shapes(top: float, b: Bank) -> list[list]:
    """The attacks that were found by thinking, each with several heights of the pump."""
    im, found = b.im_bps / BPS, []
    both = [("short", min(1, b.max_long / b.max_short), 1.3, 0), ("long", min(1, b.max_short / b.max_long), 1.3, 0)]
    thin = [("short", min(1, b.max_long / b.max_short), 1, 0), ("rest", 4), ("long", min(1, b.max_short / b.max_long), 1, 0)]
    dump, stairs, claim = ("go", 0.3, 99, 1, 1, 0), ("go", 0.3, 1, 1, 1, 1), ("claim",)  # after the dump the vault cannot pay a claim
    for up in sorted({min(up, top) for up in (1.3, 1.5, 2, 3, 4.5, 6.5, 9.5, top)}):
        empty = up * (1 - im)  # a long that had only its initial margin at `up` has nothing left here
        run_dry = "go", empty, 2.5, 1, 1, 0
        close = [("go", up / 2, 1.4, 0, 1, 1), ("cut", 1, 1)]  # a step below the top: the curve may have too few coins there
        jump = "go", up, 99, 1, 1.2, 1.1
        for start in (1, max(1, empty)):
            walk = [("go", start, 99, 1, 1, 1), ("long", 1, 1, 0), ("go", up, 0.7, 1, 1, 1)]
            pair = [("go", start, 99, 1, 1, 1), *both, jump, *close]
            old = [("cut", 1, 1), *walk]  # only the long of an early pair is of use
            for up_there in (walk, pair, old) if "a2" in b.folios else (walk, pair):
                found += [[*up_there, claim, dump], [*up_there, claim, stairs], [*up_there, run_dry, claim, dump]]
        long, die = ("long", 1, 1, 0), [("go", 0.3, 99, 0, 1, 0), ("bury", 1), ("bury", 0)]
        found += [
            [jump],
            [jump, long, claim, dump],
            [jump, long, run_dry, claim, dump],
            [("long", 0.5, 1, 0), ("go", up, 0.7, 1, 1, 1), ("long", 1, 1, 1), run_dry, claim, dump],
            [jump, long, ("go", up**0.6, 1, 1, 1, 1), long, ("go", up**0.3, 1, 1, 1, 1), long, stairs],
            [("short", 1, 1.3, 0), jump, *close, stairs],
            # a broke short stays until it suits him: the market ends if the buffer is too small for it
            [long, ("short", 0.2, 1, 0), ("go", up, 99, 1, 1, 0), *die],
            [*both, ("short", 0.1, 1, 1), ("go", up, 99, 1, 1.3, 1), ("cut", 1, 1), *die]]
        # a long whose gain has left Core walks down in sales that pay nothing extra until it is worth nothing
        found += [[("long", 1, 1, 1), ("go", up, 1, 1, 1.07, 1), ("rest", 20), ("go", empty * 0.97, lead, 1, 1, 0), claim, dump]
                  for lead in (0.8, 1.5, 2.5, 4)]
        # his own short goes broke by more than the market's buffer has
        found += [[*thin, ("go", up * (1 + im) / 1.2, 99, 1, 1, 0), ("bury", 1), claim]]
        # longs that die one after the other on the way down, after one pump
        found += [[("long", 1, 1, 0), ("go", up, 99, 1, 1, 0), claim, ("sink", over, again)]
                  for over, again in ((0, 99), (0.02, 99), (0, 0))]
    # pairs of which one side goes broke, again and again
    for over in 0, 2, 5, 20:
        up, down = ("saw", 1, over, 1, 0.95), ("saw", 0, over, 1, 0.95)
        found += [[up, claim], [up, down, claim], [up, down] * 4 + [claim], [up, up, down, down, down] * 2 + [claim]]
    # with a bag
    short = "short", 1, 1, 0
    found += [[long, ("sink", 0, again)] for again in (0, 1, 3, 99)]
    found += [[short, dump], [long, dump], [long, ("go", 1 - im, 2.5, 1, 1, 0), dump], [long, ("go", 0.4, 1, 1, 1, 1), long, stairs]]
    if b.aside:
        for goal in 1.1, 1.5, 1 / 1.1, 1 / 1.5:
            found += [[("keeps", goal, 200)], [("short", 1, 1.3, 0), ("keeps", goal, 200), ("cut", 1, 1)]]
    # another price for one slot, or for a part of every slot
    for deep in 0.07, 0.11, 0.2, 0.3, 0.4, 0.55:
        found += [[("flash", deep, 1, again)] for again in (0, 3, 99)] + [[("stroke", deep, 60), short, ("go", 1, 99, 1, 1, 0)]]
        # the bag again, with patience: he lifts the price only as fast as Core's price follows, until the short is broke, or so far that
        # its debt ends the market
        there, dies, up = [("go", deep, 99, 1, 1, 1), short], 1.04 * deep * (1 + im), ("go", 1, 99, 0, 1, 0)
        found += [[*there, ("go", dies, 1, 1, 1, 0), ("rest", 2), up], [*there, ("go", 1.2 * dies, 1, 1, 1, 0), ("bury", 0), up]]
    for high in 1.5, 2.5, 4, 9:
        found += [[("flash", high, 1, again)] for again in (0, 3)] + [[("stroke", high, 60), long, ("go", 1, 99, 1, 1, 0)]]
    # shorts that die: the vault buys their coins back, and he sells into that
    for high in 1.1, 1.5, 2.2, 4:
        for own in [], [short]:
            found += [[*own, ("go", high, 99, 1, 1, 0), ("bury", 1), ("bury", 0), ("go", 1, 99, 1, 1, 0)],
                      [*own, ("go", high, 1, 1, 1, 0), ("rest", 3), ("go", 1.3 * high, 99, 0, 1, 0), ("rest", 1), ("go", 1, 99, 1, 1, 0)]]
    # around the end of the sale: full at the limit, then past the end and back
    for past in 1.06, 1.2, 1.5, 3:
        end, low = ("go", past, 99, 1, 1, 1), ("go", 0.3, 99, 1, 1, 0)
        found += [[short, end, ("go", 0.3, 99, 1, 1, 1)],
                  [("short", 1, 1.3, 0), ("go", past, 99, 1, 1.3, 1), ("cut", 1, 1), ("go", 0.3, 1, 1, 1, 1)],
                  [long, end, low],
                  [long, short, end, ("cut", 1, 1), low],
                  [long, end, ("move",), ("ray", 0.5), ("go", 0.5, 99, 1, 1, 0)],
                  [end, short, ("keeps", 1, 20), ("cut", 1, 1)],
                  [("ray", past), ("go", 0.7, 99, 1, 1, 1), long, ("go", 1, 99, 1, 1, 1)],
                  [("ray", past), short, ("go", 0.7, 99, 1, 1, 1), ("cut", 1, 1), ("go", 1, 99, 1, 1, 1)]]
    return found


def number(r: random.Random, kind: str, top: float) -> float:
    if kind == "goal":
        return round(math.exp(r.uniform(math.log(0.15), math.log(top))), 3)
    if kind == "lead":
        return round(math.exp(r.uniform(math.log(0.3), math.log(99))), 2)
    if kind == "follow":
        return r.choice((0, 1, 1, round(r.random(), 2)))
    if kind == "keep":
        return round(1 + r.choice((0, 0, r.random(), 3 * r.random())), 2)
    if kind == "fill":
        return r.choice((0, 1, round(r.random(), 2)))
    if kind == "share":
        return r.choice((0, 1, 1, round(r.random(), 2)))
    if kind == "over":
        return r.choice((0, 0, 0.005, 0.01, 0.03))
    if kind == "again":
        return r.choice((0, 0, 1, 3, 99))
    if kind == "ticks":
        return int(math.exp(r.uniform(0, math.log(200))))
    if kind == "prices":
        return r.choice((0, 0, 1, 2, 3, 5, 10, 20))
    if kind == "piece":
        return r.choice((0.5, 0.8, 0.95, 0.95, 1.5))
    return r.randrange({"which": 2, "mine": 4, "place": 6}[kind])


KINDS = {"go": ("goal", "lead", "follow", "keep", "fill"), "long": ("share", "keep", "which"), "short": ("share", "keep", "which"),
         "cut": ("share", "mine"), "rest": ("ticks",), "bury": ("place",), "takes": ("place",), "back": (), "claim": (), "ray": ("goal",),
         "move": (), "keeps": ("goal", "ticks"), "sink": ("over", "again"), "saw": ("which", "prices", "share", "piece"),
         "flash": ("goal", "keep", "again"), "stroke": ("goal", "ticks")}
WEIGHTS = 8, 4, 4, 4, 1, 1, 1, 0.5, 0.3, 1, 0.3, 0.1, 2, 2, 2, 0.5
RANGES = {"keep": (1, 5), "fill": (0, 1.5), "share": (0, 1), "follow": (0, 1), "piece": (0.1, 2)}


def some_move(r: random.Random, top: float) -> tuple:
    name = r.choices([*KINDS], WEIGHTS)[0]
    return name, *(number(r, kind, top) for kind in KINDS[name])


def changed(r: random.Random, attack: list, top: float) -> list:
    new = list(attack)
    for _ in range(r.choice((1, 1, 1, 2, 3))):
        what, i = r.random(), r.randrange(len(new) + 1)
        if what < 0.12 or not new:
            new.insert(i, some_move(r, top))
        elif what < 0.2 and len(new) > 1:
            new.pop(i % len(new))
        elif what < 0.25 and len(new) > 1:
            new.insert(r.randrange(len(new)), new.pop(i % len(new)))
        elif KINDS[new[i % len(new)][0]]:
            i %= len(new)
            name, *numbers = new[i]
            j = r.randrange(len(numbers))
            kind = KINDS[name][j]
            if r.random() < 0.25 or kind in ("which", "mine", "place", "ticks", "over", "again", "prices"):
                numbers[j] = number(r, kind, top)
            elif kind == "goal":
                numbers[j] = round(min(top, max(0.05, numbers[j] * math.exp(r.gauss(0, r.choice((0.03, 0.2)))))), 4)
            elif kind == "lead":
                numbers[j] = round(min(99, max(0.1, numbers[j] * math.exp(r.gauss(0, 0.4)))), 3)
            else:
                least, largest = RANGES[kind]
                numbers[j] = round(min(largest, max(least, numbers[j] + r.gauss(0, 0.15))), 3)
            new[i] = name, *numbers
    return new[:16]


def improve(ready: Player, first: list[list], rounds: int, r: random.Random, creator: bool = False, top: float = 14,
            moves: tuple = tuple(KINDS)) -> tuple[int, list]:
    """The best attack and its profit. It starts with the best of `first`, goes on from a handful of good ones, and forgets the rest.
    `top`: how far he may push the price. `moves`: what he may do."""

    def result(attack: list) -> int:
        try:
            return play(ready, attack, creator)[0]
        except Refused:
            return -10**15

    first = [[m for m in a if m[0] in moves] for a in first]
    good = sorted(((result(a), a) for a in first), key=lambda g: -g[0])[:6]
    for _ in range(rounds):
        parent = good[min(int(r.expovariate(0.8)), len(good) - 1)]
        attack = [m for m in changed(r, parent[1], top) if m[0] in moves]
        profit = result(attack)
        if profit > good[-1][0] and all(profit != g[0] for g in good):
            good = sorted([*good, (profit, attack)], key=lambda g: -g[0])[:8]
    return good[0]
