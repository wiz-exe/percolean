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
from model import ACTIVE, BPS, CONTRACT, MIN_MM, SHORT, USD, WIND_DOWN, Bank, ConfigTerms, Refused, cl, price  # noqa: E402

FIRST = price(ConfigTerms().x0, ConfigTerms().y0)  # the price at launch
MINE = "a1", "a2", "a3", "a4"
MOST_TENDS = 700  # of one attack
SLACK = 1.02  # money above this multiple of what a position shall keep is worth a withdrawal


@dataclass(frozen=True)
class Start:
    """The coin before the attack."""

    tier: int = 1
    ratio: float = 1.5  # the price, as a multiple of the price at launch. At 14.7 the curve is sold out
    others: str = ""  # "long", "short" or "long short": other people hold the limit
    fat: float = 1.1  # their margin, as a multiple of the initial margin
    volume: float = 0  # what others have traded before, as a multiple of x: the vault has earned its share of the fees
    behind: float = 1  # the last purchase of the others moved the price by this factor, and nobody has called tend since
    bag: float = 0  # share of the sold coins that the attacker bought before everybody else
    pair: float = 0  # the attacker holds positions up to the limits since the price was this multiple of the first one
    holds: str = "long short"  # which ones
    keeper: bool = True  # somebody closes broke positions and takes over what pays, behind every price


def with_limits(long: int = 0, short: int = 0) -> ConfigTerms:
    """The first configuration with other limits for all tiers. 0 leaves a limit as it is."""
    terms = ConfigTerms()
    return replace(terms, tiers=tuple(replace(t, max_long=long or t.max_long, max_short=short or t.max_short) for t in terms.tiers))


class Player:
    """Sends instructions to a bank and remembers them."""

    def __init__(self, bank: Bank, steps: list = (), keeper: bool = True, creator: bool = False):
        self.b, self.steps, self.keeper, self.creator = bank, list(steps), keeper, creator
        self.low = self.tends = 0

    def do(self, op: str, *args) -> None:
        getattr(self.b, op)(*args)
        self.steps.append((op, *args))
        self.low = min(self.low, self.b.usdc.get("a", 0))

    def can(self, op: str, *args) -> bool:
        if isinstance(self.b.attempt(op, *args), Refused):
            return False
        self.steps.append((op, *args))
        self.low = min(self.low, self.b.usdc.get("a", 0))
        return True

    # the curve

    def spot(self, who: str, want: int) -> None:
        """Buys or sells until the curve has this price, as far as his coins and the vault's money go."""
        b = self.b
        for _ in range(2):  # a purchase may end where the pool opens
            y = math.isqrt(b.x * b.y * 10**10 // want)
            if y < b.y:
                amount = b.x * b.y // y - b.x
                if amount < USD // 10:
                    return
                self.do("buy", who, amount)
            else:
                n = min(y - b.y, b.coins.get(who, 0))
                if n * b.price < 10**10 * (USD // 10):
                    return
                if not self.can("sell", who, n) and not (self.can("tend", 1) and self.can("sell", who, n)):
                    left = b.vault * 99 // 100
                    if left > USD // 10:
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
        return True

    def keep(self) -> None:
        """What a keeper does behind a new price."""
        b = self.b
        for wallet, f in [*b.folios.items()]:
            if not f.units or wallet == "maker":
                continue
            equity, worth = b.equity(wallet), cl(b.contracts(f), b.mark, CONTRACT)
            if equity <= 0:
                self.can("refresh", wallet) or self.can("liquidate", wallet)
            elif equity < worth * b.mm_bps // BPS:
                self.take(wallet, "k1")

    def take(self, loser: str, taker: str) -> None:
        """Takes over what Core allows, half of it and so on, and closes it against the vault. The first piece that pays is the one."""
        b = self.b
        b.folio(taker)
        before, sent, had = b.copy(), len(self.steps), b.usdc.get(taker[0], 0)
        worth, asked = cl(b.contracts(b.folios[loser]), b.mark, CONTRACT), 2**64 - 1
        while asked:
            self.do("deposit", taker, worth + USD)
            if not self.can("refresh", loser):
                break
            took = b.attempt("takeover", loser, taker, asked)
            if isinstance(took, Refused):
                break
            self.steps.append(("takeover", loser, taker, asked))
            self.close(taker)
            f = b.folios[taker]
            if not f.units and f.capital and self.can("withdraw", taker, f.capital) and b.usdc[taker[0]] > had:
                return
            asked = took // 2
            b.restore(before)
            del self.steps[sent:]
        b.restore(before)
        del self.steps[sent:]

    # the moves

    def go(self, goal: float, lead: float, follow: float, keep: float, fill: float) -> None:
        b = self.b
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
        self.can("tend")
        for wait in range(400):
            for wallet in MINE:
                self.close(wallet)
            self.spot("a", 1)
            if b.market != ACTIVE or wait and not any(b.folios[w].units for w in MINE if w in b.folios) or not self.tick(9, 0):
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
        for wallet in MINE:
            f = b.folios.get(wallet)
            if f and f.taken and b.market == ACTIVE:
                self.can("refresh", wallet)
            if f and min(f.capital, f.money - f.im) > 0:
                self.can("withdraw", wallet, min(f.capital, f.money - f.im))
        if b.coins.get("a"):
            self.can("tend", 1)
            self.spot("a", 1)
        if self.creator:
            self.can("claim_creator", "a") or self.can("tend", 1) and self.can("claim_creator", "a")
        return b.usdc.get("a", 0)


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
        return self.b.usdc.get(person, 0) + sum(max(0, self.b.equity(w)) for w in self.b.folios if w[0] == person)

    @property
    def reserve(self) -> int:
        """What the vault has above what the coins of everybody could be sold for. Its own coins are not in it."""
        b = self.b
        return b.vault + max(0, b.equity("maker")) + b.buffer + b.reward - b.creator_owed - b.protocol_owed - b.claim


# the start


def prepare(start: Start, terms: ConfigTerms = ConfigTerms()) -> Player:
    """A coin from its launch to the state of `start`."""
    p = Player(Bank(start.tier, terms), keeper=False)
    b = p.b
    p.do("wait", 2)
    p.do("tend")
    goal = start.ratio / start.behind
    b.usdc["a"] = b.coins["o"] = 0
    if start.bag:
        other = Bank(start.tier, terms)
        Player(other).spot("o", int(goal * FIRST))
        n = int(start.bag * other.coins["o"])
        p.do("buy", "a", cl(b.x, n, b.y - n))
    if start.pair:
        p.spot("o", int(start.pair * FIRST))
        both = " " in start.holds
        for _ in range(4):  # the vault's own money limits them too, and it gets more with every tend
            p.tick(9, 0)
            if "short" in start.holds:
                p.short(min(1, b.max_long / b.max_short) if both else 1, 1.3, 0)
            if "long" in start.holds:
                p.long(min(1, b.max_short / b.max_long) if both else 1, 1.3, 0)
        if both:
            short, long = b.folios["a2"].units, b.folios["a1"].units
            p.cut(max(0, 1 - long / short), 1)
            p.cut(max(0, 1 - short / long), 0)
        moves = True
        while moves and b.price < goal * FIRST * 0.999:
            mark = b.mark
            p.spot("o", int(min(goal * FIRST, mark * (1 + b.step / BPS))))
            moves = p.tick(1.3, 1.1) and b.mark > mark
    p.spot("o", int(goal * FIRST))
    for _ in range(round(start.volume * 2)):
        p.do("buy", "o", b.x // 4)
        p.do("sell", "o", b.y // 4)
        p.spot("o", int(goal * FIRST))
    moves = True
    while moves and abs(b.mark - b.price) * 5_000 > b.mark:
        mark = b.mark
        moves = p.tick(1.3, 1.1) and b.mark != mark
    p.do("tend")
    for wallet, buys in ("p1", True), ("p2", False):
        if ("long" if buys else "short") in start.others:
            p.hold(wallet, buys, 1, start.fat)
    if start.others:  # their trades have moved the curve
        p.spot("o", int(goal * FIRST))
        for _ in range(3):
            p.do("wait", 2)
            p.do("tend")
    if start.behind != 1:
        p.spot("o", int(start.ratio * FIRST))
    p.can("claim_creator", "o")
    p.can("claim_protocol")
    p.price = b.price
    p.keeper = start.keeper
    return p


def play(ready: Player, attack: list, creator: bool = False) -> tuple[int, Player]:
    """The attacker's profit in USDC base units, and the player with all of his instructions."""
    p = Player(ready.b.copy(), ready.steps, ready.keeper, creator)
    p.price, p.low = ready.price, p.b.usdc["a"]
    for name, *numbers in attack:
        if p.b.market != ACTIVE and name != "bury":
            break
        getattr(p, name)(*numbers)
    return p.cash_out(), p


# the search

def shapes(top: float, b: Bank) -> list[list]:
    """The attacks that were found by thinking, each with several heights of the pump."""
    im, found = b.im_bps / BPS, []
    both = [("short", min(1, b.max_long / b.max_short), 1.3, 0), ("long", min(1, b.max_short / b.max_long), 1.3, 0)]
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
    # with a bag
    return found + [[("short", 1, 1, 0), dump], [long, dump], [long, ("go", 1 - im, 2.5, 1, 1, 0), dump],
                    [long, ("go", 0.4, 1, 1, 1, 1), long, stairs]]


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
    if kind == "ticks":
        return int(math.exp(r.uniform(0, math.log(200))))
    return r.randrange({"which": 2, "mine": 4, "place": 6}[kind])


KINDS = {"go": ("goal", "lead", "follow", "keep", "fill"), "long": ("share", "keep", "which"), "short": ("share", "keep", "which"),
         "cut": ("share", "mine"), "rest": ("ticks",), "bury": ("place",), "takes": ("place",), "back": (), "claim": ()}
RANGES = {"keep": (1, 5), "fill": (0, 1.5), "share": (0, 1), "follow": (0, 1)}


def some_move(r: random.Random, top: float) -> tuple:
    name = r.choices([*KINDS], (8, 4, 4, 4, 1, 1, 1, 0.5, 0.3))[0]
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
            if r.random() < 0.25 or kind in ("which", "mine", "place", "ticks"):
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
