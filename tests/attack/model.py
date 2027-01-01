"""One coin of the pad and its market in Core as one object with plain integers: the arithmetic of SPEC 6 and 7 and of Core's
operations, fast enough for a search with millions of steps. test_model.py compares it with the real programs after every step.

    b = Bank(tier=1)
    b.tend(); b.buy("a", SOL); b.slot += 2; b.tend()
    b.deposit("a1", SOL // 10); b.order("a1", True, 10**6)

A person is a letter. The wallets of a person are named by the letter and a number ("a1", "a2"), each with a portfolio in Core.
SOL and coins belong to the person: one owner can send them between his wallets for nothing.

A method is one instruction. It raises Refused with the error of the program. Then the object is no longer good: `attempt` runs an
instruction and takes everything back if it is refused.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from lib.pad import SUPPLY, ConfigTerms  # noqa: E402

SOL = 10**9
FIRST = SOL // 100  # the first money of the buffer, and the least that it should have
SU = 10**4  # coin base units in one size unit
CONTRACT = 10**6  # size units
BPS = 10**4
ZERO = 2**62  # an index at the start
FLAT, LONG, SHORT = 0, 1, 2
ACTIVE, WIND_DOWN, RESOLVED = 0, 1, 2
MIN_MM = 1_000_000
LEAST = 500_000
PATIENCE, PAUSE, PARTS = 2_800_000, 50, 512  # slots until `keep` and until its next part, the largest part of x and y
FREE = 3  # the free part of a sale and what losers may owe, in bps of x: SPEC 6.8 and 6.9
LATE = 15
INSURED = 200  # buffer and fund together have at most im / INSURED bps of x
PACE = 4  # slots for a whole step of the price
COVER = 6  # steps of the price that the buffer pays for
FAR = 4  # steps between the mark and the exit price: further away there is no new position, and `relief` pays for no closing
SHARE = 144  # the square of 12%, in bps: rule 1 of SPEC 6.9
TRADE, CREATOR = 300, 9_700  # Raydium's fees in millionths
COST = 175_596_775  # of a pool on Raydium: its price, the rent of its accounts and the reward for `migrate`


class Refused(Exception):
    @property
    def error(self):
        return self.args[0]


class Raydium:
    """The pool on Raydium. Of what somebody gives 0.03% are for the pool, less 16% of that for Raydium. 0.97% of the SOL of a trade wait
    for the coin."""

    def __init__(self, x: int, y: int, slot: int = 0):
        self.x, self.y, self.owed, self.made = x, y, 0, slot

    def buy(self, amount: int) -> int:
        fee = cl(amount, TRADE + CREATOR, 10**6)
        net = amount - fee
        creator = fee * CREATOR // (TRADE + CREATOR)
        out = net * self.y // (self.x + net)
        self.x += net + stays(fee - creator)
        self.y -= out
        self.owed += creator
        return out

    def sell(self, amount: int) -> int:
        fee = cl(amount, TRADE, 10**6)
        net = amount - fee
        gross = net * self.x // (self.y + net)
        creator = cl(gross, CREATOR, 10**6)
        self.x -= gross
        self.y += net + stays(fee)
        self.owed += creator
        return gross - creator


class Folio:
    """A portfolio in Core with at most one place, in this coin's market."""

    def __init__(self):
        self.capital = self.side = self.units = self.entry = self.unpaid = self.mm = self.im = self.lock = self.bankrupt = 0

    @property
    def money(self) -> int:
        return self.capital + self.lock

    @property
    def taken(self) -> bool:
        return bool(self.units or self.unpaid or self.lock)


def cl(a, b, d):
    """a * b / d, rounded up."""
    return -(-a * b // d)


def stays(fee):
    """What Raydium leaves in the pool of its fee."""
    return fee - fee * 12 // 100 - fee * 4 // 100


def price(x, y):
    return min(10**12, max(1, x * 10**10 // y))


class Bank:
    def __init__(self, tier: int = 1, terms: ConfigTerms = ConfigTerms(), slot: int = 10):
        t, r = terms, terms.tiers[tier]
        self.slot = slot
        self.x, self.y, self.x0, self.y_end = t.x0, t.y0, t.x0, t.y0 - t.sale
        self.lp, self.out, self.stock = t.lp, t.out, t.stock
        self.status = 1
        self.aside = self.ended = 0  # what waits for Raydium, with `out`, and since when
        self.ray = None  # the pool there
        self.net_long = self.net_short = self.longs = self.shorts = self.creator_owed = self.protocol_owed = 0
        self.fee_bps, self.fee_vault_bps, self.fee_creator_bps, self.min_fee = t.fee_bps, t.fee_vault_bps, t.fee_creator_bps, t.min_fee
        self.spread_bps, self.spread_creator_bps, self.spread_protocol_bps = t.spread_bps, t.spread_creator_bps, t.spread_protocol_bps
        self.im_bps, self.mm_bps, self.liq_bps, self.step = r.im, r.mm, r.liq, r.step
        self.max_long, self.max_short = r.max_long, r.max_short
        self.vault = 0  # lamports in sol_vault
        self.fund = FIRST  # fees that may still go into the market's buffer
        self.relief = 0  # fees that may pay for closings beyond Core's band
        # the market. Lists by side: index 1 long, 2 short
        self.market, self.mark, self.last = ACTIVE, 0, slot
        self.k, self.oi, self.raw, self.rem = [0, ZERO, ZERO], [0, 0, 0], [0, 0, 0], [0, 0, 0]
        self.pool = self.owed = self.buffer = self.reward = 0
        self.wind_slot = self.num = self.den = 0
        # people
        self.folios: dict[str, Folio] = {"maker": Folio()}
        self.sol: dict[str, int] = {}
        self.coins: dict[str, int] = {}

    # the state as a whole

    def copy(self) -> Bank:
        new = object.__new__(type(self))
        new.__dict__.update(self.__dict__)
        new.k, new.oi, new.raw, new.rem = self.k[:], self.oi[:], self.raw[:], self.rem[:]
        new.sol, new.coins = self.sol.copy(), self.coins.copy()
        if self.ray:
            new.ray = Raydium.__new__(Raydium)
            new.ray.__dict__.update(self.ray.__dict__)
        new.folios = {}
        for name, folio in self.folios.items():
            new.folios[name] = twin = Folio.__new__(Folio)
            twin.__dict__.update(folio.__dict__)
        return new

    def attempt(self, op: str, *args):
        """Runs an instruction. If it is refused nothing has changed, and the answer is the exception."""
        saved = self.copy()
        try:
            return getattr(self, op)(*args)
        except Refused as refused:
            self.restore(saved)
            return refused

    def restore(self, saved: Bank) -> None:
        """Back to a copy. Who holds one of the portfolios holds the same one afterwards."""
        held = self.folios
        self.__dict__ = saved.copy().__dict__
        for name, folio in self.folios.items():
            held[name].__dict__ = folio.__dict__
            self.folios[name] = held[name]

    def folio(self, wallet: str) -> Folio:
        if wallet not in self.folios:
            self.folios[wallet] = Folio()
        return self.folios[wallet]

    def _pay(self, wallet: str, amount: int) -> None:
        self.sol[wallet[0]] = self.sol.get(wallet[0], 0) + amount

    # what the numbers mean

    def contracts(self, f: Folio) -> int:
        oi, raw = self.oi[f.side], self.raw[f.side]
        return f.units if raw <= oi else f.units * oi // raw

    def result(self, f: Folio) -> int:
        """What the price did since the last settling, rounded against the trader."""
        return f.units * (self.k[f.side] - f.entry) // 10**10 if f.units else 0

    def equity(self, wallet: str) -> int:
        f = self.folios.get(wallet)
        return f.capital + f.lock + f.unpaid + self.result(f) if f else 0

    def _margins(self, f: Folio) -> None:
        if not f.units:
            f.mm = f.im = 0
            return
        oi, raw = self.oi[f.side], self.raw[f.side]
        size, extra = f.units, 0
        if raw > oi:
            size = cl(size, oi, raw)
            extra = cl(size, 1, 2 * CONTRACT)
        worth = cl(size, self.mark, CONTRACT)
        f.mm = max(cl(worth, self.mm_bps, BPS) + extra, MIN_MM)
        f.im = max(cl(worth, self.im_bps, BPS) + extra, MIN_MM)

    @property
    def claim(self) -> int:
        others = self.others
        return self.x * others // (self.y + others)

    @property
    def others(self) -> int:
        """The coins of everybody else. Those that are kept for the two pools are nobody's."""
        return SUPPLY - (self.y - self.y_end) - self.lp - self.out - self.stock

    @property
    def price(self) -> int:
        return price(self.x, self.y)

    def exit_at(self, x: int, y: int) -> int:
        """The price for Core follows this one: the average at which the vault could end all its contracts on the curve."""
        y += (self.net_long - self.net_short) * SU
        return price(x, y) if y > 0 else 10**12

    @property
    def exit(self) -> int:
        return self.exit_at(self.x, self.y)

    def coins_at(self, mark: int) -> int:
        """The coins that the limits of longs and shorts are a share of: those that are kept for the pool, and later those in it, as far
        as its money could buy them at this price."""
        return self.lp or self.y * self.x // max(self.x, self.y * mark // 10**10)

    @property
    def base(self) -> int:
        return self.coins_at(self.mark)

    @property
    def flat(self) -> bool:
        return not (any(self.oi) or any(self.raw))

    def missing(self, back: int = 0) -> int:
        """What the SOL vault lacks of the money that has to stay in it."""
        return max(0, (self.claim if back else self.claim * 3 // 4) + self.creator_owed + self.protocol_owed + self.aside - self.vault)

    @property
    def spare(self) -> int:
        return max(0, self.vault - self.claim * 3 // 4 - self.creator_owed - self.protocol_owed - self.aside)

    def margin(self, p: int, rate: int) -> int:
        """The margin of the larger side of the users, with a little on top."""
        size = max(self.longs, self.shorts)
        return max(MIN_MM, cl(cl(size, p, CONTRACT), rate + 20, BPS)) if size else 0

    def must(self, p: int) -> int:
        """What the vault's portfolio must have at this price (I8)."""
        return self.margin(p, self.im_bps if self.longs and self.shorts else self.mm_bps)

    # the pad: shared steps

    def _sell_coins(self, n: int) -> None:
        n = min(n, self.stock)
        self.x -= self.x * n // (self.y + n)
        self.y += n
        self.stock -= n

    def _buy_coins(self, n: int) -> None:
        self.x += cl(self.x, n, self.y - n)
        self.y -= n
        self.stock += n

    def _buy_back(self, gone: int) -> None:
        """The coins that the vault had sold for so many net shorts, but no more than Core has brought money for."""
        money = gone * self.mark // CONTRACT
        self._buy_coins(min(gone * SU, self.y * money // (self.x + money), max(0, self.y - self.y_end - 1)))

    def _split(self, fee: int) -> None:
        to_creator = fee * self.fee_creator_bps // BPS
        self.fund += fee * self.fee_vault_bps // BPS // 2
        self.relief += fee * self.fee_vault_bps // BPS // 4
        self.creator_owed += to_creator
        self.protocol_owed += fee - fee * self.fee_vault_bps // BPS - to_creator

    def wait(self, slots: int) -> None:
        self.slot += slots

    # the pad: instructions

    def buy(self, who: str, amount: int) -> int:
        if amount <= 0:
            raise Refused(1020)
        x, y = self.x, self.y
        out, used, over = y * amount // (x + amount), amount, False
        if self.status == 1 and out >= y - self.y_end:
            out = y - self.y_end
            used, over = cl(x, out, self.y_end), True
        if out <= 0:
            raise Refused(1020)
        kept = self.kept(self.x + used, self.y - out)
        kept = min(kept, out - 1) if over else kept
        if kept >= out:
            raise Refused(1020)
        fee = max(used * self.fee_bps // BPS, self.min_fee)
        self._split(fee)
        self.x += used
        self.y -= out
        self.stock += kept
        out -= kept
        if over:
            self._end_sale()
        self._pay(who, -used - fee)
        self.vault += used + fee
        self.coins[who[0]] = self.coins.get(who[0], 0) + out
        return out

    def kept(self, x: int, y: int) -> int:
        """The coins that stay with the vault in a purchase that moves the curve to `x`, `y`, because the net shorts cost it more then than
        the mark brings."""
        def exposure(p: int) -> int:
            return cl(self.net_short, max(0, p - self.mark), CONTRACT)

        if not self.net_short:
            return 0
        return cl(max(0, exposure(self.exit_at(x, y)) - max(exposure(self.exit), self.x * FREE // BPS)), y, x)

    def _end_sale(self) -> None:
        """A part of the money waits with its coins for Raydium, and the coin's own pool opens with the others."""
        real = self.x - self.x0
        self.aside = real * self.out // (self.lp + self.out)
        moved = min(self.out, self.aside * self.y // self.x)
        rest = real - self.aside
        kept = min(self.lp, rest * self.y // self.x)
        self.stock += self.out - moved + self.lp - kept
        self.x, self.y, self.out = rest, kept, moved
        self.x0 = self.y_end = self.lp = 0
        self.status, self.ended = 2, self.slot

    def extra(self, gross: int, amount: int) -> int:
        """What a sale pays because the net longs are worth more at the mark than on the curve behind it."""
        def exposure(p: int) -> int:
            return cl(self.net_long, max(0, self.mark - p), CONTRACT)

        if not self.net_long:
            return 0
        after = self.exit_at(self.x - gross, self.y + amount)
        return max(0, exposure(after) - max(exposure(self.exit), self.x * FREE // BPS))

    def sell(self, who: str, amount: int) -> int:
        if amount <= 0:
            raise Refused(1020)
        gross = self.x * amount // (self.y + amount)
        fee, extra = max(gross * self.fee_bps // BPS, self.min_fee), self.extra(gross, amount)
        if gross <= fee + extra:
            raise Refused(1020)
        paid = gross - fee - extra
        if self.vault - self.aside < paid:
            raise Refused(1022)
        if self.coins.get(who[0], 0) < amount:
            raise Refused(1)
        self.x -= gross
        self.y += amount
        self._split(fee)
        self.coins[who[0]] -= amount
        self.vault -= paid
        self._pay(who, paid)
        return paid

    def claim_creator(self, who: str) -> int:
        a = min(self.creator_owed, max(0, self.vault - self.claim * 3 // 4 - self.aside))
        if a <= 0:
            raise Refused(1007)
        self.creator_owed -= a
        self.vault -= a
        self._pay(who, a)
        return a

    def claim_protocol(self) -> int:
        a = min(self.protocol_owed, max(0, self.vault - self.claim * 3 // 4 - self.aside))
        if a <= 0:
            raise Refused(1007)
        self.protocol_owed -= a
        self.vault -= a
        return a

    def migrate(self, cost: int = COST) -> None:
        """Op 14: what waits becomes a pool on Raydium."""
        if not self.aside:
            raise Refused(1014)
        if self.vault < self.aside:
            raise Refused(1022)
        if self.aside <= cost:
            raise Refused(1020)
        self.vault -= self.aside
        self.ray = Raydium(self.aside - cost, self.out, self.slot)
        self.aside = self.out = 0

    def collect(self) -> None:
        """Op 15, behind Raydium's own instruction, which keeps 5% of what the pool there owes to the coin."""
        if not self.ray or not self.ray.owed:
            raise Refused(6014)
        a = self.ray.owed - self.ray.owed * 5 // 100
        self.ray.owed = 0
        self.vault += a
        self.creator_owed += a * self.fee_creator_bps // BPS
        self.protocol_owed += a - a * self.fee_creator_bps // BPS

    def keep(self) -> None:
        """Op 16: Raydium took no pool. A part of what waits goes into the coin's own one, and the next one may follow PAUSE slots later."""
        if not self.aside:
            raise Refused(1014)
        if self.slot < self.ended + PATIENCE:
            raise Refused(1015)
        part = min(self.aside, self.x // PARTS, self.y // PARTS * self.aside // self.out)
        coins = self.out * part // self.aside
        self.x += part
        self.y += coins
        self.aside -= part
        self.out -= coins
        self.ended = self.slot - PATIENCE + PAUSE

    def swap(self, who: str, buys: bool, amount: int) -> int:
        """A trade on Raydium. A buy gives `amount` lamports, a sale as many coins."""
        if not self.ray or amount <= 0 or not buys and self.coins.get(who[0], 0) < amount:
            raise Refused(1)
        if self.slot == self.ray.made:
            raise Refused(6000)  # it opens one second later
        got = self.ray.buy(amount) if buys else self.ray.sell(amount)
        self._pay(who, -amount if buys else got)
        self.coins[who[0]] = self.coins.get(who[0], 0) + (got if buys else -amount)
        return got

    def _target(self, top: int) -> int:
        limit = self.coins_at(top) * max(self.max_long, self.max_short) // 10**8
        size = cl(max(self.longs, self.shorts, limit), top, CONTRACT)
        return cl(size + size // 4, self.im_bps, BPS) + FIRST

    def _want(self, p: int) -> int:
        """What the market's buffer should have."""
        if self.flat:
            return FIRST
        return max(FIRST, min(cl(cl(max(self.oi), p, CONTRACT), COVER * self.step, BPS), self.insured))

    @property
    def insured(self) -> int:
        """The most that the market's buffer and the fund behind it may have."""
        return self.x * self.im_bps // (BPS * INSURED)

    def _maker_equity(self) -> int:
        f = self.folios["maker"]
        lost = max(0, cl(f.units, max(0, f.entry - self.k[f.side]), 10**10) - f.unpaid)
        return max(0, f.capital + f.lock - lost)

    def _allowed(self, mark: int, new: int, held: int, against: int) -> int:
        """Step 5 of tend: the new price, or the old one if it has to wait."""
        if new > mark and cl(self.longs, new, CONTRACT) * self.longs // self.x > self.y * SHARE // (BPS * SU):
            return mark
        gains = self.net_long and new < mark or self.net_short and new > mark
        if gains and min(self.folios["maker"].unpaid, max(0, self.owed - self.pool)) > self.x * LATE // BPS:
            return mark
        need = cl(held, against, CONTRACT) + self.must(new)
        return mark if need > self.must(mark) and self._maker_equity() < need else new

    def tend(self, back: int = 0) -> None:
        maker = self.folios["maker"]
        live = self.market == ACTIVE
        # 1
        taken = maker.taken
        held = self.contracts(maker) if maker.units else 0
        nl, ns = (held, 0) if maker.side == SHORT else (0, held)
        if self.net_long > nl:
            self._sell_coins((self.net_long - nl) * SU)
        still = ns if live else 0  # behind the end of the market net shorts cost the vault nothing any more
        self._buy_back(self.net_short - still)
        self.net_long, self.net_short, self.longs, self.shorts = nl, still, max(0, self.oi[LONG] - ns), max(0, self.oi[SHORT] - nl)
        # 2
        mark = new = self.mark
        moves = live and self.slot > self.last and not back
        if moves:
            new = self.exit
            if not self.flat:
                reach = mark * self.step * min(self.slot - self.last, PACE) // (BPS * PACE)
                new = min(max(new, mark - reach), mark + reach)
        top = max(mark, new)
        went_in = False
        if live:
            # 3
            want = 0 if back and self.flat else self._want(top)
            if self.buffer < want:
                a = min(want + want // 2 - self.buffer, self.spare, self.fund)
                if a >= LEAST:
                    self.vault -= a
                    self.buffer += a
                    self.fund -= a
            # 4
            if not back:
                target, equity = self._target(top), self._maker_equity()
                if max(0, target - equity) > target // 16:
                    a = min(target - equity, self.spare)
                    if a >= LEAST:
                        self.vault -= a
                        maker.capital += a
                        maker.bankrupt = 0
                        went_in = True
        # 5, 6
        if moves:
            against = max(0, new - mark) if nl > 0 else max(0, mark - new)
            self._new_price(self._allowed(mark, new, held, against))
        # 7
        if taken:
            self.refresh("maker")
            if self.market != RESOLVED and maker.units and not self.contracts(maker):
                self.clear("maker")
        # 8
        if not went_in:
            if not live and not maker.taken:
                a = maker.capital
            else:
                target, equity = self._target(self.mark), self._maker_equity()
                above = equity - target if equity > target + target // 2 else 0
                stays = max(maker.im, self.margin(self.mark, self.im_bps))
                a = min(max(self.missing(back), above), maker.capital, max(0, equity - stays))
                if a < LEAST:
                    a = 0
            if a > 0:
                self._withdraw("maker", a)
                self.vault += a
        # 9
        b = 0
        if self.market == RESOLVED or self.flat:
            b = self.buffer if self.market == RESOLVED else min(self.buffer, self.missing(back))
        elif live and not any(self.raw[side] and not self.oi[side] for side in (LONG, SHORT)):
            want = self._want(self.mark)
            b = max(0, self.buffer - want - want // 2)
        if b >= LEAST or self.market == RESOLVED:
            self.vault += b
            self.buffer -= b
            self.fund += b
        self.fund = min(self.fund, max(0, self.insured - self.buffer))
        self.relief = min(self.relief, self.x // 1_000)
        if self.reward > 0:
            self.vault += self.reward
            self.reward = 0

    # Core

    def _new_price(self, new: int) -> None:
        """Op 4. The pad has checked slot and step."""
        move = new - self.mark
        for side, gain in (LONG, move * 10**4), (SHORT, -move * 10**4):
            raw, oi = max(1, self.raw[side]), self.oi[side]
            shared = oi if self.raw[side] > oi else raw
            self.k[side], self.rem[side] = divmod(raw * self.k[side] + min(self.rem[side], raw - 1) + gain * shared, raw)
        self.mark, self.last = new, self.slot

    def _young(self) -> bool:
        return self.mark != 0 and self.slot <= self.last + 1_512_000

    def deposit(self, wallet: str, amount: int) -> None:
        if amount <= 0:
            raise Refused(103)
        f = self.folio(wallet)
        f.capital += amount
        f.bankrupt = 0
        self._pay(wallet, -amount)

    def _book(self, f: Folio) -> int:
        """Settles a place against its own lock. Returns the debt."""
        total = f.unpaid + self.result(f)
        gain, loss = max(0, total), max(0, -total)
        paid = min(loss, f.lock)
        self.owed += gain - f.unpaid
        self.pool += paid
        f.unpaid, f.lock = gain, f.lock - paid
        if f.units:
            f.entry = self.k[f.side]
        return loss - paid

    def _payable(self, gain: int) -> int:
        """What a refresh pays of a booked gain."""
        if self.market != ACTIVE:
            return 0
        return gain if self.owed <= self.pool else max(0, self.pool - (self.owed - gain))

    def _settle(self, f: Folio) -> tuple[int, int]:
        """The part that ops 10 and 12 share. Returns all free money and the debt."""
        debt = self._book(f)
        self._margins(f)
        paid = self._payable(f.unpaid)
        self.pool -= paid
        self.owed -= paid
        f.unpaid -= paid
        keep = min(f.lock, f.mm)
        free = f.capital + f.lock - keep + paid
        f.lock = keep
        return free, debt

    def refresh(self, wallet: str) -> None:
        """Op 10."""
        f = self.folios[wallet]
        if not f.taken:
            return
        free, debt = self._settle(f)
        if free < debt:
            raise Refused(107)
        self.pool += debt
        more = min(free - debt, f.mm - f.lock)
        f.lock += more
        f.capital = free - debt - more

    def _withdraw(self, wallet: str, amount: int) -> None:
        f = self.folios[wallet]
        if amount <= 0:
            raise Refused(103)
        if f.units:
            if f.entry != self.k[f.side] or (self.market == ACTIVE and not self._young()):
                raise Refused(122)
            mm, im = f.mm, f.im
            self._margins(f)
            if (mm, im) != (f.mm, f.im):
                raise Refused(122)
            if f.lock < f.mm:
                raise Refused(107)
        if amount > f.capital:
            raise Refused(108)
        if f.capital + f.lock - amount < f.im:
            raise Refused(107)
        f.capital -= amount
        f.bankrupt = 0

    def withdraw(self, wallet: str, amount: int) -> None:
        """Op 7. It wants a refresh in front of it."""
        self._withdraw(wallet, amount)
        self._pay(wallet, amount)

    def liquidate(self, wallet: str) -> None:
        """Op 12."""
        f = self.folios[wallet]
        if not f.taken:
            if f.capital:
                raise Refused(116)
            return
        free, debt = self._settle(f)
        if free > debt:
            raise Refused(116)
        self.pool += free
        debt -= free
        f.capital = 0
        if debt or self._thin(f):
            self._close(f, debt)

    def _thin(self, f: Folio) -> bool:
        """The lock is less than the takeover fee and than one step of the price."""
        if not f.units or f.unpaid or self.market != ACTIVE or not self._young():
            return False
        oi, raw = self.oi[f.side], self.raw[f.side]
        size = cl(f.units, oi, raw) if raw > oi else f.units
        return f.lock == 0 or f.lock < size * self.mark // CONTRACT * min(self.liq_bps, self.step) // BPS

    def _close(self, f: Folio, debt: int) -> None:
        """The buffer pays the debt, and the other side loses as many contracts."""
        if self.market != WIND_DOWN and not self._young():
            raise Refused(106)
        buffer = self.buffer + f.lock
        paid = min(debt, buffer)
        buffer -= paid
        active = self.market == ACTIVE and buffer > 0
        if not debt and not active:
            return
        side, other = f.side, 3 - f.side
        left, units = self.oi[side] - self.contracts(f), self.raw[side] - f.units
        if active and left * 1000 < max(units, self.raw[other]):
            left = 0
        self.buffer = buffer
        self.pool += paid
        self.oi[side], self.raw[side] = left, units
        if active:
            self.oi[other] = left
        elif self.market == ACTIVE:
            self.market, self.wind_slot = WIND_DOWN, self.slot
        f.side = f.units = f.entry = f.unpaid = f.mm = f.im = f.lock = 0
        f.bankrupt = 1

    def clear(self, wallet: str) -> None:
        """Op 13."""
        f = self.folios[wallet]
        if self.market == RESOLVED:
            raise Refused(101)
        if not f.taken:
            raise Refused(125)
        if not f.units:
            raise Refused(121)
        held = self.contracts(f)
        if f.entry != self.k[f.side]:
            raise Refused(122)
        if self.market != WIND_DOWN and held:
            raise Refused(118)
        self.oi[f.side] -= held
        self.raw[f.side] -= f.units
        f.capital += f.lock
        f.side = f.units = f.mm = f.im = f.lock = 0

    def _up_to_date(self, f: Folio) -> None:
        if f.taken:
            mm, im = f.mm, f.im
            self._margins(f)
            if (f.units and f.entry != self.k[f.side]) or (mm, im) != (f.mm, f.im) or f.lock > f.mm or (f.lock < f.mm and f.capital):
                raise Refused("InvalidAccountData")

    def _credit(self, gain: int) -> int:
        """What an unpaid gain counts towards the initial margin."""
        if self.market != ACTIVE or not self.owed:
            return 0
        return gain * min(self.pool, self.owed) // self.owed

    def _moved(self, side: int, had: int, held: int, removes: int, adds: int) -> tuple[int, int]:
        """One trader with `had` units, worth `held` contracts, takes contracts off a side, the other adds some."""
        oi, raw = self.oi[side], self.raw[side]
        if raw != oi and not oi and (adds or removes != held):
            raise Refused("ArithmeticOverflow")
        added = adds if not adds or raw == oi else adds * raw // oi
        taken = had if removes == held else cl(removes, raw, oi)
        self.oi[side], self.raw[side] = oi - removes + adds, raw - taken + added
        return taken, added

    def _fill(self, a: Folio, b: Folio, q: int, p: int, fee: int = 0) -> None:
        """`a` buys `q` from `b` at `p`: losses and gains are booked, sides and margins move, and both are checked. `fee` goes from
        the lock of the one who closes in a takeover to the other, and is taken off before."""
        mark = self.mark
        short = self.contracts(a) if a.units and a.side == SHORT else 0
        long = self.contracts(b) if b.units and b.side == LONG else 0
        closes = min(q, short, long)
        over = min(q - closes, max(short, long) - closes)
        opens = q - closes - over
        to_a, to_b = (over, 0) if closes < long else (0, over)
        gap = abs(p - mark)
        near = gap <= mark * (self.im_bps - self.mm_bps) // BPS
        if closes != q and not near:
            raise Refused(130)
        if opens and self.market != ACTIVE:
            raise Refused(101)

        locks = a.lock, b.lock
        debts = [self._book(a), 0]
        self.pool += debts[0]
        debts[1] = self._book(b)
        self.pool += debts[1]
        money = [a.lock, b.lock]
        if self.market == ACTIVE and self.owed <= self.pool:
            paid = a.unpaid + b.unpaid
            money = [a.lock + a.unpaid, b.lock + b.unpaid]
            self.pool -= paid
            self.owed -= paid
            a.unpaid = b.unpaid = 0

        sold, bought = self._moved(LONG, b.units if b.side == LONG else 0, long, closes + to_a, opens + to_a)
        covered, shorted = self._moved(SHORT, a.units if a.side == SHORT else 0, short, closes + to_b, opens + to_b)
        if opens and max(self.oi) > 10**10:
            raise Refused(114)
        units_a = (a.units if a.side == LONG else -a.units) + bought + covered
        units_b = (b.units if b.side == LONG else -b.units) - sold - shorted
        difference = cl(q, gap, CONTRACT)
        pays = (difference, 0) if p >= mark else (0, difference)
        needs = opens + to_a > 0 or not near and pays[0] > pays[1], opens + to_b > 0 or not near and pays[1] > pays[0]
        for i, (f, units) in enumerate(((a, units_a), (b, units_b))):
            f.side = LONG if units > 0 else SHORT if units < 0 else FLAT
            f.units = abs(units)
            f.entry = self.k[f.side]
            self._margins(f)
            f.lock = min(locks[i], money[i], f.mm)
            if f.capital < debts[i]:
                raise Refused(107)
            free = f.capital - debts[i] + money[i] - f.lock + pays[1 - i]
            if free < pays[i]:
                raise Refused(108)
            free -= pays[i]
            more = min(f.mm - f.lock, free)
            f.lock += more
            f.capital = free - more
            if needs[i] or pays[1 - i] < pays[i]:
                if self.market == ACTIVE and not self._young():
                    raise Refused(106)
                if f.lock != f.mm:
                    raise Refused(107)
            if needs[i] and f.im - f.money > self._credit(f.unpaid):
                raise Refused(107)

    def quote(self, buys: bool, asked: int, reduce: bool = False) -> tuple[int, int, int]:
        """SPEC 7 without its writes: the quantity, the coins that move, the fair price."""
        if self.market != ACTIVE or not self._young():
            raise Refused(1033)
        maker = self.folios["maker"]
        held = self.contracts(maker) if maker.units else 0
        side = SHORT if self.net_long else LONG if self.net_short else FLAT
        if (maker.side, held) != (side, self.net_long + self.net_short):  # also a place with units and no contract is refused
            raise Refused(1034)
        means = 0 if maker.money < MIN_MM else min(maker.money * BPS // (self.im_bps + 20), 10**13) * CONTRACT // self.mark
        other = self.shorts if buys else self.longs
        if means < other or self.y * (self.im_bps - self.mm_bps) * 3 // (4 * BPS * SU) < other:
            means = 0  # the vault could not carry the other side alone, or nobody could close behind it
        q = asked
        if buys:
            left = max(0, self.y - self.y_end - 1)
            if not reduce:
                q = min(q, max(0, min(self.base * self.max_long // 10**8, means) - self.longs), left // SU)
            if q <= 0:
                raise Refused(1035)
            if not reduce and self._far(buys):
                raise Refused(1036)
            n = min(q * SU, left)
            average = cl(self.x, 10**10, self.y - n)
            fair = max(average, cl(average, self.mark, self.exit), cl(self.mark, BPS - self.im_bps + self.mm_bps, BPS))
            return q, n, self._bounded(q, fair, self.mark - fair, buys, reduce)
        if not reduce:
            by_stock = max(0, self.stock - self.longs * SU) // 20_000 + self.shorts // 2
            q = min(q, max(0, min(self.base * self.max_short // 10**8, means, by_stock) - self.shorts))
        if q <= 0:
            raise Refused(1035)
        if not reduce and self._far(buys):
            raise Refused(1036)
        n = min(q * SU, self.stock)
        average = self.x * 10**10 // (self.y + n)
        fair = min(average, average * self.mark // self.exit, self.mark * (BPS + self.im_bps - self.mm_bps) // BPS)
        return q, n, self._bounded(q, fair, fair - self.mark, buys, reduce)

    def _far(self, buys: bool) -> bool:
        """The mark is more than four steps above the exit price, or for a sell more than four steps below it."""
        above, below = (self.mark, self.exit) if buys else (self.exit, self.mark)
        return above > below * (BPS + FAR * self.step) // BPS

    def _bounded(self, q: int, fair: int, better: int, buys: bool, reduce: bool) -> int:
        """`fair`, or the mark if that is better for the trader than the mark and the vault could not pay it and keep I8."""
        if better <= 0:
            return fair
        longs, shorts = self.longs, self.shorts
        if buys:
            longs, shorts = (longs, max(0, shorts - q)) if reduce else (longs + q, shorts)
        else:
            longs, shorts = (max(0, longs - q), shorts) if reduce else (longs, shorts + q)
        size, rate = max(longs, shorts), self.im_bps if longs and shorts else self.mm_bps
        must = max(MIN_MM, cl(cl(size, self.mark, CONTRACT), rate + 20, BPS)) if size else 0
        return self.mark if cl(q, better, CONTRACT) > max(0, self.folios["maker"].money - must) else fair

    def order(self, wallet: str, buys: bool, asked: int, reduce: bool = False) -> tuple[int, int]:
        """Core op 23 against the vault at any price."""
        taker, maker = self.folio(wallet), self.folios["maker"]
        self._up_to_date(maker)
        q, n, fair = self.quote(buys, asked, reduce)
        edge, near = self.mark * (self.im_bps - self.mm_bps) // BPS, reduce and not self._far(not buys)
        if buys:
            p = cl(fair, BPS + self.spread_bps, BPS)
            if near and self.mark + edge < p and cl(q, max(0, fair - self.mark - edge), CONTRACT) <= self.relief:
                p = self.mark + edge
            self._buy_coins(n)
            self.longs, self.shorts = (self.longs, max(0, self.shorts - q)) if reduce else (self.longs + q, self.shorts)
            c = min(q, self.net_short)
            self.net_short, self.net_long = self.net_short - c, self.net_long + q - c
        else:
            p = fair * (BPS - self.spread_bps) // BPS
            if p <= 0:
                raise Refused(1035)
            if near and p < self.mark - edge and cl(q, max(0, self.mark - edge - fair), CONTRACT) <= self.relief:
                p = self.mark - edge
            self._sell_coins(n)
            self.longs, self.shorts = (max(0, self.longs - q), self.shorts) if reduce else (self.longs, self.shorts + q)
            c = min(q, self.net_long)
            self.net_long, self.net_short = self.net_long - c, self.net_short + q - c
        better = p - fair if buys else fair - p
        earned = q * max(0, better) // CONTRACT
        self.relief -= cl(q, max(0, -better), CONTRACT)
        to_creator, to_protocol = earned * self.spread_creator_bps // BPS, earned * self.spread_protocol_bps // BPS
        self.creator_owed += to_creator
        self.protocol_owed += to_protocol
        self.fund += (earned - to_creator - to_protocol) // 2
        self.relief += (earned - to_creator - to_protocol) // 4
        if reduce and q > (self.contracts(taker) if taker.units and taker.side == (SHORT if buys else LONG) else 0):
            raise Refused("InvalidArgument")
        if buys:
            self._fill(taker, maker, q, p)
        else:
            self._fill(maker, taker, q, p)
        return q, p

    def takeable(self, f: Folio) -> tuple[int, int]:
        """Core op 15: the smallest piece, and the piece that fills the lock."""
        cut = self.raw[f.side] > self.oi[f.side]
        rounding = 6 + (2 * (self.mark // CONTRACT) if cut else 0)
        net = self.mm_bps - self.liq_bps

        def part(money, bps):
            return cl(cl(money, BPS, bps), CONTRACT, self.mark)

        held = self.contracts(f)
        smallest = max(1, part(MIN_MM, self.mm_bps), part(rounding, net))
        enough = max(smallest, part(rounding + f.mm - f.lock, net))
        return smallest, held if held - enough <= smallest else enough

    def takeover(self, loser: str, taker: str, asked: int = 2**64 - 1) -> int:
        """Op 15 for positions in one market. Returns the contracts that changed hands."""
        x, y = self.folios[loser], self.folio(taker)
        self._up_to_date(y)
        self._up_to_date(x)
        if x.unpaid and self._payable(x.unpaid) or y.unpaid and self._payable(y.unpaid):
            raise Refused("InvalidAccountData")
        if self.market != ACTIVE:
            raise Refused("InvalidAccountData")
        if not self._young():
            raise Refused(106)
        if not (x.lock < x.mm and (x.money + x.unpaid < x.mm or x.capital + x.lock + x.unpaid < x.mm * 3 // 5)):
            raise Refused(116)
        held = self.contracts(x)
        if not held or y.units and y.side != x.side:
            raise Refused(103)
        smallest, needed = self.takeable(x)
        q = min(asked, needed)
        if not (q == needed or smallest <= q and smallest <= (held - q) // 2):
            raise Refused(103)
        gone = x.units if q == held else cl(q, self.raw[x.side], self.oi[x.side])
        fee = min(q * self.mark // CONTRACT * self.liq_bps // BPS, x.lock * gone // x.units)
        x.lock -= fee
        y.capital += fee
        if x.side == LONG:
            self._fill(y, x, q, self.mark)
        else:
            self._fill(x, y, q, self.mark)
        if y.lock != y.mm or y.im - y.money > self._credit(y.unpaid):
            raise Refused(107)
        return q

    def resolve(self) -> None:
        """Op 16."""
        if self.market != WIND_DOWN:
            raise Refused(101)
        if any(self.oi) or any(self.raw):
            raise Refused(119)
        if self.slot <= self.wind_slot:
            raise Refused(101)
        self.market, self.num, self.den = RESOLVED, min(self.pool, self.owed), self.owed
        self._hand_on()

    def _hand_on(self) -> None:
        """The buffer has a key, so it stays where it is."""
        if not self.owed:
            self.reward += self.pool
            self.pool = 0

    def claim_resolved(self, wallet: str) -> None:
        """Op 17."""
        f = self.folios[wallet]
        if self.market != RESOLVED:
            raise Refused(101)
        if not f.unpaid:
            raise Refused(119)
        pays = f.unpaid * self.num // self.den
        self.pool -= pays
        self.owed -= f.unpaid
        f.capital += pays
        f.unpaid = 0
        self._hand_on()

    def reopen(self) -> None:
        """Op 26, then the pad's op 5: a new market after the old one has ended."""
        if self.market != RESOLVED:
            raise Refused(101)
        if self.owed or self.pool or self.buffer or self.reward:
            raise Refused(119)
        self._sell_coins(self.net_long * SU)
        self._buy_back(self.net_short)
        self.net_long = self.net_short = self.longs = self.shorts = 0
        self.market, self.mark, self.last = ACTIVE, 0, self.slot
        self.k, self.rem = [0, ZERO, ZERO], [0, 0, 0]
        self.wind_slot = self.num = self.den = 0
