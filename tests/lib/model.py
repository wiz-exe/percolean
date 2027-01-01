"""An exact integer model of the pad program, written from SPEC.md, and of Percolator Core as far as the pad meets it.

    b = Bank(ConfigTerms())
    b.sol["ann"] = 10 * 10**9
    b.new_mint("ann", "cat")
    b.launch("ann", "cat", tier=1)
    b.open("cat", "ann")
    b.slot += 1
    out = b.run(lambda: b.buy("cat", "ann", "ann's cats", 10**9), lambda: b.tend("cat"))
    out.error, out.at, out.events, out.calls

`sol` has the lamports of the wallets, `tokens` what each token account holds: coins, and wrapped SOL.

A method is one instruction and has the name that it has in `Pad` or `Core`. It changes the state, or raises `Refused` with the
error of the program. `run` is a transaction: all of its steps, or none.

The state is kept in the records that pad.py and core.py decode from account data. So a model and a chain are compared with ==,
every field of them. Accounts can have any names; with `seat` = the addresses of SPEC 5.1 they have the real ones.

`look` is a `run` that changes nothing: it tells what a transaction would do. `seen` counts for every condition of SPEC 6.5 to 6.15
and 7 how often it was true and how often not.

The model was complete before its author read the program. Where SPEC is silent or says two things, it follows the program now:
`price_of`, `Bank.quote`, and `fits(q * SU)` in `_buys` and `_sells`.

Not in the model: wrong accounts and signers, and what no market of the pad has: trading fees, funding, lent cross-margin buffer. Of a pool
on Raydium it knows only what the move puts into it.
"""
from __future__ import annotations

from collections import Counter
from contextlib import contextmanager
from dataclasses import astuple, replace
from types import SimpleNamespace
from typing import Callable, Hashable, Iterator, Mapping, NamedTuple, Sequence

from .core import (ANSWER_MAGIC, BPS, CONTRACT, INDEX_SCALE, MAX_NOTIONAL, MAX_OI, MAX_PRICE, MAX_STALENESS, NOBODY, ZERO,
                   Ask, Market, Order, Portfolio, Position, Side, SideOf, Status, after_price, contracts, margin_of, markets_of,
                   result, takeable, takeover_fee, value)
from .core import Err as CoreErr
from .core import Op as CoreOp
from .pad import FIRST_MONEY, LEAST_MARGIN, LEAST_MOVE, PART, PATIENCE, PAUSE, POOL_BYTES, SUPPLY, Coin, ConfigTerms, Err, Event
from .tokens import rent

SU = 10**4  # coin base units in one size unit
U64 = 2**64 - 1
OVERFLOW = "ArithmeticOverflow"
POOR = "InsufficientFundsForRent"  # of the whole transaction: it leaves less in a wallet than an account must have, but not nothing
Key = Hashable


class Refused(Exception):
    """The number of a Custom error, or the name of another one."""

    def __init__(self, error: int | str):
        self.error = int(error) if isinstance(error, int) else error


def need(condition: object, error: int | str) -> None:
    if not condition:
        raise Refused(error)


# arithmetic (SPEC 2)


def fits(n: int) -> int:
    need(0 <= n <= U64, OVERFLOW)
    return n


def fl(a: int, b: int, d: int) -> int:
    return fits(a * b // d)


def cl(a: int, b: int, d: int) -> int:
    return fits(-(-a * b // d))


def under(a: int, b: int) -> int:
    """a -. b"""
    return max(0, a - b)


# Core (percolator-lean 180dce3e, Percolator/Core/Impl)


class Outcome(NamedTuple):
    at: int | None  # which step was refused
    error: int | str | None
    events: list[tuple[int, ...]]  # the log lines of five numbers, ours and Core's
    calls: list[tuple[int, int | None]]  # every run of Core: the op, and the amount or price in its data


_OI = {Side.LONG: "oiLong", Side.SHORT: "oiShort"}
_UNITS = {Side.LONG: "rawBasisLong", Side.SHORT: "rawBasisShort"}


class Tally(NamedTuple):
    """What a fill does to the free money of one trader."""

    debt: int
    freed: int
    gets: int
    pays: int
    opens: bool  # it needs the initial margin


def _is_open(p: Position | None) -> bool:
    return p is not None and p.side != Side.FLAT


def _book(p: Position, m: Market) -> tuple[Position, Market, int]:
    """The result since the last settling. A loss uses up the unpaid gain, then the lock. The rest of it is a debt."""
    total = p.posPnl + result(p, m)
    gain, loss = max(0, total), max(0, -total)
    paid = min(loss, p.lockedMm)
    m = replace(m, totalPosPnl=m.totalPosPnl + gain - p.posPnl, realizedPool=m.realizedPool + paid)
    index = m.side(p.side).index if _is_open(p) else p.entryK
    return replace(p, entryK=index, posPnl=gain, lockedMm=p.lockedMm - paid), m, loss - paid


def _payable(m: Market, gain: int) -> int:
    """What a refresh pays of a booked gain."""
    if m.status != Status.ACTIVE:
        return 0
    return gain if m.totalPosPnl <= m.realizedPool else under(m.realizedPool, m.totalPosPnl - gain)


def _credit(m: Market, gain: int) -> int:
    """What an unpaid gain counts towards initial margins."""
    if m.status != Status.ACTIVE or not m.totalPosPnl:
        return 0
    return gain * min(m.realizedPool, m.totalPosPnl) // m.totalPosPnl


def _moved(side: SideOf, had: int, held: int, removes: int, adds: int) -> tuple[SideOf, int, int]:
    """One trader with `had` units, worth `held` contracts, takes contracts off a side, the other adds some. Returns the side and
    the units of both."""
    if side.units != side.contracts and (adds or removes != held):
        need(side.contracts, OVERFLOW)
    added = adds if not adds or side.units == side.contracts else adds * side.units // side.contracts
    taken = had if removes == held else -(-removes * side.units // side.contracts)
    units = side.units - taken + added
    need(units <= 10**16, CoreErr.OI_LIMIT_EXCEEDED)
    return SideOf(side.contracts - removes + adds, units, side.index), taken, added


def _stored(folio: Portfolio, capital: int, positions: Sequence[Position], **other) -> Portfolio:
    """The portfolio with this free money and these positions. A place with nothing in it is free again."""
    kept = tuple(sorted((p for p in positions if p.rawBasis or p.posPnl or p.lockedMm), key=lambda p: p.place))
    return replace(folio, capital=capital, positions=kept, totalLockedMm=sum(p.lockedMm for p in kept),
                   totalMm=sum(p.cachedMm for p in kept), totalIm=sum(p.cachedIm for p in kept), **other)


class CoreModel:
    """The slot, the money, transactions, and the operations of our build of Core. The right markets are always passed."""

    def __init__(self, core_vault: Key) -> None:
        self.core_vault = core_vault
        self.slot = 0
        self.sol: Counter = Counter()  # the lamports of each wallet
        self.tokens: Counter = Counter()  # what each token account holds, wrapped SOL and coins
        self.loose: Counter = Counter()  # lamports that came into an account for wrapped SOL and do not count yet
        self.rents = 0  # the lamports that new accounts took from the wallets
        self.next_market = 1
        self.markets: dict[Key, Market] = {}
        self.folios: dict[Key, Portfolio] = {}
        self.events: list = []
        self.calls: list = []
        self.seen: Counter = Counter()  # by the name of a condition and its result

    # transactions

    def _copy(self) -> dict:
        """The state. What was seen is not a part of it."""
        return {k: v.copy() if isinstance(v, dict) else v for k, v in vars(self).items() if k != "seen"}

    def look(self, *steps: Callable[[], None]) -> Outcome:
        saved, seen, self.seen = self._copy(), self.seen, Counter()
        outcome = self.run(*steps)
        vars(self).update(saved, seen=seen)
        return outcome

    def run(self, *steps: Callable[[], None]) -> Outcome:
        saved = self._copy()
        self.events, self.calls = [], []
        for at, step in enumerate(steps):
            try:
                step()
            except Refused as refused:
                vars(self).update(saved)
                return Outcome(at, refused.error, [], [])
        if any(0 < left < rent(0) and not left <= saved["sol"][wallet] < rent(0) for wallet, left in self.sol.items()):
            vars(self).update(saved)
            return Outcome(None, POOR, [], [])
        return Outcome(None, None, self.events, self.calls)

    def _log(self, *numbers: int) -> None:
        self.events.append((*map(int, numbers), *[0] * (5 - len(numbers))))

    def _pay(self, source: Key, to: Key, amount: int) -> None:
        """TransferChecked."""
        need(self.tokens[source] >= amount, 1)  # the Token program's "insufficient funds"
        self.tokens[source] -= amount
        self.tokens[to] = fits(self.tokens[to] + amount)

    def _spend(self, wallet: Key, lamports: int) -> None:
        need(self.sol[wallet] >= lamports, 1)  # the System program's "the result is negative"
        self.sol[wallet] -= lamports

    def send(self, wallet: Key, to: Key, lamports: int) -> None:
        """System's Transfer into an account for wrapped SOL."""
        self._spend(wallet, lamports)
        self.loose[to] += lamports

    def sync(self, account: Key) -> None:
        """SyncNative."""
        self.tokens[account] = fits(self.tokens[account] + self.loose.pop(account, 0))

    def _unwrap(self, source: Key, wallet: Key, amount: int) -> None:
        """UnwrapLamports."""
        need(self.tokens[source] >= amount, 1)
        self.tokens[source] -= amount
        self.sol[wallet] += amount

    def _make(self, payer: Key, *sizes: int) -> None:
        """New accounts of so many bytes."""
        for size in sizes:
            self._spend(payer, rent(size))
            self.rents += rent(size)

    def make_tokens(self, payer: Key, account: Key) -> None:
        """CreateIdempotent: a token account at an address that everybody can compute."""
        if account not in self.tokens:
            self._make(payer, 165)
            self.tokens[account] = 0

    def _if(self, condition: object, what: str) -> bool:
        self.seen[what, bool(condition)] += 1
        return bool(condition)

    def _need(self, condition: object, error: int, what: str) -> None:
        need(self._if(condition, what), error)

    def _ran(self, op: CoreOp, number: int | None = None, *log: int) -> None:
        self.calls.append((int(op), number))
        if log:
            self._log(op, *log)

    def _init_portfolio(self, folio: Key, dex: Key, owner: Key) -> None:
        self._ran(CoreOp.INIT_PORTFOLIO, None, self.slot)
        self.folios[folio] = Portfolio(positions=(), bankrupt=0, dex=dex, owner=owner, matcherCtx=NOBODY, capital=0,
                                       totalLockedMm=0, totalMm=0, totalIm=0)

    # money

    def deposit(self, folio: Key, source: Key, amount: int) -> None:
        need(amount > 0, CoreErr.INVALID_PARAMS)
        self._ran(CoreOp.DEPOSIT_COLLATERAL, amount, amount)
        self.folios[folio] = replace(self.folios[folio], capital=fits(self.folios[folio].capital + amount), bankrupt=0)
        self._pay(source, self.core_vault, amount)

    def _deposit_pot(self, op: CoreOp, pot: str, market: Key, source: Key, amount: int) -> None:
        m = self.markets[market]
        need(m.status != Status.RESOLVED, CoreErr.INVALID_STATUS)
        need(amount > 0, CoreErr.INVALID_PARAMS)
        self._ran(op, amount, amount)
        self.markets[market] = replace(m, **{pot: fits(getattr(m, pot) + amount)})
        self._pay(source, self.core_vault, amount)

    def deposit_bankruptcy_buffer(self, market: Key, source: Key, amount: int) -> None:
        self._deposit_pot(CoreOp.DEPOSIT_BANKRUPTCY_BUFFER, "bankruptcyBuffer", market, source, amount)

    def withdraw_bankruptcy_buffer(self, market: Key, to: Key, amount: int) -> None:
        """Op 25. `minBankruptcyBufferBps` is 0, so nothing has to stay but for positions that nobody has cleared yet."""
        m = self.markets[market]
        need(amount > 0, CoreErr.INVALID_PARAMS)
        cleared = (m.oiLong or not m.rawBasisLong) and (m.oiShort or not m.rawBasisShort)
        need(amount <= m.bankruptcyBuffer and cleared, CoreErr.INSUFFICIENT_FUNDS)
        self._ran(CoreOp.WITHDRAW_BANKRUPTCY_BUFFER, amount, amount)
        self.markets[market] = replace(m, bankruptcyBuffer=m.bankruptcyBuffer - amount)
        self._pay(self.core_vault, to, amount)

    def deposit_cross_margin_buffer(self, market: Key, source: Key, amount: int) -> None:
        self._deposit_pot(CoreOp.DEPOSIT_CROSS_MARGIN_BUFFER, "crossMarginBuffer", market, source, amount)

    def withdraw(self, folio: Key, to: Key, amount: int) -> None:
        p = self.folios[folio]
        need(amount > 0, CoreErr.INVALID_PARAMS)
        for q in filter(_is_open, p.positions):
            m = self.markets[q.market]
            need(q.entryK == m.side(q.side).index, CoreErr.STALE_PORTFOLIO_LEG)
            need(m.status != Status.ACTIVE or m.is_young(self.slot), CoreErr.STALE_PORTFOLIO_LEG)
            need((q.cachedMm, q.cachedIm) == (margin_of(q, m, m.mmBps), margin_of(q, m, m.imBps)), CoreErr.STALE_PORTFOLIO_LEG)
            need(q.lockedMm >= q.cachedMm, CoreErr.INSUFFICIENT_MARGIN)
        need(amount <= p.capital, CoreErr.INSUFFICIENT_FUNDS)
        need(p.money - amount >= p.totalIm, CoreErr.INSUFFICIENT_MARGIN)
        self._ran(CoreOp.WITHDRAW_COLLATERAL, amount, amount)
        self.folios[folio] = replace(p, capital=p.capital - amount, bankrupt=0)
        self._pay(self.core_vault, to, amount)

    def claim_reward(self, market: Key, to: Key) -> None:
        """With amount 0: everything."""
        m = self.markets[market]
        need(m.rewardAccrued > 0, CoreErr.INVALID_PARAMS)
        self._ran(CoreOp.CLAIM_REWARD, 0, m.rewardAccrued)
        self.markets[market] = replace(m, rewardAccrued=0)
        self._pay(self.core_vault, to, m.rewardAccrued)

    # prices

    def update_oracle(self, market: Key, price: int) -> None:
        m = self.markets[market]
        need(m.status == Status.ACTIVE, CoreErr.INVALID_STATUS)
        need(self.slot > m.lastOracleSlot, CoreErr.ORACLE_SAME_SLOT)
        need(1 <= price <= MAX_PRICE, CoreErr.INVALID_PARAMS)
        need(m.is_empty or abs(price - m.markPrice) <= m.step(self.slot), CoreErr.ORACLE_CLAMP)
        need(value(max(m.oiLong, m.oiShort), price) <= MAX_NOTIONAL, CoreErr.OI_LIMIT_EXCEEDED)
        self._ran(CoreOp.UPDATE_ORACLE, price, self.slot, price)
        self.markets[market] = after_price(m, price, self.slot)

    # refresh and liquidation

    def _settle(self, folio: Key) -> tuple[int, list[tuple[Position, int]]]:
        """Every position is settled against its own lock. Returns all free money, and the positions with their debts, older markets
        first."""
        free, settled = self.folios[folio].capital, []
        for p in sorted(self.folios[folio].positions, key=lambda p: p.marketId):
            p, m, debt = _book(p, self.markets[p.market])
            mm, paid = margin_of(p, m, m.mmBps), _payable(m, p.posPnl)
            free += under(p.lockedMm, mm) + paid
            self.markets[p.market] = replace(m, totalPosPnl=m.totalPosPnl - paid, realizedPool=m.realizedPool - paid)
            p = replace(p, posPnl=p.posPnl - paid, lockedMm=min(p.lockedMm, mm), cachedMm=mm, cachedIm=margin_of(p, m, m.imBps))
            settled.append((p, debt))
        return free, settled

    def _collect(self, market: Key, money: int) -> None:
        self.markets[market] = replace(self.markets[market], realizedPool=self.markets[market].realizedPool + money)

    def refresh(self, folio: Key) -> None:
        self._ran(CoreOp.REFRESH)
        free, settled = self._settle(folio)
        spare = free - sum(debt for _, debt in settled)
        self._need(spare >= 0, CoreErr.INSUFFICIENT_MARGIN, "Core 10: the portfolio can pay its losses")
        filled = []
        for p, debt in settled:
            self._collect(p.market, debt)
            more = min(spare, p.cachedMm - p.lockedMm)
            spare -= more
            filled.append(replace(p, lockedMm=p.lockedMm + more))
        self.folios[folio] = _stored(self.folios[folio], spare, filled)

    def liquidate(self, folio: Key) -> None:
        self._ran(CoreOp.LIQUIDATE)
        free, settled = self._settle(folio)
        self._need(free <= sum(debt for _, debt in settled), CoreErr.POSITION_HEALTHY, "Core 12: the portfolio is broke")
        kept = []
        for p, debt in settled:
            paid = min(free, debt)
            free -= paid
            self._collect(p.market, paid)
            if not (debt > paid or self._is_thin(p)) or not self._close(p, debt - paid):
                kept.append(p)
        bankrupt = 1 if len(kept) < len(settled) else self.folios[folio].bankrupt
        self.folios[folio] = _stored(self.folios[folio], 0, kept, bankrupt=bankrupt)

    def _is_thin(self, p: Position) -> bool:
        """The lock is less than the takeover fee and than one step of the price."""
        m = self.markets[p.market]
        if not _is_open(p) or p.posPnl or m.status != Status.ACTIVE or not m.is_young(self.slot):
            return False
        side = m.side(p.side)
        size = -(-p.rawBasis * side.contracts // side.units) if side.is_cut else p.rawBasis
        return p.lockedMm == 0 or p.lockedMm < size * m.markPrice // CONTRACT * min(m.liqFeeBps, m.maxMoveBps) // BPS

    def _close(self, p: Position, debt: int) -> bool:
        """The buffer pays the debt, and the other side loses as many contracts. A position without a debt stays if the market would
        end."""
        m = self.markets[p.market]
        need(m.status == Status.WIND_DOWN or m.is_young(self.slot), CoreErr.ORACLE_STALE)
        buffer = m.bankruptcyBuffer + p.lockedMm
        from_buffer = min(debt, buffer)
        buffer -= from_buffer
        active = m.status == Status.ACTIVE and buffer > 0
        if m.status == Status.ACTIVE:
            self._if(active, "Core 12: the buffer survives, the market goes on")
        if not debt and not active:
            return False
        own, other = m.side(p.side), m.side(3 - p.side)
        left, units = own.contracts - contracts(p, m), own.units - p.rawBasis
        if active and self._if(left * 1000 < max(units, other.units), "Core 12: nothing is left of both sides"):
            left = 0
        self.markets[p.market] = replace(
            m, bankruptcyBuffer=buffer, realizedPool=m.realizedPool + from_buffer, activeLegs=m.activeLegs - 1,
            status=Status.ACTIVE if active else Status.WIND_DOWN, windDownSlot=m.windDownSlot if active or m.status else self.slot,
            **{_OI[p.side]: left, _UNITS[p.side]: units, _OI[3 - p.side]: left if active else other.contracts})
        return True

    # trades

    def _up_to_date(self, folio: Portfolio, p: Position | None) -> None:
        if p is not None:
            m = self.markets[p.market]
            need(not _is_open(p) or p.entryK == m.side(p.side).index, "InvalidAccountData")
            need((p.cachedMm, p.cachedIm) == (margin_of(p, m, m.mmBps), margin_of(p, m, m.imBps)), "InvalidAccountData")
            need(p.lockedMm == p.cachedMm or p.lockedMm < p.cachedMm and folio.capital == 0, "InvalidAccountData")

    def _seat_in(self, folio: Portfolio, market: Key) -> Position:
        """The position in this market, or the first free place."""
        if position := folio.in_market(market):
            return position
        need(len(folio.positions) < Portfolio.PLACES, "InvalidArgument")
        free = min(set(range(Portfolio.PLACES)) - {p.place for p in folio.positions})
        return Position(free, Side.FLAT, self.markets[market].marketId, market, 0, 0, 0, 0, 0, 0)

    def _fill(self, market: Key, a: Position, b: Position, size: int, price: int) -> list[tuple[Position, Tally]]:
        """`a` buys from `b`. First both close, then one hands its position to the other, then both open."""
        m = self.markets[market]
        short, long = contracts(a, m) if a.side == Side.SHORT else 0, contracts(b, m) if b.side == Side.LONG else 0
        closes = min(size, short, long)
        over = min(size - closes, max(short, long) - closes)
        opens = size - closes - over
        to_buyer, to_seller = (over, 0) if closes < long else (0, over)
        self._if(closes, "Core 23: both sides close")
        self._if(over, "Core 23: one side hands its position to the other")
        self._if(m.side(Side.LONG).is_cut or m.side(Side.SHORT).is_cut, "Core 23: a side of the market is cut")
        gap = abs(price - m.markPrice)
        near = gap <= m.markPrice * (m.imBps - m.mmBps) // BPS
        need(closes == size or near, CoreErr.EXEC_PRICE_CLAMP)
        need(not opens or m.status == Status.ACTIVE, CoreErr.INVALID_STATUS)

        # both losses are booked, then both gains are paid, or none
        locks, before = (a.lockedMm, b.lockedMm), (a, b)
        a, m, debt_a = _book(a, m)
        b, m, debt_b = _book(b, replace(m, realizedPool=m.realizedPool + debt_a))
        m = replace(m, realizedPool=m.realizedPool + debt_b)
        money_a, money_b = a.lockedMm, b.lockedMm
        if m.status == Status.ACTIVE and self._if(m.totalPosPnl <= m.realizedPool, "Core 23: there is money for all gains"):
            paid = a.posPnl + b.posPnl
            money_a, money_b = money_a + a.posPnl, money_b + b.posPnl
            a, b = replace(a, posPnl=0), replace(b, posPnl=0)
            m = replace(m, totalPosPnl=m.totalPosPnl - paid, realizedPool=m.realizedPool - paid)

        had_long, had_short = b.rawBasis if b.side == Side.LONG else 0, a.rawBasis if a.side == Side.SHORT else 0
        long_side, sold, bought = _moved(m.side(Side.LONG), had_long, long, closes + to_buyer, opens + to_buyer)
        short_side, covered, shorted = _moved(m.side(Side.SHORT), had_short, short, closes + to_seller, opens + to_seller)
        largest = max(long_side.contracts, short_side.contracts)
        fits_in = largest <= min(m.maxOi, MAX_OI) and value(largest, m.markPrice) <= MAX_NOTIONAL
        need(not opens or fits_in, CoreErr.OI_LIMIT_EXCEEDED)
        # above 0: long units
        units_a = (a.rawBasis if a.side == Side.LONG else -a.rawBasis) + bought + covered
        units_b = (b.rawBasis if b.side == Side.LONG else -b.rawBasis) - sold - shorted
        legs = m.activeLegs + sum(map(bool, (units_a, units_b))) - sum(map(_is_open, before))
        m = replace(m, oiLong=long_side.contracts, rawBasisLong=long_side.units, oiShort=short_side.contracts,
                    rawBasisShort=short_side.units, activeLegs=legs)
        self.markets[market] = m

        def placed(p: Position, units: int, lock: int, money: int) -> tuple[Position, int]:
            side = Side.LONG if units > 0 else Side.SHORT if units < 0 else Side.FLAT
            p = replace(p, side=side, rawBasis=abs(units), entryK=m.side(side).index if side else 0)
            mm = margin_of(p, m, m.mmBps)
            lock = min(lock, money, mm)
            return replace(p, cachedMm=mm, cachedIm=margin_of(p, m, m.imBps), lockedMm=lock), money - lock

        a, freed_a = placed(a, units_a, locks[0], money_a)
        b, freed_b = placed(b, units_b, locks[1], money_b)
        difference = -(-size * gap // CONTRACT)
        a_pays, b_pays = (difference, 0) if price >= m.markPrice else (0, difference)
        return [(a, Tally(debt_a, freed_a, b_pays, a_pays, opens + to_buyer > 0 or not near and a_pays > b_pays)),
                (b, Tally(debt_b, freed_b, a_pays, b_pays, opens + to_seller > 0 or not near and b_pays > a_pays))]

    @staticmethod
    def _free_after(capital: int, t: Tally) -> int:
        need(capital >= t.debt, CoreErr.INSUFFICIENT_MARGIN)
        free = capital - t.debt + t.freed + t.gets
        need(free >= t.pays, CoreErr.INSUFFICIENT_FUNDS)
        return free - t.pays

    @staticmethod
    def _after_fill(folio: Portfolio, p: Position, free: int) -> Portfolio:
        """The lock of the traded position is filled from the free money."""
        more = min(p.cachedMm - p.lockedMm, free)
        others = [q for q in folio.positions if q.place != p.place]
        return _stored(folio, free - more, [*others, replace(p, lockedMm=p.lockedMm + more)])

    def trade_with_matcher(self, taker: Key, maker: Key, context: Key, markets: Sequence[Key],
                           orders: Mapping[Key, Order]) -> None:
        """Op 23. `context` is the coin whose account is the maker's matcher context."""
        self._ran(CoreOp.TRADE_WITH_MATCHER)
        t, k = self.folios[taker], self.folios[maker]
        credit_t = credit_k = 0
        old_t = old_k = False
        asks, traded = [], []
        for key in markets:
            m, order, p, q = self.markets[key], orders.get(key), t.in_market(key), k.in_market(key)
            asked = order is not None and order.quantity > 0
            is_old = m.status == Status.ACTIVE and not m.is_young(self.slot)
            self._up_to_date(k, q)
            old_t |= is_old and (asked or _is_open(p))
            old_k |= is_old and (asked or _is_open(q))
            if asked:
                need(order.limit, "InvalidInstructionData")
                traded.append((key, order))
                asks.append(Ask(order.buys, is_old or m.status != Status.ACTIVE, q.side if q else Side.FLAT, m.marketId,
                                order.quantity, m.markPrice, m.imBps - m.mmBps, contracts(q, m) if q else 0))
            else:
                self._up_to_date(t, p)
                credit_t += _credit(m, p.posPnl if p else 0)
                credit_k += _credit(m, q.posPnl if q else 0)
        price, size = self._quote(context, maker, asks, any(o.only_reduce for _, o in traded))

        (key, order), = traded
        m, p, q = self.markets[key], self._seat_in(t, key), self._seat_in(k, key)
        need(0 < size <= order.quantity and 0 < price <= MAX_PRICE, "InvalidAccountData")
        need(price <= order.limit if order.buys else order.limit <= price, "InvalidArgument")
        had = contracts(p, m) if p.side == (Side.SHORT if order.buys else Side.LONG) else 0
        need(not order.only_reduce or size <= had, "InvalidArgument")
        if order.buys:
            (p, tally_t), (q, tally_k) = self._fill(key, p, q, size, price)
        else:
            (q, tally_k), (p, tally_t) = self._fill(key, q, p, size, price)
        credit_t += _credit(self.markets[key], p.posPnl)
        credit_k += _credit(self.markets[key], q.posPnl)
        free_t, free_k = self._free_after(t.capital, tally_t), self._free_after(k.capital, tally_k)
        t, k = self._after_fill(t, p, free_t), self._after_fill(k, q, free_k)
        for folio, tally, old, credit in (t, tally_t, old_t, credit_t), (k, tally_k, old_k, credit_k):
            if tally.opens or tally.gets < tally.pays:
                need(not old, CoreErr.ORACLE_STALE)
                need(folio.totalLockedMm == folio.totalMm, CoreErr.INSUFFICIENT_MARGIN)
            need(not tally.opens or under(folio.totalIm, folio.money) <= credit, CoreErr.INSUFFICIENT_MARGIN)
        self.folios[taker], self.folios[maker] = t, k

    def _quote(self, context: Key, maker: Key, asks: list[Ask], reduce: bool) -> tuple[int, int]:
        raise NotImplementedError

    def takeover(self, loser: Key, taker: Key, market: Key, size: int) -> None:
        """Op 15. The taker gets at most what fills the loser's lock again."""
        self._ran(CoreOp.TAKEOVER)
        x_folio, y_folio = self.folios[loser], self.folios[taker]
        gains = credit = 0
        is_old = False
        for key in markets_of(x_folio, y_folio):
            m, x, y = self.markets[key], x_folio.in_market(key), y_folio.in_market(key)
            self._up_to_date(y_folio, y)
            self._up_to_date(x_folio, x)
            need(not any(p and _payable(m, p.posPnl) for p in (x, y)), "InvalidAccountData")
            counts = m.status == Status.ACTIVE and m.is_young(self.slot)
            is_old |= m.status == Status.ACTIVE and not counts and _is_open(y)
            gains += x.posPnl if x and counts else 0
            credit += _credit(m, y.posPnl) if y and key != market else 0
        need(size, "InvalidArgument")
        m, x, y = self.markets[market], self._seat_in(x_folio, market), self._seat_in(y_folio, market)
        need(m.status == Status.ACTIVE, "InvalidAccountData")
        need(m.is_young(self.slot) and not is_old, CoreErr.ORACLE_STALE)
        is_weak = x_folio.money + gains < x_folio.totalMm or x_folio.capital + x.lockedMm + x.posPnl < x.cachedMm * 3 // 5
        need(x.lockedMm < x.cachedMm and is_weak, CoreErr.POSITION_HEALTHY)
        held = contracts(x, m)
        need(held and (not _is_open(y) or x.side == y.side), CoreErr.INVALID_PARAMS)
        smallest, needed = takeable(x, m)
        size = min(size, needed)
        need(size == needed or smallest <= size and smallest <= (held - size) // 2, CoreErr.INVALID_PARAMS)
        own = m.side(x.side)
        fee = takeover_fee(x, m, size, x.rawBasis if size == held else -(-size * own.units // own.contracts))
        paid = replace(x, lockedMm=x.lockedMm - fee)
        if x.side == Side.LONG:
            (y, tally_y), (x, tally_x) = self._fill(market, y, paid, size, m.markPrice)
        else:
            (x, tally_x), (y, tally_y) = self._fill(market, paid, y, size, m.markPrice)
        x_folio = self._after_fill(x_folio, x, self._free_after(x_folio.capital, tally_x))
        y_folio = self._after_fill(y_folio, y, self._free_after(y_folio.capital, tally_y._replace(gets=tally_y.gets + fee)))
        need(y_folio.totalLockedMm == y_folio.totalMm, CoreErr.INSUFFICIENT_MARGIN)
        credit += _credit(self.markets[market], y.posPnl)
        need(under(y_folio.totalIm, y_folio.money) <= credit, CoreErr.INSUFFICIENT_MARGIN)
        self._if(size == held, "Core 15: the whole position is taken over")
        self.folios[loser], self.folios[taker] = x_folio, y_folio

    # the end of a market

    def start_wind_down(self, market: Key) -> None:
        m = self.markets[market]
        need(m.status == Status.ACTIVE, CoreErr.INVALID_STATUS)
        need(self.slot > m.lastOracleSlot + m.maxStaleness, CoreErr.ORACLE_NOT_STALE)
        self._ran(CoreOp.START_WIND_DOWN, None, self.slot, m.lastOracleSlot)
        self.markets[market] = replace(m, status=Status.WIND_DOWN, windDownSlot=self.slot)

    def clear_dead_leg(self, market: Key, folio: Key) -> None:
        m, p = self.markets[market], self.folios[folio].in_market(market)
        need(m.status != Status.RESOLVED, CoreErr.INVALID_STATUS)
        need(p, CoreErr.LEG_NOT_FOUND)
        need(_is_open(p), CoreErr.INVALID_SIDE)
        own, held = m.side(p.side), contracts(p, m)
        need(p.entryK == own.index, CoreErr.STALE_PORTFOLIO_LEG)
        need(m.status == Status.WIND_DOWN or not held, CoreErr.NONZERO_OI)
        self._ran(CoreOp.CLEAR_DEAD_LEG, None, self.slot, p.rawBasis)
        self.markets[market] = replace(m, activeLegs=m.activeLegs - 1,
                                       **{_OI[p.side]: own.contracts - held, _UNITS[p.side]: own.units - p.rawBasis})
        flat = replace(p, side=Side.FLAT, rawBasis=0, cachedMm=0, cachedIm=0, lockedMm=0)
        others = [q for q in self.folios[folio].positions if q.place != p.place]
        self.folios[folio] = _stored(self.folios[folio], self.folios[folio].capital + p.lockedMm, [*others, flat])

    @staticmethod
    def _handed_on(m: Market) -> Market:
        """Once no gain is owed, what is left goes to the rewards. Only the bankruptcy buffer has a key, and stays for it."""
        if m.totalPosPnl:
            return m
        return replace(m, realizedPool=0, crossMarginBuffer=0, rewardAccrued=m.money - m.bankruptcyBuffer)

    def resolve_market(self, market: Key) -> None:
        m = self.markets[market]
        need(m.status == Status.WIND_DOWN, CoreErr.INVALID_STATUS)
        need(m.is_empty and not m.activeLegs, CoreErr.NONZERO_STATE)
        need(self.slot > m.windDownSlot, CoreErr.INVALID_STATUS)
        self._ran(CoreOp.RESOLVE_MARKET, None, self.slot, m.totalPosPnl)
        self.markets[market] = self._handed_on(replace(m, status=Status.RESOLVED, resolvedNum=min(m.realizedPool, m.totalPosPnl),
                                                       resolvedDen=m.totalPosPnl))

    def claim_resolved(self, market: Key, folio: Key, place: int) -> None:
        m = self.markets[market]
        p = next((q for q in self.folios[folio].positions if q.place == place), None)
        need(m.status == Status.RESOLVED, CoreErr.INVALID_STATUS)
        need(p, CoreErr.NONZERO_STATE)
        need(p.market == market, CoreErr.MARKET_MISMATCH)
        pays = p.posPnl * m.resolvedNum // m.resolvedDen
        self._ran(CoreOp.CLAIM_RESOLVED, None, self.slot, p.posPnl)
        m = replace(m, realizedPool=m.realizedPool - pays, totalPosPnl=m.totalPosPnl - p.posPnl)
        self.markets[market] = self._handed_on(m)
        others = [q for q in self.folios[folio].positions if q.place != place]
        self.folios[folio] = _stored(self.folios[folio], self.folios[folio].capital + pays, others)

    def close_market(self, market: Key) -> None:
        m = self.markets[market]
        need(m.status == Status.RESOLVED, CoreErr.INVALID_STATUS)
        need(not m.totalPosPnl and not m.money, CoreErr.NONZERO_STATE)
        self._ran(CoreOp.CLOSE_MARKET, None, self.slot)
        del self.markets[market]

    def close_emptied(self, folio: Key, to: Key) -> None:
        p = self.folios[folio]
        need(p.bankrupt and not p.money and not p.positions, CoreErr.NONZERO_STATE)
        self._ran(CoreOp.CLOSE_EMPTIED, None, self.slot)
        del self.folios[folio]
        self.rents -= rent(Portfolio.SIZE)
        self.sol[to] += rent(Portfolio.SIZE)


# the pad
# In the functions below `c` is a coin that can change. Its fields are those of SPEC 5.3.


def price_of(x: int, y: int) -> int:
    """`price` of SPEC 6.1. It never fails: above 10^12 it is 10^12, also if `x * 10^10 / y` needs more than 64 bits or `y` is 0."""
    return min(MAX_PRICE, max(1, x * 10**10 // y)) if y > 0 else MAX_PRICE


def exit_price(c, x: int, y: int) -> int:
    """The average price of all coins that the vault would sell for the net longs, or buy back for the net shorts, on the curve."""
    return price_of(x, y + (c.net_long - c.net_short) * SU)


def claim(c) -> int:
    others = SUPPLY - (c.y - c.y_end) - c.lp - c.out - c.stock
    return fl(c.x, others, c.y + others)


def check_terms(t: ConfigTerms) -> None:
    """The checks of SPEC 6.2 on the 31 numbers, in their order."""
    both = t.lp + t.out  # the coins that are kept for the two pools
    need(t.sale + both + t.stock == SUPPLY and min(t.sale, t.stock) > 0 and min(t.lp, t.out) >= 10**6, Err.PARAMS)
    need(t.sale < t.y0 <= 10**16 and 10**6 <= t.x0 <= 10**15, Err.PARAMS)
    raised = fl(t.x0, t.sale, t.y0 - t.sale)
    pools = fl(raised, t.y0 - t.sale, fits(t.x0 + raised))
    need(10**6 <= pools <= both and 9 * both <= 10 * pools, Err.PARAMS)
    need(price_of(t.x0, t.y0) >= 10**4, Err.PARAMS)
    need(t.fee_bps <= 500 and t.fee_vault_bps + t.fee_creator_bps <= BPS and 1 <= t.min_fee <= 100_000, Err.PARAMS)
    need(t.fee_bps * (BPS - t.fee_creator_bps) >= 50 * BPS, Err.PARAMS)
    need(t.spread_bps <= 200 and t.spread_creator_bps + t.spread_protocol_bps <= BPS, Err.PARAMS)
    need(all(tier_fits(*astuple(tier)) for tier in t.tiers), Err.PARAMS)


def tier_fits(im: int, mm: int, liq: int, step: int, max_long: int, max_short: int) -> bool:
    five = 5 * step - (-12 * step**2 // BPS)
    return (2_000 <= im <= BPS and im <= 2 * mm and 5 * mm <= 3 * im and 1 <= step and 12 * step <= mm
            and five + liq - (-liq * five // BPS) <= mm and 1 <= max_long <= 300 and 1 <= max_short <= 300)


def margin(q: int, p: int, rate: int) -> int:
    """The margin of `q` contracts at the price `p` for `rate` bps, with a little on top."""
    return max(LEAST_MARGIN, cl(value(q, p), rate + 20, BPS)) if q else 0


def must(c, p: int) -> int:
    """I8: what the vault must have in Core at the price `p`. If the smaller side is empty, no closing makes its position larger."""
    return margin(max(c.longs, c.shorts), p, c.im if c.longs and c.shorts else c.mm)


def limit_of(c, mark: int, bps: int) -> int:
    """The contracts that a side may have: a share of the coins that are kept for the pool, and later of those in it, as far as the
    money of the pool could buy them at the mark."""
    return fl(c.lp or fl(c.y, c.x, max(c.x, fl(c.y, mark, 10**10))), bps, 10**8)


def exposure(c, x: int, y: int) -> int:
    """What the net longs cost the vault if they ended at the mark while the curve has `x` and `y`."""
    return value(c.net_long, under(c.mark, exit_price(c, x, y)))


def exposure_up(c, x: int, y: int) -> int:
    """The same for the net shorts, whose coins the vault buys back."""
    return value(c.net_short, under(exit_price(c, x, y), c.mark))


def part_of(c) -> int:
    """SPEC 6.15: the money that one `keep` puts into the pool."""
    return min(c.aside, c.x // PART, fl(c.y // PART, c.aside, c.out))


def _names(tag: str, *keys: Key) -> tuple[Key, int]:
    return (tag, *keys), 0


class Bank(CoreModel):
    """The pad, on top of Core. `seat` gives the address and the bump for a tag and its keys (SPEC 5.1). For a pool on Raydium the tags are
    the names in `PoolPlaces`, and `raydium_fees`."""

    FREE = 3  # bps of x: new exposure that a trade does not pay
    LATE = 15  # bps of x: gains of the vault that the losers may owe it before the price waits for them
    SHARE = 144  # the square of 12%: longs of more coins than that part of the curve's stop a rise
    INSURED = 200  # the bankruptcy buffer and the fund behind it have at most im / 200 bps of x
    PACE = 4  # slots in which the price may make a whole step
    COVER = 6  # steps of the price on the larger side that `tend` wants in the bankruptcy buffer
    FAR = 4  # steps between the mark and the exit price: further away there is no new position, and `relief` pays for no closing

    def __init__(self, terms: ConfigTerms = ConfigTerms(), treasury: Key = "treasury", core_vault: Key = "core vault",
                 seat: Callable[..., tuple[Key, int]] = _names, new_pool: int = 150_000_000):
        super().__init__(core_vault)
        check_terms(terms)
        self.terms, self.treasury, self.seat = terms, treasury, seat
        self.new_pool = new_pool  # what Raydium asks for a pool
        self.dex = seat("dexa")[0]
        self.newest: Key = NOBODY
        self.launches = 0
        self.coins: dict[Key, Coin] = {}  # by mint

    @contextmanager
    def _edit(self, mint: Key) -> Iterator[SimpleNamespace]:
        old = self.coins[mint]
        c = SimpleNamespace(**vars(old))
        yield c
        for n in vars(c).values():
            if isinstance(n, int):
                fits(n)
        self.coins[mint] = Coin(**vars(c))
        assert c.status != old.status or c.x * c.y >= old.x * old.y, "I3"

    # shared steps (SPEC 6.1)

    def _sell_coins(self, c, n: int) -> None:
        if self._if(n > c.stock, "sell_coins: n > stock"):
            n = c.stock
        out = fl(c.x, n, c.y + n)
        c.x -= out
        c.y += n
        c.stock -= n

    @staticmethod
    def _buy_coins(c, n: int) -> None:
        cost = cl(c.x, n, c.y - n)
        c.x += cost
        c.y -= n
        c.stock += n

    def _buy_back(self, c, n: int) -> None:
        """The coins of `n` contracts of net shorts that are gone, for no more than what Core has brought for them."""
        money, left = fl(n, c.mark, CONTRACT), under(c.y - c.y_end, 1)
        coins = min(n * SU, fl(c.y, money, fits(c.x + money)))
        self._if(coins < n * SU, "tend 1: the money of the shorts does not buy all their coins")
        if self._if(coins > left, "tend 1: the curve is sold out nearly"):
            coins = left
        x = c.x
        self._buy_coins(c, coins)
        assert c.x - x <= money

    @staticmethod
    def _split(c, fee: int) -> None:
        to_vault, to_creator = fl(fee, c.fee_vault_bps, BPS), fl(fee, c.fee_creator_bps, BPS)
        c.creator_owed += to_creator
        c.protocol_owed += fee - to_vault - to_creator
        c.fund += to_vault // 2
        c.relief += to_vault // 4

    def _free(self, c) -> int:
        return under(self.tokens[c.sol_vault], c.creator_owed + c.protocol_owed + c.aside)

    def _spare(self, c) -> int:
        return under(self._free(c), fl(claim(c), 3, 4))

    # launch and roles (SPEC 6.2 to 6.5, 6.10, 6.12)

    def set_config(self, terms: ConfigTerms) -> None:
        check_terms(terms)
        self.terms = terms

    def new_mint(self, creator: Key, mint: Key) -> None:
        need(mint not in self.coins, Err.ADDRESS)
        self._make(creator, 82)

    def launch(self, creator: Key, mint: Key, tier: int = 1) -> None:
        need(tier <= 2, Err.TIER)
        self._make(creator, Coin.SIZE, 165, 165)
        t, r = self.terms, self.terms.tiers[tier]
        self.launches += 1
        coin = Coin(
            header=0, request=0, answer_price=0, answer_quantity=0, magic=Coin.MAGIC, status=1, mint=mint, creator=creator,
            pending_creator=NOBODY, coin_vault=self.seat("cvlt", mint)[0], sol_vault=self.seat("svlt", mint)[0], market=NOBODY,
            maker=NOBODY, older=self.newest, x=t.x0, y=t.y0, x0=t.x0, y_end=t.y0 - t.sale, lp=t.lp, stock=t.stock, net_long=0,
            net_short=0, longs=0, shorts=0, creator_owed=0, protocol_owed=0, market_id=0, seq=0, tier=tier, fee_bps=t.fee_bps,
            fee_vault_bps=t.fee_vault_bps, fee_creator_bps=t.fee_creator_bps, min_fee=t.min_fee, spread_bps=t.spread_bps,
            spread_creator_bps=t.spread_creator_bps, spread_protocol_bps=t.spread_protocol_bps, im=r.im, mm=r.mm, liq=r.liq,
            step=r.step, max_long=r.max_long, max_short=r.max_short, created_slot=self.slot, number=self.launches,
            bump=self.seat("coin", mint)[1], hand_bump=self.seat("hand", mint)[1], mark=0, fund=FIRST_MONEY, relief=0, out=t.out,
            aside=0, ended=0, pool=NOBODY)
        self.coins[mint] = coin
        self.newest = mint
        self.tokens[coin.coin_vault] = SUPPLY
        self.tokens[coin.sol_vault] = 0
        self._log(Event.LAUNCH, coin.number, tier, coin.x, coin.y)

    def open(self, mint: Key, payer: Key) -> None:
        market, maker, account = (self.seat(tag, mint)[0] for tag in ("mrkt", "make", "coin"))
        with self._edit(mint) as c:
            if self._if(market not in self.markets, "open: no market"):
                self._if(c.net_long, "open: the vault holds coins for longs of an ended market")
                self._sell_coins(c, c.net_long * SU)
                self._buy_back(c, c.net_short)
                c.net_long = c.net_short = c.longs = c.shorts = c.mark = 0
                c.market, c.market_id = market, self.next_market
                self.next_market += 1
                self._make(payer, Market.SIZE)
                self._ran(CoreOp.CREATE_MARKET, None, self.slot, c.market_id)
                self.markets[market] = Market(
                    status=Status.ACTIVE, maxFrontBps=0, marketId=c.market_id, dex=self.dex, oracleAuth=account,
                    rewardRecipient=account, crossMarginBufferAuth=NOBODY, bankruptcyBufferAuth=account, rentTo=account, imBps=c.im,
                    mmBps=c.mm, liqFeeBps=c.liq, tradeFeeBps=0, maxMoveBps=c.step, maxOi=10**10, minMm=LEAST_MARGIN,
                    maxStaleness=MAX_STALENESS, fundingCfg=0, markPrice=0, lastOracleSlot=self.slot, premiumEwma=ZERO, kLong=ZERO,
                    kShort=ZERO, oiLong=0, oiShort=0, rawBasisLong=0, rawBasisShort=0, activeLegs=0, realizedPool=0,
                    crossMarginBuffer=0, totalPosPnl=0, crossMarginLent=0, bankruptcyBuffer=0, rewardAccrued=0, resolvedNum=0,
                    resolvedDen=0, remLong=0, remShort=0, premiumSlot=0, fundingOwed=ZERO, windDownSlot=0, minBankruptcyBufferBps=0)
            if self._if(maker not in self.folios, "open: no maker"):
                c.maker = maker
                self._make(payer, Portfolio.SIZE)
                self._init_portfolio(maker, self.dex, self.seat("hand", mint)[0])
                self._ran(CoreOp.SET_MATCHER, None, self.slot)
                self.folios[maker] = replace(self.folios[maker], matcherCtx=account)

    def open_portfolio(self, user: Key) -> None:
        folio = self.seat("pfol", user)[0]
        need(folio not in self.folios, Err.ADDRESS)
        self._make(user, Portfolio.SIZE)
        self._init_portfolio(folio, self.dex, user)

    def offer(self, who: Key, mint: Key, successor: Key) -> None:
        with self._edit(mint) as c:
            need(who == c.creator, Err.CREATOR)
            c.pending_creator = successor

    def accept(self, who: Key, mint: Key) -> None:
        with self._edit(mint) as c:
            need(who == c.pending_creator, Err.PENDING)
            c.creator, c.pending_creator = who, NOBODY

    # spot (SPEC 6.6 to 6.8)

    def buy(self, mint: Key, user: Key, coins: Key, amount: int, least: int = 0) -> None:
        with self._edit(mint) as c:
            self._need(amount > 0, Err.SMALL, "buy: amount > 0")
            out, used, over = fl(c.y, amount, fits(c.x + amount)), amount, False
            self._if(c.status == 1, "buy: status == 1")
            if c.status == 1 and self._if(out >= c.y - c.y_end, "buy: out >= y - y_end, the curve is sold out"):
                out = c.y - c.y_end
                used, over = cl(c.x, out, c.y_end), True
                self._if(used == amount, "buy: the last buy uses all of amount")
                assert used <= amount
            kept = self._kept(c, used, out)
            if over and self._if(kept >= out, "buy: nothing would be left of the last coins"):
                kept = out - 1
            self._need(kept < out, Err.SMALL, "buy: kept < out")
            self._need(out - kept >= least, Err.SLIPPAGE, "buy: out - kept >= least")
            fee = fl(used, c.fee_bps, BPS)
            if self._if(fee < c.min_fee, "buy: the fee is min_fee"):
                fee = c.min_fee
            self._split(c, fee)
            c.x += used
            c.y -= out
            c.stock += kept
            c.seq += 1
            if over:
                self._end_sale(c)
            self.send(user, c.sol_vault, used + fee)
            self.sync(c.sol_vault)
            self._pay(c.coin_vault, coins, out - kept)
            self._log(Event.LAST_BUY if over else Event.BUY, used, out - kept, c.x, c.y)
            if kept:
                self._log(Event.EXTRA, 0, kept)

    def _kept(self, c, used: int, out: int) -> int:
        """The coins that a buyer leaves to the vault, for the exposure that he adds."""
        if not self._if(c.net_short, "buy: users are net short"):
            return 0
        x, y = fits(c.x + used), c.y - out
        before, nothing = exposure_up(c, c.x, c.y), fl(c.x, self.FREE, BPS)
        self._if(before > nothing, "buy: there was more exposure than the free part")
        more = under(exposure_up(c, x, y), max(before, nothing))
        self._if(more, "buy: kept > 0")
        return cl(more, y, x)

    def _end_sale(self, c) -> None:
        """A part of the money and of the coins that were kept waits for Raydium. With the others the coin's own pool opens, at the same
        price."""
        real = c.x - c.x0
        aside = fl(real, c.out, c.lp + c.out)
        moved, kept = fl(aside, c.y, c.x), fl(real - aside, c.y, c.x)
        if self._if(moved > c.out, "sell-out: out is less than the price needs"):
            moved = c.out
        if self._if(kept > c.lp, "sell-out: lp is less than the price needs"):
            kept = c.lp
        assert kept
        c.stock += c.out - moved + c.lp - kept
        c.x, c.y, c.x0, c.y_end, c.lp, c.status = real - aside, kept, 0, 0, 0, 2
        c.out, c.aside, c.ended = moved, aside, self.slot

    def sell(self, mint: Key, user: Key, coins: Key, amount: int, least: int = 0) -> None:
        with self._edit(mint) as c:
            self._if(c.status == 1, "sell: status == 1")
            self._need(amount > 0, Err.SMALL, "sell: amount > 0")
            gross = fl(c.x, amount, fits(c.y + amount))
            fee = fl(gross, c.fee_bps, BPS)
            if self._if(fee < c.min_fee, "sell: the fee is min_fee"):
                fee = c.min_fee
            after, before = exposure(c, c.x - gross, c.y + amount), exposure(c, c.x, c.y)
            nothing = fl(c.x, self.FREE, BPS)
            self._if(before > nothing, "sell: there was more exposure than the free part")
            extra = under(after, max(before, nothing))
            self._if(extra, "sell: extra > 0")
            self._need(gross > fee + extra, Err.SMALL, "sell: gross > fee + extra")
            paid = gross - fee - extra
            self._need(paid >= least, Err.SLIPPAGE, "sell: paid >= least")
            self._need(under(self.tokens[c.sol_vault], c.aside) >= paid, Err.CASH, "sell: sol_vault.amount -. aside >= paid")
            c.x -= gross
            c.y += amount
            self._split(c, fee)
            c.seq += 1
            self._pay(coins, c.coin_vault, amount)
            self._unwrap(c.sol_vault, user, paid)
            self._log(Event.SELL, gross, amount, c.x, c.y)
            if extra:
                self._log(Event.EXTRA, extra)

    # tend (SPEC 6.9)

    def _taken(self, c) -> Position | None:
        """Place 0 of the maker, if it is in use."""
        if c.market in self.markets and c.maker in self.folios:
            return next((p for p in self.folios[c.maker].positions if p.place == 0), None)
        return None

    def _target(self, c, top: int, step: str) -> int:
        both, limit = max(c.longs, c.shorts), limit_of(c, top, max(c.max_long, c.max_short))
        self._if(both > limit, f"{step}: open positions decide the size")
        size = value(max(both, limit), top)
        return cl(size + size // 4, c.im, BPS) + FIRST_MONEY

    def _equity(self, c) -> int:
        place, lost = self._taken(c), 0
        if place:
            m = self.markets[c.market]
            index = m.kLong if place.side == Side.LONG else m.kShort
            lost = under(cl(place.rawBasis, under(place.entryK, index), CONTRACT * INDEX_SCALE), place.posPnl)
        return under(self.folios[c.maker].money, lost)

    def _insured(self, c) -> int:
        """The most that the bankruptcy buffer and the fund may have together."""
        return fl(c.x, c.im, self.INSURED * BPS)

    def _to_core(self, c, wish: int, step: str) -> int:
        spare = self._spare(c)
        a = min(wish, spare)
        self._if(spare < wish, f"{step}: spare is less than wanted")
        return a if self._if(a >= LEAST_MOVE, f"{step}: a >= 500,000") else 0

    def tend(self, mint: Key, back: int = 0) -> None:
        with self._edit(mint) as c:
            self._need(c.market != NOBODY and c.maker != NOBODY, Err.KEY, "tend: opened")
            m = self.markets.get(c.market)
            there = self._if(m, "tend: there")
            live = there and self._if(m.status == Status.ACTIVE, "tend: live, if there")
            has = self._if(c.maker in self.folios, "tend: has")
            place = self._taken(c)
            taken = self._if(place, "tend: taken")
            self._if(back, "tend: back")

            # 1 what Core has
            side, held = (place.side, contracts(place, m)) if taken else (Side.FLAT, 0)
            if taken:
                self._if(side == Side.FLAT, "tend 1: a flat place, its gain waits")
                self._if(side != Side.FLAT and m.side(side).is_cut, "tend 1: the side of the vault is cut")
            nl, ns = held if side == Side.SHORT else 0, held if side == Side.LONG else 0
            self._if(nl, "tend 1: users are net long")
            self._if(ns, "tend 1: users are net short")
            oil, ois = (m.oiLong, m.oiShort) if there else (0, 0)
            if self._if(c.net_long > nl, "tend 1: net_long > nl, Core closed longs"):
                self._sell_coins(c, (c.net_long - nl) * SU)
            still = ns if self._if(live, "tend 1: the market is open") else 0
            if self._if(c.net_short > still, "tend 1: net_short > ns, Core closed shorts, or the market has ended"):
                self._buy_back(c, c.net_short - still)
            c.net_long, c.net_short, c.longs, c.shorts = nl, still, under(oil, ns), under(ois, nl)

            # 2 the next price
            mark = next_ = m.markPrice if there else 0
            moves = live and not back and self._if(self.slot > m.lastOracleSlot, "tend 2: slot > last")
            used = there and self._if(oil or ois or m.rawBasisLong or m.rawBasisShort, "tend 2: somebody holds something")
            if moves:
                next_ = exit_price(c, c.x, c.y)
                self._if(next_ == MAX_PRICE, "tend 2: the price is 10^12")
                if used:
                    passed = self.slot - m.lastOracleSlot
                    self._if(passed < self.PACE, "tend 2: a part of a step")
                    reach = fl(mark, m.maxMoveBps * min(passed, self.PACE), self.PACE * BPS)
                    self._if(next_ > mark + reach, "tend 2: the exit price is above the reach")
                    self._if(next_ < mark - reach, "tend 2: the exit price is below the reach")
                    next_ = min(max(next_, under(mark, reach)), mark + reach)
            top = max(mark, next_)

            # 3 money for the bankruptcy buffer
            if live:
                want = 0 if back else FIRST_MONEY
                if used:
                    want = self._want(c, max(oil, ois), top)
                if self._if(m.bankruptcyBuffer < want, "tend 3: buffer < want"):
                    wish = want + want // 2 - m.bankruptcyBuffer
                    self._if(c.fund < wish, "tend 3: the fund is less than wanted")
                    a = self._to_core(c, min(wish, c.fund), "tend 3")
                    if a:
                        self.deposit_bankruptcy_buffer(c.market, c.sol_vault, a)
                        c.fund -= a
                        assert self._free(c) >= fl(claim(c), 3, 4), "I7"

            # 4 money for the vault's portfolio
            went_in = 0
            if live and has and not back:
                target, equity = self._target(c, top, "tend 4"), self._equity(c)
                self._if(equity < self.folios[c.maker].money, "tend 4: lost > 0")
                if self._if(under(target, equity) > target // 16, "tend 4: target -. equity > target / 16"):
                    went_in = self._to_core(c, target - equity, "tend 4")
                    if went_in:
                        self.deposit(c.maker, c.sol_vault, went_in)
                        assert self._free(c) >= fl(claim(c), 3, 4), "I7"

            if moves:
                # 5 does the price wait
                if has:
                    next_ = self._carried(c, mark, next_, place)

                # 6
                self.update_oracle(c.market, next_)
                c.mark = next_
                self._log(Event.PRICE, next_, price_of(c.x, c.y), c.x, c.y)

            # 7
            if taken:
                self.refresh(c.maker)
                place, m = self._taken(c), self.markets[c.market]
                if place and self._if(m.status != Status.RESOLVED, "tend 7: not resolved, if a place is taken"):
                    if self._if(place.rawBasis and not contracts(place, m), "tend 7: units without a contract"):
                        self.clear_dead_leg(c.market, c.maker)

            # 8 money back
            if has and not self._if(went_in, "tend 8: money went in at step 4"):
                capital = self.folios[c.maker].capital
                if self._if(not live and not self._taken(c), "tend 8: not live and not taken"):
                    a = capital
                else:
                    price = self.markets[c.market].markPrice
                    missing = self._missing(c, back)
                    self._if(missing > 0, "tend 8: missing > 0")
                    self._if(missing > 0 and back, "tend 8: missing > 0 with back = 1")
                    target, equity = self._target(c, price, "tend 8"), self._equity(c)
                    too_much = self._if(equity > target + target // 2, "tend 8: equity > target + target / 2")
                    above = equity - target if too_much else 0
                    own, larger = self.folios[c.maker].totalIm, margin(max(c.longs, c.shorts), price, c.im)
                    self._if(own > larger, "tend 8: the vault's own initial margin is the larger one")
                    can = min(capital, under(equity, max(own, larger)))
                    self._if(max(missing, above) > can, "tend 8: less can go than should")
                    a = min(max(missing, above), can)
                    if not self._if(a >= LEAST_MOVE, "tend 8: a >= 500,000"):
                        a = 0
                if self._if(a > 0, "tend 8: money comes back"):
                    self.withdraw(c.maker, c.sol_vault, a)

            # 9 the two pots
            if there:
                m = self.markets[c.market]
                if self._if(m.status == Status.RESOLVED, "tend 9: resolved"):
                    b = m.bankruptcyBuffer
                else:
                    b = 0
                    if self._if(not (m.oiLong or m.oiShort or m.rawBasisLong or m.rawBasisShort), "tend 9: nobody holds anything"):
                        b = min(m.bankruptcyBuffer, self._missing(c, back))
                    elif m.status == Status.ACTIVE:
                        clear = (m.oiLong or not m.rawBasisLong) and (m.oiShort or not m.rawBasisShort)
                        if self._if(clear, "tend 9: no side has units but no contract"):
                            want = self._want(c, max(m.oiLong, m.oiShort), m.markPrice)
                            b = under(m.bankruptcyBuffer, want + want // 2)
                    if not self._if(b >= LEAST_MOVE, "tend 9: b >= 500,000"):
                        b = 0
                if b:
                    self.withdraw_bankruptcy_buffer(c.market, c.sol_vault, b)
                    c.fund += b
                if self._if(self.markets[c.market].rewardAccrued > 0, "tend 9: reward > 0"):
                    self.claim_reward(c.market, c.sol_vault)
            most = under(self._insured(c), self.markets[c.market].bankruptcyBuffer if there else 0)
            if self._if(c.fund > most, "tend 10: the fund is full"):
                c.fund = most
            if self._if(c.relief > c.x // 1_000, "tend 10: relief is full"):
                c.relief = c.x // 1_000

            # I8. Core rounds more on a side that it has cut
            m, place = self.markets.get(c.market), self._taken(c)
            if live and has and m.status == Status.ACTIVE:
                cut = place and place.side != Side.FLAT and m.side(place.side).is_cut
                more = value(1, abs(next_ - mark)) + cl(place.rawBasis, 1, CONTRACT * INDEX_SCALE) if cut else 0
                assert self._equity(c) + more >= must(c, m.markPrice), "I8"

    def _want(self, c, contracts_: int, p: int) -> int:
        """What the bankruptcy buffer should have for the larger side of the market."""
        steps, most = cl(value(contracts_, p), self.COVER * c.step, BPS), self._insured(c)
        self._if(steps > most, "buffer: the curve's money decides")
        self._if(min(steps, most) < FIRST_MONEY, "buffer: want is 0.01 SOL")
        return max(FIRST_MONEY, min(steps, most))

    def _missing(self, c, back: int) -> int:
        """What the vault lacks: for the owed fees, for what waits, and the part of the claim that always stays or the whole claim with
        back = 1."""
        stays = claim(c) if back else fl(claim(c), 3, 4)
        return under(stays + c.creator_owed + c.protocol_owed + c.aside, self.tokens[c.sol_vault])

    def _carried(self, c, mark: int, new: int, place: Position | None) -> int:
        """Step 5 of `tend`: the new price, or the old one if it has to wait."""
        m, both = self.markets[c.market], max(c.longs, c.shorts)
        share = fl(value(c.longs, new), c.longs, c.x)
        if new > mark and self._if(share > fl(c.y, self.SHARE, 10**8), "tend 5: a rise waits for the longs"):
            return mark
        for gains, move in (new < mark and c.net_long, "fall"), (new > mark and c.net_short, "rise"):
            late = min(place.posPnl, under(m.totalPosPnl, m.realizedPool)) if gains else 0
            if gains and self._if(late > fl(c.x, self.LATE, BPS), f"tend 5: a {move} waits, losers have not paid"):
                return mark
        self._if(both and not (c.longs and c.shorts), "tend 5: the maintenance margin is enough")
        need_ = value(c.net_long + c.net_short, under(new, mark) if c.net_long else under(mark, new)) + must(c, new)
        if self._if(need_ > must(c, mark), "tend 5: the move asks for more"):
            if self._if(self._equity(c) < need_, "tend 5: the price waits for money"):
                return mark
        return new

    # claims (SPEC 6.11)

    def claim_creator(self, who: Key, mint: Key) -> None:
        need(who == self.coins[mint].creator, Err.CREATOR)
        self._claim(mint, "creator_owed", who, Event.CLAIM_CREATOR)

    def claim_protocol(self, mint: Key) -> None:
        self._claim(mint, "protocol_owed", self.treasury, Event.CLAIM_PROTOCOL)

    def _claim(self, mint: Key, owed: str, to: Key, event: Event) -> None:
        with self._edit(mint) as c:
            can = under(self.tokens[c.sol_vault], fl(claim(c), 3, 4) + c.aside)
            self._if(can < getattr(c, owed), "claim: three quarters of the claim must stay, and what waits")
            a = min(getattr(c, owed), can)
            self._need(a > 0, Err.NOTHING, "claim: a > 0")
            setattr(c, owed, getattr(c, owed) - a)
            self._unwrap(c.sol_vault, to, a)
            assert self.tokens[c.sol_vault] >= fl(claim(c), 3, 4) + c.aside, "I7"
            self._log(event, a)

    # Raydium (SPEC 6.13 to 6.15)

    def migrate(self, payer: Key, mint: Key) -> None:
        """Raydium takes the pool. The mover's accounts for SOL and for the coin are there. The payer gets what is left: the rent of two
        accounts that are closed, and 0.01 SOL."""
        mover_sol, pool_sol, pool_coins, fees = (self.seat(tag, mint)[0] for tag in ("mover_sol", "pool_sol", "pool_coins", "raydium_fees"))
        with self._edit(mint) as c:
            self._need(c.aside > 0, Err.MOVED, "migrate: something waits")
            self._need(self.tokens[c.sol_vault] >= c.aside, Err.CASH, "migrate: sol_vault.amount >= aside")
            need(self.new_pool <= 10**9, Err.PARAMS)
            new_accounts = rent(POOL_BYTES + 5 * 128)
            cost = self.new_pool + new_accounts + FIRST_MONEY
            self._need(cost < c.aside, Err.SMALL, "migrate: cost < aside")
            self.tokens[c.sol_vault] -= c.aside
            self.tokens[pool_sol] = c.aside - cost
            self.tokens[fees] += self.new_pool
            self._pay(c.coin_vault, pool_coins, c.out)
            self.sol[payer] += FIRST_MONEY + 2 * rent(165) + self.tokens.pop(mover_sol) + self.loose.pop(mover_sol, 0)
            self.rents += new_accounts - 2 * rent(165)
            self._log(Event.MOVE, c.aside - cost, c.out, cost)
            c.out = c.aside = 0
            c.pool = self.seat("pool", mint)[0]

    def collect(self, mint: Key) -> None:
        """What Raydium has paid to the mover, or anybody else."""
        mover_sol = self.seat("mover_sol", mint)[0]
        need(mover_sol in self.tokens, Err.KEY)
        with self._edit(mint) as c:
            paid = self.tokens[mover_sol]
            self._need(paid > 0, Err.NOTHING, "collect: something is there")
            self._pay(mover_sol, c.sol_vault, paid)
            part = fl(paid, c.fee_creator_bps, BPS)
            c.creator_owed += part
            c.protocol_owed += paid - part
            self._log(Event.COLLECT, paid, part)

    def keep(self, mint: Key) -> None:
        with self._edit(mint) as c:
            self._need(c.aside > 0, Err.MOVED, "keep: something waits")
            self._need(c.ended + PATIENCE <= self.slot, Err.EARLY, "keep: it has waited long enough")
            money = part_of(c)
            self._if(money == c.aside, "keep: the last part")
            coins = fl(c.out, money, c.aside)
            c.x += money
            c.y += coins
            c.aside -= money
            c.out -= coins
            c.ended = self.slot - PATIENCE + PAUSE
            self._log(Event.KEEP, money, coins, c.x, c.y)

    # perps (SPEC 7)

    def trade(self, user: Key, mint: Key, buys: bool, quantity: int, limit: int = 0, reduce: bool = False) -> None:
        """Core op 23 of a user with the vault of this coin. Limit 0: any price."""
        taker, market, maker = self.seat("pfol", user)[0], self.coins[mint].market, self.coins[mint].maker
        markets = markets_of(self.folios[taker], self.folios[maker], also={market: self.markets[market].marketId})
        order = Order(buys, quantity, limit or (MAX_PRICE if buys else 1), reduce)
        self.trade_with_matcher(taker, maker, mint, markets, {market: order})

    def quote(self, data: bytes) -> None:
        """Op 2, called by somebody else than Core. SPEC 6 has the error 1000 for a wrong length, SPEC 7 has 1030, and the program
        answers 1000. Core's request has 64 bytes only if the count is 1, so nobody ever sees a 1030."""
        self._need(len(data) == 64, Err.CALL, "quote 1: length 64")
        self._need(False, Err.CALLER, "quote 2: inside Core's op 23")

    def _quote(self, context: Key, maker: Key, asks: list[Ask], reduce: bool) -> tuple[int, int]:
        """Op 2, called by Core inside its op 23."""
        with self._edit(context) as c:
            self._need(len(asks) == 1, Err.CALL, "quote 1: length 64")
            ask, = asks
            self._need(maker == c.maker, Err.CALLER, "quote 2: inside Core's op 23")
            self._need(ask.marketId == c.market_id, Err.MARKET, "quote 3: the coin's market")
            self._need(not ask.oldPrice, Err.PRICE, "quote 4: oldPrice = 0")
            self._need(self._knows(c, ask), Err.STALE, "quote 5: the vault's position is net_long, net_short")
            money = self.folios[maker].money
            enough = self._if(money >= LEAST_MARGIN, "quote: the vault has money for a margin")
            means = fl(min(fl(money, BPS, c.im + 20), 10**13), CONTRACT, ask.mark) if enough else 0
            other = c.shorts if ask.takerBuys else c.longs
            if self._if(means < other, "quote: means is not enough for the other side"):
                means = 0
            if self._if(fl(c.y, 3 * (c.im - c.mm), 4 * BPS * SU) < other, "quote: the other side is so large that nobody could close"):
                means = 0
            fair, p, q = self._buys(c, ask, means, reduce) if ask.takerBuys else self._sells(c, ask, means, reduce)
            better = p - fair if ask.takerBuys else fair - p
            earned = fl(q, max(0, better), CONTRACT)
            c.relief -= cl(q, max(0, -better), CONTRACT)
            to_creator, to_protocol = fl(earned, c.spread_creator_bps, BPS), fl(earned, c.spread_protocol_bps, BPS)
            c.creator_owed += to_creator
            c.protocol_owed += to_protocol
            c.fund += (earned - to_creator - to_protocol) // 2
            c.relief += (earned - to_creator - to_protocol) // 4
            c.seq += 1
            c.header, c.request, c.answer_price, c.answer_quantity = ANSWER_MAGIC, c.request + 1, p, q
            event = (Event.PERP_BUY_REDUCES if reduce else Event.PERP_BUY) if ask.takerBuys else (
                Event.PERP_SELL_REDUCES if reduce else Event.PERP_SELL)
            self._log(event, q, p, c.x, c.y)
        return p, q

    def _knows(self, c, ask: Ask) -> bool:
        """Whether Core has the position of the vault that the coin has."""
        side = Side.SHORT if c.net_long else Side.LONG if c.net_short else Side.FLAT
        return (ask.makerSide, ask.makerContracts) == (side, c.net_long + c.net_short)

    def _buys(self, c, ask: Ask, means: int, reduce: bool) -> tuple[int, int, int]:
        left = under(c.y - c.y_end, 1)
        q = ask.quantity
        if not self._if(reduce, "quote buy: reduce"):
            by_curve = limit_of(c, ask.mark, c.max_long)
            self._if(means < by_curve, "quote buy: means is less than max_long")
            room, coins = under(min(by_curve, means), c.longs), left // SU
            self._if(q > min(room, coins), "quote buy: asked is more than the limit")
            self._if(coins < min(q, room), "quote buy: the curve has too few coins")
            q = min(q, room, coins)
        self._need(q > 0, Err.LIMIT, "quote buy: q > 0")
        mark, exit_ = ask.mark, exit_price(c, c.x, c.y)
        far, near = mark > fl(exit_, BPS + self.FAR * c.step, BPS), exit_ <= fl(mark, BPS + self.FAR * c.step, BPS)
        self._need(reduce or not far, Err.FAR, "quote buy: a new long, and the mark is not far above")
        n = min(fits(q * SU), left)
        self._if(q * SU > left, "quote buy: a reducing fill is cut on the curve")
        average = cl(c.x, 10**10, c.y - n)
        late, least = cl(average, mark, exit_), cl(mark, BPS - c.im + c.mm, BPS)
        fair = max(average, late, least)
        self._if(late > average, "quote buy: the mark is above the exit price")
        self._if(least > max(average, late), "quote buy: Core's band decides")
        self._buy_coins(c, n)
        if reduce:
            self._if(q > c.shorts, "quote buy: q > shorts")
            c.shorts = under(c.shorts, q)
        else:
            c.longs += q
        closed = min(q, c.net_short)
        self._if(closed, "quote buy: net_short > 0")
        self._if(closed and q > closed, "quote buy: from net short to net long")
        c.net_short -= closed
        c.net_long += q - closed
        if self._if(value(q, under(mark, fair)) > self._above(c, mark), "quote buy: the vault cannot pay a price below the mark"):
            fair = mark
        p, edge = cl(fair, BPS + c.spread_bps, BPS), mark + fl(mark, c.im - c.mm, BPS)
        if reduce and self._if(near, "quote buy: a closing near the curve"):
            if self._if(edge < p, "quote buy: a closing beyond Core's band"):
                if self._if(cl(q, under(fair, edge), CONTRACT) <= c.relief, "quote buy: relief pays for Core's band"):
                    p = edge
        return fair, p, q

    def _sells(self, c, ask: Ask, means: int, reduce: bool) -> tuple[int, int, int]:
        q = ask.quantity
        if not self._if(reduce, "quote sell: reduce"):
            by_curve, by_stock = limit_of(c, ask.mark, c.max_short), under(c.stock, c.longs * SU) // 20_000 + c.shorts // 2
            limit = min(by_curve, means, by_stock)
            self._if(means == limit < by_curve, "quote sell: means is the least limit")
            self._if(by_stock == limit < by_curve, "quote sell: the stock is the least limit")
            self._if(q > under(limit, c.shorts), "quote sell: asked is more than the limit")
            q = min(q, under(limit, c.shorts))
        self._need(q > 0, Err.LIMIT, "quote sell: q > 0")
        mark, exit_ = ask.mark, exit_price(c, c.x, c.y)
        far, near = exit_ > fl(mark, BPS + self.FAR * c.step, BPS), mark <= fl(exit_, BPS + self.FAR * c.step, BPS)
        self._need(reduce or not far, Err.FAR, "quote sell: a new short, and the mark is not far below")
        n = min(fits(q * SU), c.stock)
        self._if(q * SU > c.stock, "quote sell: q * 10^4 > stock")
        average = fl(c.x, 10**10, c.y + n)
        late, most = fl(average, mark, exit_), fl(mark, BPS + c.im - c.mm, BPS)
        fair = min(average, late, most)
        self._if(late < average, "quote sell: the mark is below the exit price")
        self._if(most < min(average, late), "quote sell: Core's band decides")
        self._sell_coins(c, n)
        if reduce:
            self._if(q > c.longs, "quote sell: q > longs")
            c.longs = under(c.longs, q)
        else:
            c.shorts += q
        closed = min(q, c.net_long)
        self._if(closed, "quote sell: net_long > 0")
        self._if(closed and q > closed, "quote sell: from net long to net short")
        c.net_long -= closed
        c.net_short += q - closed
        if self._if(value(q, under(fair, mark)) > self._above(c, mark), "quote sell: the vault cannot pay a price above the mark"):
            fair = mark
        p, edge = fl(fair, BPS - c.spread_bps, BPS), under(mark, fl(mark, c.im - c.mm, BPS))
        self._need(p > 0, Err.LIMIT, "quote sell: p > 0")
        if reduce and self._if(near, "quote sell: a closing near the curve"):
            if self._if(p < edge, "quote sell: a closing beyond Core's band"):
                if self._if(cl(q, under(edge, fair), CONTRACT) <= c.relief, "quote sell: relief pays for Core's band"):
                    p = edge
        return fair, p, q

    def _above(self, c, mark: int) -> int:
        """What the vault has in Core above what it must have there with the open positions of the coin (I8)."""
        return under(self.folios[c.maker].money, must(c, mark))
