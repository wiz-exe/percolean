"""What a keeper does (SPEC 9), and the end of a market, as functions on a World.

    follow(w, mint)                            pushes prices until the mark is at the exit price, and collects what losers owe
    liquidate(w, keeper, portfolio, mint)      takes a position over and closes it against the vault, in one transaction
    settle(w, portfolio)                       op 10, or op 12 if a position is broke
    end(w, mint, after)                        a market in wind-down to its last account; calls after(step) behind every step

Only the takeover and the order behind it need a signature, and that is the keeper's own. Everything else may come from anybody.
`Watched` is a World that compares the books of a coin with Core's behind every tend, and measures compute units.
"""
from __future__ import annotations

from typing import Callable, ClassVar, Iterator, NamedTuple, Sequence

from solders.instruction import Instruction
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.transaction_metadata import FailedTransactionMetadata

from . import core as c
from .core import EVERYTHING, Err, Market, Portfolio, Side, Status, markets_of
from .pad import Coin, Event, Op
from .world import SU, Reply, User, World


def read(w: World, portfolio: Pubkey) -> Portfolio:
    return Portfolio.decode(w.data(portfolio))


def portfolio_of(w: World, user: User) -> Pubkey:
    return w.pad.portfolio_of(user.id)


def portfolios(w: World) -> dict[Pubkey, Portfolio]:
    """All portfolios of the dex, as a keeper finds them with getProgramAccounts."""
    return {key: Portfolio.decode(bytes(a.data)) for key, a in w.vm.get_program_accounts(w.core_id)
            if len(a.data) == Portfolio.SIZE and bytes(a.data[:4]) == Portfolio.MAGIC}


def holders(w: World, mint: Pubkey) -> list[Pubkey]:
    """Who has a place in this coin's market. The vault's portfolio is one of them."""
    market = w.places(mint).market
    return sorted((key for key, p in portfolios(w).items() if p.in_market(market)), key=bytes)


def look(w: World, instructions: Sequence[Instruction], signers: Sequence[Keypair]) -> dict[Pubkey, bytes]:
    """The accounts after a transaction that is only simulated. A keeper builds the last step from them."""
    result = w.vm.simulate_transaction(w.transaction(instructions, signers))
    assert not isinstance(result, FailedTransactionMetadata), f"{result.err()}\n" + "\n".join(result.meta().logs())
    return {key: bytes(account.data) for key, account in result.post_accounts()}


def late(w: World, mint: Pubkey) -> int:
    """What the vault has won and nobody has paid. While this is more than 15 bps of x, the price makes no move from which the vault wins
    more (SPEC 6.9, step 5)."""
    m, place = w.market(mint), w.maker(mint).in_market(w.places(mint).market)
    return min(place.posPnl, max(0, m.totalPosPnl - m.realizedPool)) if place else 0


def collect(w: World, mint: Pubkey) -> None:
    """Op 10 for every user in this market, and op 12 for a broke one."""
    for key in holders(w, mint):
        if key != w.places(mint).maker and w.try_send([refresh_ix(w, key)], [w.admin]).error == Err.INSUFFICIENT_MARGIN:
            w.try_send([bury_ix(w, key)], [w.admin])


def follow(w: World, mint: Pubkey, done: Callable[[], bool] | None = None, back: int = 0) -> int:
    """A price every second slot, until `done` or until the mark is within a thousandth of the exit price. Returns how many."""
    for n in range(400):
        if done and done():
            return n
        w.next(2)
        if late(w, mint) * 2_000 > w.coin(mint).x:
            collect(w, mint)
        reply, goal = w.tend(mint, back), w.coin(mint).exit()
        if not done and abs(reply.of(Event.PRICE)[0][0] - goal) * 1000 <= goal:
            return n + 1
    raise AssertionError("400 prices, and still not there")


# a position with a short lock


class Taken(NamedTuple):
    contracts: int  # above 0 if the position was long
    price: int  # at which the keeper closed it
    reply: Reply


def takeover_ixs(w: World, keeper: User, loser: Pubkey, mint: Pubkey, contracts: int = EVERYTHING) -> list[Instruction]:
    """tend, op 10 for both, op 15."""
    own, market = portfolio_of(w, keeper), w.places(mint).market
    both = [read(w, loser), read(w, own)]
    return [w.pad.tend(mint), *(w.core.refresh(key, markets_of(p)) for key, p in zip((loser, own), both)),
            w.core.takeover(loser, own, keeper.id, markets_of(*both), market, contracts)]


def liquidate(w: World, keeper: User, loser: Pubkey, mint: Pubkey) -> Taken:
    """Takes over what Core allows, and closes it against the vault."""
    market = w.places(mint).market
    steps = takeover_ixs(w, keeper, loser, mint)
    after = look(w, steps, [keeper.key])
    held = c.signed_contracts(Portfolio.decode(after[portfolio_of(w, keeper)]).in_market(market), Market.decode(after[market]))
    reply = w.send(steps + [w.trade_ix(keeper, mint, held < 0, abs(held), reduce=True)], [keeper.key])
    (_, price, _, _), = reply.of(Event.PERP_SELL_REDUCES if held > 0 else Event.PERP_BUY_REDUCES)
    return Taken(held, price, reply)


# broke positions


def refresh_ix(w: World, portfolio: Pubkey) -> Instruction:
    return w.core.refresh(portfolio, markets_of(read(w, portfolio)))


def bury_ix(w: World, portfolio: Pubkey) -> Instruction:
    return w.core.liquidate(portfolio, markets_of(read(w, portfolio)))


def bury(w: World, portfolio: Pubkey, fails=None) -> Reply:
    """Op 12: closes what is broke. The buffer pays the rest."""
    return w.send([bury_ix(w, portfolio)], [w.admin], fails)


def settle(w: World, portfolio: Pubkey) -> int:
    """Op 10, or op 12 if a position is broke. Returns the op that worked."""
    reply = w.try_send([refresh_ix(w, portfolio)], [w.admin])
    if reply.error is None:
        return 10
    assert reply.error == Err.INSUFFICIENT_MARGIN, reply
    bury(w, portfolio)
    return 12


def clear(w: World, mint: Pubkey, portfolio: Pubkey, fails=None) -> Reply:
    """Op 13: closes a settled position without a counterparty, in wind-down or if it is worth no contract."""
    return w.send([w.core.clear_dead_leg(w.places(mint).market, portfolio)], [w.admin], fails)


def clear_dead(w: World, mint: Pubkey) -> int:
    """After a broke position has taken a whole side with it: ops 10 and 13 for everybody who has units and no contract. Before
    that nobody can open anything in this market. Returns how many there were."""
    market, dead = w.places(mint).market, []
    for key in holders(w, mint):
        place = read(w, key).in_market(market)
        if place.side != Side.FLAT and c.contracts(place, w.market(mint)) == 0:
            settle(w, key)
            clear(w, mint, key)
            dead.append(key)
    return len(dead)


# the end of a market


def start_wind_down(w: World, mint: Pubkey, fails=None) -> Reply:
    """Op 14."""
    return w.send([w.core.start_wind_down(w.places(mint).market)], [w.admin], fails)


def resolve(w: World, mint: Pubkey, fails=None) -> Reply:
    """Op 16."""
    return w.send([w.core.resolve_market(w.places(mint).market)], [w.admin], fails)


def claim(w: World, mint: Pubkey, portfolio: Pubkey, fails=None) -> Reply:
    """Op 17: a gain in a resolved market."""
    market = w.places(mint).market
    return w.send([w.core.claim_resolved(market, portfolio, read(w, portfolio).in_market(market).place)], [w.admin], fails)


def close_market(w: World, mint: Pubkey, fails=None) -> Reply:
    """Op 26. The rent goes to the coin account."""
    p = w.places(mint)
    return w.send([w.core.close_market(p.market, p.coin)], [w.admin], fails)


def close_emptied(w: World, portfolio: Pubkey, to: Pubkey, fails=None) -> Reply:
    """Op 27: a portfolio that op 12 emptied. `to` gets its rent."""
    return w.send([w.core.close_emptied(portfolio, to)], [w.admin], fails)


def end(w: World, mint: Pubkey, after: Callable[[str], None] = lambda step: None) -> None:
    """A market in wind-down: op 10 or 12 for everybody, 13 for every position, 16, 17 for every gain, the rewards by tend, 26."""
    market = w.places(mint).market
    everybody = holders(w, mint)
    for key in everybody:
        after(f"op {settle(w, key)}")
    for key in everybody:
        place = read(w, key).in_market(market)
        if place and place.side != Side.FLAT:
            clear(w, mint, key)
            after("op 13")
    if w.slot == w.market(mint).windDownSlot:
        w.next()
    resolve(w, mint)
    after("op 16")
    for key in everybody:
        if read(w, key).in_market(market):
            claim(w, mint, key)
            after("op 17")
    w.tend(mint)  # the rewards: Core pays them only to the coin account
    assert w.market(mint).status == Status.RESOLVED and w.market(mint).money == 0
    close_market(w, mint)
    after("op 26")


# checks and measures


class Watched(World):
    """A World that looks at more than `World.check`.

    After every `send` Core's vault holds what the records of Core say. After a tend that is alone in its transaction the coin
    has Core's numbers, also on a side that a liquidation has cut (I5), and what went into Core left three quarters of the claim
    in the vault (I7). The class remembers the extremes of all worlds of a run.
    """

    units: ClassVar[dict[str, int]] = {}  # the most compute units of each instruction of the pad
    kept: ClassVar[float] = 1.0  # the least share of the claim in the vault behind a tend that paid into Core

    @classmethod
    def extremes(cls) -> str:
        return (f"least share of the claim behind a payment into Core {cls.kept:.4f}; most compute units "
                + ", ".join(f"{name} {n:,}" for name, n in sorted(cls.units.items())))

    def check(self) -> None:
        super().check()
        records = [bytes(a.data) for _, a in self.vm.get_program_accounts(self.core_id)]
        money = sum(kind.decode(data).money for data in records for kind in (Portfolio, Market)
                    if len(data) == kind.SIZE and data[:4] == kind.MAGIC)
        assert self.tokens(self.pad.core_vault) == money, "Core's vault"

    def try_send(self, instructions: Sequence[Instruction], signers: Sequence[Keypair]) -> Reply:
        mint = self._tended(instructions)
        before = (self.coin(mint), self.tokens(self.places(mint).sol_vault)) if mint else None
        reply = super().try_send(instructions, signers)
        if reply.error is None:
            for name, units in self._runs(instructions, reply.logs):
                Watched.units[name] = max(units, self.units.get(name, 0))
            if mint:
                self._books(mint)
                self._reserve(mint, *before)
        return reply

    def _tended(self, instructions: Sequence[Instruction]) -> Pubkey | None:
        ix = instructions[0]
        if len(instructions) == 1 and ix.program_id == self.pad_id and ix.data[0] == Op.TEND:
            return next(m for m in self.mints if self.places(m).coin == ix.accounts[0].pubkey)
        return None

    def _runs(self, instructions: Sequence[Instruction], logs: Sequence[str]) -> Iterator[tuple[str, int]]:
        """Every run of the pad in a transaction: its own instructions, and the quotes that Core asks for."""
        top, depth = -1, 0
        for word in map(str.split, logs):
            if word[2:3] == ["invoke"]:
                depth += 1
                top += depth == 1
            elif word[2:3] == ["success"]:
                depth -= 1
            elif word[2:3] == ["consumed"] and word[1] == str(self.pad_id):
                yield (Op(instructions[top].data[0]) if depth == 1 else Op.QUOTE).name.lower(), int(word[3])

    def _books(self, mint: Pubkey) -> None:
        coin, p = self.coin(mint), self.places(mint)
        if not self.data(p.market):
            assert not (coin.net_long or coin.net_short or coin.longs or coin.shorts), "I5: no market"
            return
        market = self.market(mint)
        place = self.maker(mint).in_market(p.market) if self.data(p.maker) else None
        held = c.signed_contracts(place, market)
        assert place is None or place.place == 0, "the vault's place"
        net_short = held if held > 0 and market.status == Status.ACTIVE else 0  # no matter any more when the market has ended
        assert (coin.net_long, coin.net_short) == (max(0, -held), net_short), f"I5: {coin.net_long} {coin.net_short} {held}"
        assert coin.longs == max(0, market.oiLong - max(0, held)), "I5: longs"
        assert coin.shorts == max(0, market.oiShort - max(0, -held)), "I5: shorts"
        assert market.status != Status.ACTIVE or market.oiLong == market.oiShort, "Core's sides"

    def _reserve(self, mint: Pubkey, before: Coin, had: int) -> None:
        coin, has = self.coin(mint), self.tokens(self.places(mint).sol_vault)
        if has >= had:
            return
        # The payment is behind step 1, which may have sold coins or bought some back, and in front of step 5.
        x, y, sold = before.x, before.y, min(max(0, before.net_long - coin.net_long) * SU, before.stock)
        x, y = x - x * sold // (y + sold), y + sold
        bought = before.back(max(0, before.net_short - coin.net_short))
        x, y = x - -x * bought // (y - bought), y - bought
        claim = x * coin.others // (y + coin.others)
        free = has - coin.owed - coin.aside
        assert free >= claim * 3 // 4, f"I7: {free} of {claim}"
        if claim:
            Watched.kept = min(self.kept, free / claim)
