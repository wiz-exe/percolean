"""The instructions of model.Bank with the same names, sent to the real programs in a fresh bank."""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from lib import raydium  # noqa: E402
from lib.core import EVERYTHING, Market, Portfolio, Side, contracts, markets_of  # noqa: E402
from lib.pad import ConfigTerms  # noqa: E402
from lib.tokens import SOL_MINT, ata, create_ata  # noqa: E402
from lib.world import AMM_CONFIG, SOL, User, World  # noqa: E402

from model import Bank, Refused  # noqa: E402

RICH = 10**6  # SOL of a person at the start, and as many that are wrapped for Core and Raydium


class Chain:
    def __init__(self, tier: int = 1, terms: ConfigTerms = ConfigTerms()):
        self.w = World(terms, check=False)
        self.creator = self.w.user(10)
        self.mint = self.w.launch(self.creator, tier)
        self.p = self.w.places(self.mint)
        self.people: dict[str, User] = {}
        self.wallets: dict[str, User] = {}
        self.units = self.sent = 0

    def person(self, wallet: str) -> User:
        if wallet[0] not in self.people:
            u = self.people[wallet[0]] = self.w.user(RICH)
            self.w.token_account(SOL_MINT, u.id, RICH * SOL, u.wrapped)
            u.coins[self.mint] = self.w.token_account(self.mint, u.id, 0, ata(u.id, self.mint))
        return self.people[wallet[0]]

    def wallet(self, wallet: str) -> User:
        if wallet not in self.wallets:
            self.wallets[wallet] = self.w.user(1)
            self.w.open_portfolio(self.wallets[wallet])
        return self.wallets[wallet]

    def _send(self, *instructions, by: User | None = None) -> None:
        reply = self.w.try_send(instructions, [by.key] if by else [])
        self.sent += 1
        self.units = max(self.units, reply.units)
        if reply.error is not None:
            raise Refused(reply.error)

    def folio_of(self, wallet: str):
        return self.p.maker if wallet == "maker" else self.w.pad.portfolio_of(self.wallet(wallet).id)

    def read(self, wallet: str) -> Portfolio:
        return Portfolio.decode(self.w.data(self.folio_of(wallet)))

    def money(self, u: User) -> int:
        return self.w.sol(u) + self.w.tokens(u.wrapped)

    # the instructions

    def wait(self, slots: int) -> None:
        self.w.next(slots)

    def buy(self, who: str, amount: int) -> None:
        u = self.person(who)
        self._send(self.w.pad.buy(u.id, self.mint, u.coins[self.mint], amount), by=u)

    def sell(self, who: str, amount: int) -> None:
        u = self.person(who)
        self._send(self.w.pad.sell(u.id, self.mint, u.coins[self.mint], amount), by=u)

    def tend(self, back: int = 0) -> None:
        self._send(self.w.pad.tend(self.mint, back))

    def claim_creator(self, who: str) -> None:
        """The creator hands on what he gets."""
        had, u = self.w.sol(self.creator), self.person(who)
        self._send(self.w.pad.claim_creator(self.creator.id, self.mint), by=self.creator)
        got = self.w.sol(self.creator) - had
        self.w.give(self.creator.id, had)
        self.w.give(u.id, self.w.sol(u) + got)

    def claim_protocol(self) -> None:
        self._send(self.w.pad.claim_protocol(self.mint, self.w.treasury))

    def migrate(self) -> None:
        payer = self.w.payer.pubkey()
        self._send(create_ata(payer, self.p.mover, SOL_MINT), create_ata(payer, self.p.mover, self.mint),
                   self.w.pad.migrate(payer, self.mint, AMM_CONFIG))

    def collect(self) -> None:
        self._send(raydium.collect_fees(self.w.pad, self.w.payer.pubkey(), self.mint), self.w.pad.collect(self.mint))

    def keep(self) -> None:
        self._send(self.w.pad.keep(self.mint))

    def swap(self, who: str, buys: bool, amount: int) -> None:
        u = self.person(who)
        self._send(raydium.swap(self.w.pad, u.id, self.mint, buys, amount), by=u)

    def deposit(self, wallet: str, amount: int) -> None:
        u = self.person(wallet)
        self._send(self.w.core.deposit(self.folio_of(wallet), u.id, u.wrapped, amount), by=u)

    def refresh(self, wallet: str) -> None:
        self._send(self.w.core.refresh(self.folio_of(wallet), markets_of(self.read(wallet))))

    def withdraw(self, wallet: str, amount: int) -> None:
        u = self.wallet(wallet)
        markets = markets_of(self.read(wallet))
        self._send(self.w.core.withdraw(self.folio_of(wallet), u.id, self.person(wallet).wrapped, amount, markets), by=u)

    def order(self, wallet: str, buys: bool, asked: int, reduce: bool = False) -> None:
        u = self.wallet(wallet)
        self._send(self.w.trade_ix(u, self.mint, buys, asked, None, reduce), by=u)

    def liquidate(self, wallet: str) -> None:
        self._send(self.w.core.liquidate(self.folio_of(wallet), markets_of(self.read(wallet))))

    def clear(self, wallet: str) -> None:
        self._send(self.w.core.clear_dead_leg(self.p.market, self.folio_of(wallet)))

    def takeover(self, loser: str, taker: str, asked: int = EVERYTHING) -> None:
        u = self.wallet(taker)
        markets = markets_of(self.read(loser), self.read(taker), also={self.p.market: self.w.market(self.mint).marketId})
        self._send(self.w.core.takeover(self.folio_of(loser), self.folio_of(taker), u.id, markets, self.p.market, asked), by=u)

    def resolve(self) -> None:
        self._send(self.w.core.resolve_market(self.p.market))

    def claim_resolved(self, wallet: str) -> None:
        self._send(self.w.core.claim_resolved(self.p.market, self.folio_of(wallet), 0))

    def reopen(self) -> None:
        self._send(self.w.core.close_market(self.p.market, self.p.coin))
        self._send(self.w.pad.open(self.creator.id, self.mint), by=self.creator)

    # the state

    def raydium(self) -> tuple:
        data = self.w.data(self.p.pool)
        if not data:
            return ()
        pool = raydium.PoolState.decode(data)
        return *pool.reserves(self.w.tokens(pool.sol_vault), self.w.tokens(pool.coin_vault)), pool.creator_sol

    def state(self) -> dict[str, tuple]:
        c, m = self.w.coin(self.mint), self.w.market(self.mint)
        found = {
            "coin": (c.status, c.x, c.y, c.x0, c.y_end, c.lp, c.out, c.stock, c.net_long, c.net_short, c.longs, c.shorts,
                     c.creator_owed, c.protocol_owed, c.fund, c.relief, c.aside, c.ended),
            "vault": (self.w.tokens(self.p.sol_vault),),
            "raydium": self.raydium(),
            "market": (int(m.status), m.markPrice, m.lastOracleSlot, m.kLong, m.kShort, m.oiLong, m.oiShort,
                       m.rawBasisLong, m.rawBasisShort, m.remLong, m.remShort, m.realizedPool, m.totalPosPnl, m.bankruptcyBuffer,
                       m.rewardAccrued, m.windDownSlot, m.resolvedNum, m.resolvedDen)}
        for wallet in ["maker", *self.wallets]:
            f = self.read(wallet)
            place = (0,) * 7
            for at in f.positions:
                place = (int(at.side), at.rawBasis, at.entryK if at.rawBasis else 0, at.posPnl, at.cachedMm, at.cachedIm, at.lockedMm)
            found[wallet] = f.capital, bool(f.bankrupt), *place
        for letter, u in self.people.items():
            found[letter] = self.money(u) - 2 * RICH * SOL, self.w.tokens(u.coins[self.mint])
        return found


def state_of(b: Bank) -> dict[str, tuple]:
    """The same picture of a model."""
    found = {
        "coin": (b.status, b.x, b.y, b.x0, b.y_end, b.lp, b.out, b.stock, b.net_long, b.net_short, b.longs, b.shorts,
                 b.creator_owed, b.protocol_owed, b.fund, b.relief, b.aside, b.ended),
        "vault": (b.vault,),
        "raydium": (b.ray.x, b.ray.y, b.ray.owed) if b.ray else (),
        "market": (b.market, b.mark, b.last, b.k[1], b.k[2], b.oi[1], b.oi[2], b.raw[1], b.raw[2], b.rem[1], b.rem[2],
                   b.pool, b.owed, b.buffer, b.reward, b.wind_slot, b.num, b.den)}
    for wallet, f in b.folios.items():
        found[wallet] = f.capital, bool(f.bankrupt), f.side, f.units, f.entry if f.units else 0, f.unpaid, f.mm, f.im, f.lock
    for letter in {*b.sol, *b.coins}:
        found[letter] = b.sol.get(letter, 0), b.coins.get(letter, 0)
    return found


def replay(steps, tier: int = 1, terms: ConfigTerms = ConfigTerms()) -> Chain:
    """Sends a recorded list of (instruction, arguments) to the real programs. Every one of them must succeed."""
    chain = Chain(tier, terms)
    for i, (op, *args) in enumerate(steps):
        try:
            getattr(chain, op)(*args)
        except Refused as refused:
            raise AssertionError(f"step {i}, {op}{tuple(args)}: {refused.error}") from None
    return chain


__all__ = ["Chain", "replay", "state_of", "Side", "Market", "contracts"]
