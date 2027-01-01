"""The two real programs against the exact model of lib/model.py. Everything is compared after every transaction.

    .venv/Scripts/python.exe tests/test_model.py              every test, with some histories
    .venv/Scripts/python.exe tests/test_model.py 100 14 300   only histories: the first seed, how many, the steps in each

A history that fails prints its seed and its step, and the same numbers repeat it. The table at the end says for every condition of
SPEC 6.5 to 6.15 and 7 how often it was true and how often not. The run without numbers fails if one of them never was both.
"""
import sys
import traceback
from collections import Counter
from dataclasses import astuple, fields, replace
from functools import cache
from math import isqrt
from itertools import product
from pathlib import Path
from random import Random
from time import time
from typing import Callable

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.account import Account  # noqa: E402
from solders.instruction import AccountMeta, Instruction  # noqa: E402
from solders.keypair import Keypair  # noqa: E402
from solders.pubkey import Pubkey  # noqa: E402
from solders.transaction import Transaction  # noqa: E402

from lib.core import (EVERYTHING, INSTRUCTIONS_SYSVAR, MAX_PRICE, MAX_STALENESS, NOBODY, TOKEN_PROGRAM, Ask, Dex,  # noqa: E402
                      Market, Order, Portfolio, Position, Side, Status, contracts, encode_request, markets_of, value)
from lib.core import Err as CoreErr  # noqa: E402
from lib.model import OVERFLOW, POOR, SU, Bank, Outcome, cl, exit_price, fl, must, price_of, tier_fits  # noqa: E402
from lib.pad import (FIRST_MONEY, PART, PATIENCE, PAUSE, RAYDIUM_FEES, SUPPLY, Coin, Config, ConfigTerms, Err,  # noqa: E402
                     PoolPlaces, Tier, read_u64)
from lib.raydium import AMM_CONFIG, AmmConfig  # noqa: E402
from lib.tokens import SOL_MINT, create_ata, pay, rent, sync  # noqa: E402
from lib.world import COIN, MILLI, SOL, User, World  # noqa: E402

Step = tuple[Instruction, Callable[[], None]]  # an instruction, and the same thing in the model
MAX = 2**64 - 1
SEEN: Counter = Counter()  # the conditions of the model and their results, in all banks of this run
REFUSED: Counter = Counter()  # transactions by their error


def written(record, data: bytes) -> bytes:
    """Account data with the numbers of this record in it."""
    data = bytearray(data)
    places = [(p, Portfolio.HEADER + p.SIZE * p.place) for p in record.positions] if isinstance(record, Portfolio) else []
    for part, base in [(record, 0), *places]:
        for f in fields(part):
            if "offset" in f.metadata:
                start, entry = base + f.metadata["offset"], getattr(part, f.name)
                size = {"u8": 1, "u16": 2, "u32": 4, "u64": 8, "key": 32}[f.metadata["kind"]]
                data[start:start + size] = bytes(entry) if size == 32 else entry.to_bytes(size, "little")
    return bytes(data)


def differences(real, model) -> str:
    pairs = ((f.name, getattr(real, f.name), getattr(model, f.name)) for f in fields(real))
    return ", ".join(f"{name}: program {a}, model {b}" for name, a, b in pairs if a != b)


# the bank and the model


class Twin:
    """A bank with the real programs, and the model of it. A method that returns a Step says the same thing to both.

    Everybody has plain SOL for the pad, and an account with wrapped SOL for Core."""

    def __init__(self, terms: ConfigTerms = ConfigTerms()):
        self.w = w = World(terms, check=False)
        self.b = Bank(terms, w.treasury, w.pad.core_vault, cache(self._seat), AmmConfig.decode(w.data(AMM_CONFIG)).new_pool)
        self.b.slot, self.b.seen = w.slot, SEEN
        self.users: list[User] = []
        self.wrapped = {w.pad.core_vault, RAYDIUM_FEES}  # the token accounts with SOL
        self.b.tokens.update({key: w.tokens(key) for key in self.wrapped})
        self.b.sol.update({key: w.lamports(key) for key in (w.treasury, w.admin.pubkey())})
        self.total = self._all()  # all lamports in the bank that the model knows
        self.given: Counter = Counter()  # by mint: coins that somebody gave to the coin vault
        self.before: dict[Pubkey, Coin] = {}
        self.known: set[Pubkey] = set()  # every market and portfolio that there was
        self.sent = 0

    def _seat(self, tag: str, *keys: Pubkey) -> tuple[Pubkey, int]:
        if tag == "raydium_fees":
            return RAYDIUM_FEES, 0
        if tag in PoolPlaces.__dataclass_fields__:
            return getattr(self.w.pad.pool_of(*keys), tag), 0
        return Pubkey.find_program_address([tag.encode(), *map(bytes, keys)], self.w.pad_id)

    def _all(self) -> int:
        b = self.b
        return sum(b.sol.values()) + sum(b.tokens[key] for key in self.wrapped) + sum(b.loose.values()) + b.rents

    # one transaction on both sides

    def do(self, signer: Keypair, *steps: Step) -> Outcome:
        instructions = [ix for ix, _ in steps]
        transaction = self.w.transaction(instructions, [self.w.payer, signer])
        reply = self.w.try_send(instructions, [signer])
        out = self.b.run(*(act for _, act in steps))
        self.sent += 1
        assert (reply.failed_at, reply.error) == (out.at, out.error), (
            f"program {reply.error} at {reply.failed_at}, model {out.error} at {out.at}\n" + "\n".join(reply.logs[-12:]))
        if out.error is not None:
            REFUSED[out.error] += 1
        else:
            assert reply.events == out.events, f"log lines\n    program {reply.events}\n    model   {out.events}"
            calls = self._calls(transaction)
            assert calls == out.calls, f"calls to Core\n    program {calls}\n    model   {out.calls}"
        self.compare()
        return out

    def _calls(self, transaction: Transaction) -> list[tuple[int, int | None]]:
        """Every run of Core in this transaction, in order: the op, and the amount or price in its data."""
        message, meta = transaction.message, self.w.vm.get_transaction(transaction.signatures[0])
        core, found = message.account_keys.index(self.w.core_id) if self.w.core_id in message.account_keys else None, []
        for outer, inner in zip(message.instructions, meta.inner_instructions()):
            for run in outer, *(i.instruction() for i in inner):
                if run.program_id_index == core:
                    data = bytes(run.data)
                    found.append((data[0], int.from_bytes(data[1:9], "little") if data[0] in (4, 6, 7, 8, 21, 24, 25) else None))
        return found

    def compare(self) -> None:
        w, b = self.w, self.b
        assert w.slot == b.slot
        config = w.data(w.pad.config)
        assert Config.terms(config) == b.terms.encode(), "the terms of the config"
        assert (Config.decode(config).newest, Config.decode(config).launches) == (b.newest, b.launches), "newest, launches"
        assert Dex.decode(w.data(w.pad.dex)).nextMarketId == b.next_market, "nextMarketId"
        for mint, model in b.coins.items():
            data = w.data(w.places(mint).coin)
            coin = Coin.decode(data)
            assert coin == model, f"coin account: {differences(coin, model)}"
            assert not any(data[32:144]), "bytes of the coin account that are never used"
        for kind, records in (Market, b.markets), (Portfolio, b.folios):
            for key, model in records.items():
                record = kind.decode(w.data(key))
                assert record == model, f"{kind.__name__}: {differences(record, model)}"
        self.known |= b.markets.keys() | b.folios.keys()
        for key in self.known - b.markets.keys() - b.folios.keys():
            assert w.data(key) is None, "an account that should be closed"
        tokens = {key: w.tokens(key) for key in b.tokens}
        assert tokens == dict(b.tokens), f"tokens: {[(str(k), n, b.tokens[k]) for k, n in tokens.items() if n != b.tokens[k]]}"
        sol = {key: w.lamports(key) for key in b.sol}
        assert sol == dict(b.sol), f"wallets: {[(str(k), n, b.sol[k]) for k, n in sol.items() if n != b.sol[k]]}"

        # the money and the invariants. I5 is checked after `tend`, and I7 in the model, after every payment
        assert self._all() == self.total, "SOL appeared or disappeared"
        for key in self.wrapped:
            if data := w.data(key):
                assert w.lamports(key) == read_u64(data, 113) + tokens[key] + b.loose[key], "wrapped SOL is lamports"
        in_core = sum(x.money for x in (*b.markets.values(), *b.folios.values()))
        assert tokens[w.pad.core_vault] == in_core, "the money in Core's vault"
        for mint, coin in b.coins.items():
            old = self.before.get(mint, coin)
            assert tokens[coin.coin_vault] == coin.in_vault + self.given[mint], "I1"
            assert coin.others >= 0, "I2"
            assert old.status != coin.status or coin.x * coin.y >= old.x * old.y, "I3"
            assert coin.y > coin.y_end, "I4"
            assert not (coin.net_long and coin.net_short), "I6"
        self.before = dict(b.coins)

    # another state, on both sides

    def _write(self, key: Pubkey, data: bytes) -> None:
        account = self.w.vm.get_account(key)
        self.w.vm.set_account(key, Account(account.lamports, data, account.owner))

    def put_vault(self, mint: Pubkey, capital: int, place: Position) -> None:
        """Another free money and another position of the vault. The rest of Core fits to it."""
        p, b = self.w.places(mint), self.b
        old, m = b.folios[p.maker], b.markets[p.market]
        b.folios[p.maker] = replace(old, positions=(place,), capital=capital)
        b.markets[p.market] = replace(m, totalPosPnl=m.totalPosPnl + place.posPnl - old.positions[0].posPnl)
        for key, record in (p.maker, b.folios[p.maker]), (p.market, b.markets[p.market]):
            self._write(key, written(record, self.w.data(key)))
        self.put_tokens(self.w.pad.core_vault, b.tokens[self.w.pad.core_vault] + capital - old.capital)

    def put_coin(self, mint: Pubkey, **numbers: int) -> None:
        """Other numbers in the coin account. With fewer coins there than in the coin vault, the rest is a gift."""
        old, key = self.b.coins[mint], self.w.places(mint).coin
        self.b.coins[mint] = new = self.before[mint] = replace(old, **numbers)
        self.given[mint] += old.in_vault - new.in_vault
        self._write(key, written(new, self.w.data(key)))

    def put_tokens(self, key: Pubkey, amount: int) -> None:
        if key in self.wrapped:
            self.total += amount - self.b.tokens[key]
        self.b.tokens[key] = amount
        self.w.put_tokens(key, amount)

    # who and what there is

    def next(self, slots: int = 1) -> None:
        self.w.next(slots)
        self.b.slot += slots

    def wait_and_tend(self, mint: Pubkey, times: int) -> None:
        """Every time four slots, so the price may move by the whole step."""
        for _ in range(times):
            self.next(4)
            assert self.do(self.w.admin, self.tend(mint)).error is None

    def user(self, amount: int) -> User:
        """He has this amount wrapped, and as much in his wallet and a tenth of a SOL for the rent of accounts."""
        user = self.w.user()
        self.b.sol[user.id] = amount + 100 * MILLI
        self.w.give(user.id, self.b.sol[user.id])
        self.w.token_account(SOL_MINT, user.id, amount, user.wrapped)
        self.users.append(user)
        self.b.tokens[user.wrapped] = amount
        self.wrapped.add(user.wrapped)
        self.total = self._all()
        return user

    def coins_of(self, user: User, mint: Pubkey) -> Pubkey:
        key = self.w.coins_of(user, mint)
        self.b.tokens.setdefault(key, 0)
        return key

    def folio(self, user: User) -> Pubkey:
        return self.w.pad.portfolio_of(user.id)

    # the instructions of the pad

    def launch(self, creator: User, tier: int = 1, opens: bool = True) -> Pubkey:
        w, b = self.w, self.b
        salt = w.salt(creator.id)
        mint = w.pad.mint_of(creator.id, salt)
        steps = [(w.pad.new_mint(creator.id, salt), lambda: b.new_mint(creator.id, mint)),
                 (w.pad.launch(creator.id, mint, tier), lambda: b.launch(creator.id, mint, tier))]
        self.wrapped.add(w.places(mint).sol_vault)
        if self.do(creator.key, *steps, *([self.open(mint, creator)] if opens else [])).error is None:
            w.mints.append(mint)
        return mint

    def open(self, mint: Pubkey, payer: User) -> Step:
        return self.w.pad.open(payer.id, mint), lambda: self.b.open(mint, payer.id)

    def open_portfolio(self, user: User) -> Step:
        return self.w.pad.open_portfolio(user.id), lambda: self.b.open_portfolio(user.id)

    def buy(self, user: User, mint: Pubkey, amount: int, least: int = 0) -> Step:
        coins = self.coins_of(user, mint)
        return self.w.pad.buy(user.id, mint, coins, amount, least), lambda: self.b.buy(mint, user.id, coins, amount, least)

    def sell(self, user: User, mint: Pubkey, amount: int, least: int = 0) -> Step:
        coins = self.coins_of(user, mint)
        return self.w.pad.sell(user.id, mint, coins, amount, least), lambda: self.b.sell(mint, user.id, coins, amount, least)

    def tend(self, mint: Pubkey, back: int = 0) -> Step:
        def act() -> None:
            self.b.tend(mint, back)
            coin = self.b.coins[mint]
            market, vault = self.b.markets.get(coin.market), self.b.folios.get(coin.maker)
            if market and market.status == Status.ACTIVE:
                place = vault and vault.in_market(coin.market)
                held = contracts(place, market) if place else 0
                assert (coin.net_long, coin.net_short) == ((held, 0) if held and place.side == Side.SHORT else (0, held)), "I5"
                assert coin.longs - coin.shorts == coin.net_long - coin.net_short, "I5"
        return self.w.pad.tend(mint, back), act

    def claim_creator(self, who: User, mint: Pubkey) -> Step:
        return self.w.pad.claim_creator(who.id, mint), lambda: self.b.claim_creator(who.id, mint)

    def claim_protocol(self, mint: Pubkey) -> Step:
        return self.w.pad.claim_protocol(mint, self.w.treasury), lambda: self.b.claim_protocol(mint)

    def offer(self, who: User, mint: Pubkey, successor: Pubkey) -> Step:
        return self.w.pad.offer(who.id, self.w.places(mint).coin, successor), lambda: self.b.offer(who.id, mint, successor)

    def accept(self, who: User, mint: Pubkey) -> Step:
        return self.w.pad.accept(who.id, self.w.places(mint).coin), lambda: self.b.accept(who.id, mint)

    def set_config(self, terms: ConfigTerms) -> Step:
        return self.w.pad.set_config(self.w.admin.pubkey(), self.w.treasury, AMM_CONFIG, terms), lambda: self.b.set_config(terms)

    def mover_account(self, payer: User, mint: Pubkey) -> Step:
        """The mover's account for SOL."""
        account = self.w.pad.pool_of(mint).mover_sol
        self.wrapped.add(account)
        return create_ata(payer.id, self.w.places(mint).mover, SOL_MINT), lambda: self.b.make_tokens(payer.id, account)

    def migrate(self, payer: User, mint: Pubkey) -> list[Step]:
        p, mover = self.w.pad.pool_of(mint), self.w.places(mint).mover
        self.wrapped.add(p.pool_sol)
        return [self.mover_account(payer, mint),
                (create_ata(payer.id, mover, mint), lambda: self.b.make_tokens(payer.id, p.mover_coins)),
                (self.w.pad.migrate(payer.id, mint, AMM_CONFIG), lambda: self.b.migrate(payer.id, mint))]

    def collect(self, mint: Pubkey) -> Step:
        return self.w.pad.collect(mint), lambda: self.b.collect(mint)

    def keep(self, mint: Pubkey) -> Step:
        return self.w.pad.keep(mint), lambda: self.b.keep(mint)

    def quote(self, mint: Pubkey, data: bytes) -> Step:
        """The matcher's call, from somebody who is not Core."""
        p = self.w.places(mint)
        metas = [AccountMeta(key, False, key == p.coin) for key in (p.coin, p.maker, INSTRUCTIONS_SYSVAR)]
        return Instruction(self.w.pad_id, data, metas), lambda: self.b.quote(data)

    # the instructions of Core

    def give(self, user: User, source: Pubkey, to: Pubkey, amount: int) -> Step:
        """A plain transfer of tokens."""
        metas = [AccountMeta(source, False, True), AccountMeta(to, False, True), AccountMeta(user.id, True, False)]
        data = bytes([3]) + amount.to_bytes(8, "little")
        return Instruction(TOKEN_PROGRAM, data, metas), lambda: self.b._pay(source, to, amount)

    def send(self, user: User, to: Pubkey, lamports: int) -> Step:
        """Lamports for an account with wrapped SOL. They do not count before the next SyncNative."""
        return pay(user.id, to, lamports), lambda: self.b.send(user.id, to, lamports)

    def sync(self, account: Pubkey) -> Step:
        return sync(account), lambda: self.b.sync(account)

    def deposit(self, user: User, folio: Pubkey, amount: int) -> Step:
        return self.w.core.deposit(folio, user.id, user.wrapped, amount), lambda: self.b.deposit(folio, user.wrapped, amount)

    def deposit_buffer(self, user: User, mint: Pubkey, amount: int, cross_margin: bool = False) -> Step:
        market, name = self.w.places(mint).market, "deposit_cross_margin_buffer" if cross_margin else "deposit_bankruptcy_buffer"
        real, model = getattr(self.w.core, name), getattr(self.b, name)
        return real(market, user.id, user.wrapped, amount), lambda: model(market, user.wrapped, amount)

    def withdraw(self, user: User, amount: int) -> Step:
        folio = self.folio(user)
        return (self.w.core.withdraw(folio, user.id, user.wrapped, amount, markets_of(self.b.folios[folio])),
                lambda: self.b.withdraw(folio, user.wrapped, amount))

    def refresh(self, folio: Pubkey) -> Step:
        return self.w.core.refresh(folio, markets_of(self.b.folios[folio])), lambda: self.b.refresh(folio)

    def liquidate(self, folio: Pubkey) -> Step:
        return self.w.core.liquidate(folio, markets_of(self.b.folios[folio])), lambda: self.b.liquidate(folio)

    def takeover(self, loser: Pubkey, user: User, mint: Pubkey, size: int = EVERYTHING) -> Step:
        folio, market = self.folio(user), self.w.places(mint).market
        markets = markets_of(self.b.folios[loser], self.b.folios[folio])
        return (self.w.core.takeover(loser, folio, user.id, markets, market, size),
                lambda: self.b.takeover(loser, folio, market, size))

    def trades(self, user: User, mint: Pubkey, orders: dict[Pubkey, Order]) -> Step:
        """Op 23 with the vault of this coin. The orders are by market, and can be for others than the coin's own."""
        b, p, taker = self.b, self.w.places(mint), self.folio(user)
        markets = markets_of(b.folios[taker], b.folios[p.maker], also={key: b.markets[key].marketId for key in orders})
        return (self.w.core.trade_with_matcher(taker, user.id, p.maker, self.w.pad_id, p.coin, markets, orders),
                lambda: b.trade_with_matcher(taker, p.maker, mint, markets, orders))

    def trade(self, user: User, mint: Pubkey, buys: bool, quantity: int, limit: int = 0, reduce: bool = False) -> Step:
        order = Order(buys, quantity, limit or (MAX_PRICE if buys else 1), reduce)
        return self.trades(user, mint, {self.w.places(mint).market: order})

    def start_wind_down(self, mint: Pubkey) -> Step:
        market = self.w.places(mint).market
        return self.w.core.start_wind_down(market), lambda: self.b.start_wind_down(market)

    def clear_dead_leg(self, mint: Pubkey, folio: Pubkey) -> Step:
        market = self.w.places(mint).market
        return self.w.core.clear_dead_leg(market, folio), lambda: self.b.clear_dead_leg(market, folio)

    def resolve(self, mint: Pubkey) -> Step:
        market = self.w.places(mint).market
        return self.w.core.resolve_market(market), lambda: self.b.resolve_market(market)

    def claim_resolved(self, mint: Pubkey, folio: Pubkey, place: int) -> Step:
        market = self.w.places(mint).market
        return self.w.core.claim_resolved(market, folio, place), lambda: self.b.claim_resolved(market, folio, place)

    def close_market(self, mint: Pubkey) -> Step:
        p = self.w.places(mint)
        return self.w.core.close_market(p.market, p.coin), lambda: self.b.close_market(p.market)

    def close_emptied(self, folio: Pubkey, to: Pubkey) -> Step:
        return self.w.core.close_emptied(folio, to), lambda: self.b.close_emptied(folio, to)


# random histories


def random_tier(r: Random) -> Tier:
    """Any tier that SPEC 6.2 accepts, often at its borders."""
    im = r.choice((2_000, 10_000, r.randint(2_000, 5_000), r.randint(2_000, 10_000)))
    mm = r.choice((cl(im, 1, 2), im * 3 // 5, r.randint(cl(im, 1, 2), im * 3 // 5)))
    step = r.choice((1, mm // 12, r.randint(mm // 24, mm // 12), r.randint(1, mm // 12)))
    five = 5 * step + cl(12 * step, step, 10**4)
    most = (mm - five) * 10**4 // (10**4 + five)
    liq = r.choice((0, most, min(most, 400), r.randint(0, most)))
    tier = im, mm, liq, step, r.choice((1, 300, r.randint(1, 300))), r.choice((1, 300, r.randint(1, 300)))
    assert tier_fits(*tier), tier
    return Tier(*tier)


def random_terms(r: Random) -> ConfigTerms:
    """Anywhere inside the ranges of SPEC 6.2, and often at their edges. One coin in ten is as cheap as possible. Two in ten are
    steep: their price rises to many times its start, up to 10^10, before the sale ends."""
    kind = r.random()
    while True:
        x0 = r.choice((10**6, 10**15, int(10 ** r.uniform(6, 15)), int(10 ** r.uniform(9, 12)), int(10 ** r.uniform(9, 12))))
        sale = r.randint(10**14, 9 * 10**14)
        left = int(sale * 10 ** (r.uniform(-5, -1.5) if kind < 0.2 else r.choice((2, r.uniform(-1.5, 0.7), r.uniform(-1, 0)))))
        x0, y0 = (10**10, 10**16) if kind > 0.9 else (min(x0, 10**18 * left // sale), min(10**16, sale + left))
        raised = fl(x0, sale, y0 - sale)
        need = fl(raised, y0 - sale, x0 + raised)  # the coins of the two pools
        most = min(10 * need // 9, SUPPLY - sale - 1)
        if 2 * 10**6 <= need <= most and price_of(x0, y0) >= 10**4:
            break
    both = r.choice((need, most, r.randint(need, most)))
    lp = r.choice((10**6, both - 10**6, max(10**6, both // 4), r.randint(10**6, both - 10**6)))
    fee_vault, spread_creator = r.choice((0, 10**4, r.randint(0, 10**4))), r.choice((0, 10**4, r.randint(0, 10**4)))
    fee = r.choice((50, 500, r.randint(50, 500)))
    return ConfigTerms(
        x0=x0, y0=y0, sale=sale, lp=lp, out=both - lp, stock=SUPPLY - sale - both, fee_bps=fee,
        fee_vault_bps=fee_vault, fee_creator_bps=r.randint(0, min(10**4 - fee_vault, 10**4 - cl(500_000, 1, fee))),
        min_fee=r.choice((1, 100_000, r.randint(1, 100_000))),
        spread_bps=r.choice((0, 200, r.randint(0, 200))), spread_creator_bps=spread_creator,
        spread_protocol_bps=r.randint(0, 10**4 - spread_creator), tiers=(random_tier(r), random_tier(r), random_tier(r)))


class History:
    """What some people do with some coins. Every choice comes from the seed."""

    ACTIONS = dict(buy=10, sell=8, wait=12, trade=16, close=8, storm=1, squeeze=1, deposit=5, withdraw=4, refresh=3, rescue=4,
                   claims=3, gift=1, roles=1, launch=1, odd=2, forget=0.2, move=3, late=1)
    THEMES = (dict(), dict(squeeze=6, rescue=8), dict(squeeze=6, trade=30), dict(forget=3, squeeze=3, wait=4),
              dict(claims=10, sell=16, wait=16))

    def __init__(self, seed: int):
        r = self.r = Random(seed)
        terms = random_terms(r) if seed % 4 else ConfigTerms()
        self.t = Twin(terms)
        self.b = self.t.b
        raised = terms.x0 * terms.sale // (terms.y0 - terms.sale)
        wealth = min(10**18, raised * r.choice((1, 6, 20, 60, 400)) // 20)
        for _ in range(r.randint(3, 6)):
            self.t.user(1 + int(wealth * r.random()) + r.choice((0, 10**8, 10**10)))
        if r.random() < 0.5:
            self.t.user(100 * terms.x0)
        actions = self.ACTIONS | self.THEMES[seed % len(self.THEMES)]
        self.weights = {name: n * r.choice((0.2, 1, 1, 1, 4)) for name, n in actions.items()}
        self.lean = r.uniform(0.2, 0.8)  # how many of the perp orders buy
        self.asleep = r.random() < 0.5  # nobody tends after the end of a market
        self.launch()

    def step(self) -> None:
        """One action. It sends at least one transaction."""
        r, t, sent = self.r, self.t, self.t.sent
        while t.sent == sent:
            self.mint = r.choice(list(self.b.coins))
            self.coin, self.market = self.b.coins[self.mint], self.b.markets.get(t.w.places(self.mint).market)
            ended = self.coin.market != NOBODY and (self.market is None or self.market.status != Status.ACTIVE)
            name, = r.choices(list(self.weights), self.weights.values())
            if ended and r.random() < (0.95 if self.asleep else 0.5):
                name = "finish"
            getattr(self, name)()

    # choices

    def some(self, most: int) -> int:
        """All of it, or one more or less, or any part. Small parts are as likely as large ones."""
        parts = most, most + 1, max(0, most - 1), most // 2, *(int(max(1, most) ** self.r.random()) for _ in range(6))
        return min(MAX, self.r.choice(parts))

    def anybody(self) -> User:
        return self.r.choice(self.t.users)

    def trader(self) -> User | None:
        """Somebody with a portfolio."""
        return self.r.choice([u for u in self.t.users if self.t.folio(u) in self.b.folios] or [None])

    def holders(self) -> list[Pubkey]:
        """The portfolios that have a place in this market."""
        return [key for key, p in self.b.folios.items() if p.in_market(self.t.w.places(self.mint).market)]

    def maybe_tend(self, chance: float) -> list[Step]:
        if self.coin.maker == NOBODY or self.r.random() > chance:
            return []
        return [self.t.tend(self.mint, self.r.choice((0, 0, 0, 0, 1)))]

    # what people do

    def launch(self) -> None:
        r, t = self.r, self.t
        if self.b.coins and self.coin.market == NOBODY:
            user = self.anybody()
            t.do(user.key, t.open(self.mint, user))
        elif len(self.b.coins) < 3:
            if self.b.coins and r.random() < 0.5:
                t.do(t.w.admin, t.set_config(random_terms(r)))
            t.launch(self.anybody(), r.choice((0, 1, 1, 2, 2, 3)) if self.b.coins else r.randrange(3), opens=r.random() < 0.8)

    def buy(self) -> None:
        r, t, b, c = self.r, self.t, self.b, self.coin
        user = self.anybody()
        amounts = [self.some(b.sol[user.id]), self.some(b.sol[user.id] // 10), self.some(c.x // 50)]
        if c.status == 1:
            amounts.append(cl(c.x, c.y - c.y_end, c.y_end) + r.choice((-1, 0, 1)))
        amount, least = r.choice(amounts) if r.random() < 0.97 else r.choice((0, MAX)), 0
        out = b.look(t.buy(user, self.mint, amount)[1])
        if out.error is None and r.random() < 0.2:
            least = out.events[0][2] + r.choice((0, 1))
        t.do(user.key, t.buy(user, self.mint, amount, least), *self.maybe_tend(0.6))

    def sell(self) -> None:
        r, t, b = self.r, self.t, self.b
        user = r.choice([u for u in t.users if b.tokens[u.coins.get(self.mint)]] or t.users)
        held = b.tokens[t.coins_of(user, self.mint)]
        amount, least = self.some(held) if r.random() < 0.97 else r.choice((0, 1, MAX)), 0
        out = b.look(t.sell(user, self.mint, amount)[1])
        if out.error is None and r.random() < 0.2:
            gross = out.events[0][1]
            least = gross - max(gross * self.coin.fee_bps // 10**4, self.coin.min_fee) + r.choice((0, 1))
        front = [t.tend(self.mint, 1)] if self.coin.maker != NOBODY and r.random() < 0.2 else []
        t.do(user.key, *front, t.sell(user, self.mint, amount, least), *self.maybe_tend(0.6))

    def wait(self) -> None:
        self.t.next(self.r.choice((0, 1, 1, 2, 4, self.r.randint(3, 10))))
        back = self.r.choice((0, 0, 1))
        self.t.do(self.t.w.admin, *[self.t.tend(self.mint, back)] * self.r.choice((1, 1, 1, 2)))

    def storm(self, up: bool | None = None) -> None:
        """The richest buys, or the largest holder sells, and the mark follows for a while."""
        r, t, b, c = self.r, self.t, self.b, self.coin
        much = r.uniform(0.05, 1.5)  # of the reserve. The price goes up or down by about (1 + much)^2
        if r.random() < 0.5 if up is None else up:
            user = max(t.users, key=lambda u: b.sol[u.id])
            amounts = [int(c.x * much)]
            if c.status == 1:
                amounts.append(cl(c.x, c.y - c.y_end, c.y_end) - r.choice((1, c.x // 10**4)))  # nearly the whole sale
            step = t.buy(user, self.mint, max(1, min(r.choice(amounts), b.sol[user.id] * 9 // 10)))
        else:
            user = max(t.users, key=lambda u: b.tokens[u.coins.get(self.mint)])
            step = t.sell(user, self.mint, max(1, min(int(c.y * much), b.tokens[t.coins_of(user, self.mint)])))
        t.do(user.key, step)
        back, watched = r.choice((0, 0, 1)), r.random() < 0.4
        for _ in range(r.randint(5, 80)):
            t.next(r.choice((1, 4, 4, 4)))
            mark = b.markets[c.market].markPrice if c.market in b.markets else 0
            t.do(t.w.admin, t.tend(self.mint, back))
            if watched and r.random() < 0.3:
                self.rescue()
            if c.market not in b.markets or b.markets[c.market].markPrice == mark:
                break

    def squeeze(self) -> None:
        """Some people take what they can carry, all on one side, leave only the initial margin, and then the price moves."""
        r, t, b, c = self.r, self.t, self.b, self.coin
        if not self.market or c.maker not in b.folios:
            return
        up = r.random() < 0.6
        buys = up if r.random() < 0.4 else not up
        for user in r.sample(t.users, r.randint(1, 3)):
            if not b.tokens[user.wrapped]:
                continue
            money = min(b.tokens[user.wrapped], r.choice((10**7, c.x // 200, c.x // 1_000)))
            t.do(user.key, *([] if t.folio(user) in b.folios else [t.open_portfolio(user)]), t.deposit(user, t.folio(user), money))
            if t.folio(user) not in b.folios:  # he has no SOL for its rent
                continue
            t.next()
            mark = max(1, b.markets[c.market].markPrice)
            carries = b.folios[t.folio(user)].money * 10**10 // c.im // mark * r.choice((95, 95, 60, 20)) // 100
            t.do(user.key, t.tend(self.mint), t.refresh(t.folio(user)), t.trade(user, self.mint, buys, min(MAX, max(1, carries))))
            if r.random() < 0.8 and (free := b.folios[t.folio(user)].withdrawable):
                t.do(user.key, t.withdraw(user, free))
        self.coin = b.coins[self.mint]
        self.storm(up)
        for folio in r.sample(self.holders(), r.randint(0, len(self.holders()))):
            self.settle(folio)

    def settle(self, folio: Pubkey) -> None:
        """Op 10, and op 12 for a broke portfolio."""
        t = self.t
        if t.do(t.w.admin, t.refresh(folio)).error or self.r.random() < 0.1:
            t.do(t.w.admin, t.liquidate(folio))

    def deposit(self) -> None:
        r, t, b = self.r, self.t, self.b
        user = self.anybody()
        amount = self.some(min(b.tokens[user.wrapped], r.choice((self.coin.x // 10, self.coin.x // 200, 10**9))))
        t.do(user.key, *([] if t.folio(user) in b.folios else [t.open_portfolio(user)]), t.deposit(user, t.folio(user), amount))

    def withdraw(self) -> None:
        r, t, b = self.r, self.t, self.b
        if user := self.trader():
            p = b.folios[t.folio(user)]
            amount = r.choice((p.withdrawable, p.withdrawable + 1, self.some(p.capital)))
            t.do(user.key, *([t.refresh(t.folio(user))] if r.random() < 0.7 else []), t.withdraw(user, amount))

    def refresh(self) -> None:
        if self.b.folios:
            self.t.do(self.t.w.admin, self.t.refresh(self.r.choice(list(self.b.folios))))

    def _order(self, user: User, buys: bool, quantity: int, reduce: bool) -> None:
        """An order as a client sends it, or with something forgotten."""
        r, t, b = self.r, self.t, self.b
        t.next(r.choice((0, 0, 1, 2, 5)))
        folio = b.folios[t.folio(user)]
        front, limit = self.maybe_tend(0.85), 0
        if r.random() < (0.8 if len(folio.positions) > 1 else 0.2):
            front.append(t.refresh(t.folio(user)))
        if r.random() < 0.3:
            out = b.look(*(act for _, act in front), t.trade(user, self.mint, buys, quantity, 0, reduce)[1])
            if out.error is None:
                limit = max(1, out.events[-1][2] + r.choice((-1, 0, 1)))
        t.do(user.key, *front, t.trade(user, self.mint, buys, quantity, limit, reduce))

    def trade(self) -> None:
        r, c, m = self.r, self.coin, self.market
        user = self.trader()
        if not user or not m or c.maker not in self.b.folios:
            return self.deposit()
        carries = self.b.folios[self.t.folio(user)].money * 10**10 // c.im // max(1, m.markPrice)
        for _ in range(4):  # mostly an order that can pass
            buys = r.random() < self.lean
            limit = c.y * (c.max_long if buys else c.max_short) // 10**8
            quantity = max(1, self.some(r.choice((limit, carries, carries, carries // 4))))
            if self.b.look(self.t.tend(self.mint)[1], self.t.trade(user, self.mint, buys, quantity)[1]).error is None:
                break
        self._order(user, buys, quantity if r.random() < 0.98 else MAX, reduce=r.random() < 0.03)

    def close(self) -> None:
        r, b, t = self.r, self.b, self.t
        holders = [u for u in t.users if t.folio(u) in self.holders() and b.folios[t.folio(u)].in_market(self.coin.market).side]
        if not holders or self.coin.maker not in b.folios:
            return
        user = r.choice(holders)
        place = b.folios[t.folio(user)].in_market(self.coin.market)
        held = contracts(place, self.market)
        quantity = r.choice((held, held, held, held + 1, self.some(held))) if r.random() < 0.98 else MAX
        self._order(user, place.side == Side.SHORT, max(1, quantity), reduce=r.random() < 0.85)

    def rescue(self) -> None:
        """What a keeper does: he refreshes everybody, closes the broke, clears dead places, and takes over the weak."""
        r, t, b = self.r, self.t, self.b
        for key in self.holders():
            self.settle(key)
            place = b.folios[key].in_market(self.coin.market)
            if place and place.side and not contracts(place, b.markets[place.market]) and r.random() < 0.7:
                t.do(t.w.admin, t.clear_dead_leg(self.mint, key))
        for key in [key for key, p in b.folios.items() if p.bankrupt and not p.positions and r.random() < 0.3]:
            t.do(t.w.admin, t.close_emptied(key, t.w.admin.pubkey()))
        weak = [key for key in self.holders() if b.folios[key].totalLockedMm < b.folios[key].totalMm]
        strong = [u for u in t.users if t.folio(u) in b.folios and t.folio(u) not in weak]
        if weak and strong:
            loser, keeper = r.choice(weak), max(strong, key=lambda u: b.folios[t.folio(u)].capital)
            size = r.choice((EVERYTHING, EVERYTHING, self.some(b.folios[loser].in_market(self.coin.market).rawBasis)))
            front = *self.maybe_tend(0.9), t.refresh(loser), t.refresh(t.folio(keeper))
            t.do(keeper.key, *front, t.takeover(loser, keeper, self.mint, size))

    def claims(self) -> None:
        r, t = self.r, self.t
        if r.random() < 0.5:
            t.do(t.w.admin, t.claim_protocol(self.mint))
        else:
            who = self.creator() if r.random() < 0.9 else self.anybody()
            t.do(who.key, t.claim_creator(who, self.mint))

    def creator(self) -> User:
        return next(u for u in self.t.users if u.id == self.coin.creator)

    def gift(self) -> None:
        """Money and coins from people who owe nothing."""
        r, t, b, p = self.r, self.t, self.b, self.t.w.places(self.mint)
        user, mover = self.anybody(), t.w.pad.pool_of(self.mint).mover_sol
        amount, coins = self.some(b.tokens[user.wrapped] // 10), t.coins_of(user, self.mint)
        if r.random() < 0.3:
            collects = [t.collect(self.mint)] * r.choice((0, 1, 2))
            t.do(user.key, t.mover_account(user, self.mint), t.give(user, user.wrapped, mover, amount), *collects)
            return
        steps = [t.give(user, user.wrapped, p.sol_vault, amount), t.send(user, p.sol_vault, amount), t.sync(p.sol_vault)]
        if p.maker in b.folios:
            steps.append(t.deposit(user, p.maker, amount))
        if self.market:
            steps += [t.deposit_buffer(user, self.mint, amount), t.deposit_buffer(user, self.mint, amount, cross_margin=True)]
        if r.random() < 0.8:
            t.do(user.key, r.choice(steps))
        else:
            t.given[self.mint] += b.tokens[coins] // 10
            t.do(user.key, t.give(user, coins, p.coin_vault, b.tokens[coins] // 10))

    def move(self) -> None:
        """Somebody brings the coin to Raydium, or collects what came from there."""
        r, t, user = self.r, self.t, self.anybody()
        front = [t.tend(self.mint, 1)] if self.coin.maker != NOBODY and r.random() < 0.5 else []
        if not t.w.has_raydium or r.random() < 0.2:
            t.do(user.key, t.collect(self.mint))
        elif self.coin.aside or r.random() < 0.1:
            t.do(user.key, *front, *t.migrate(user, self.mint))

    def late(self) -> None:
        """Raydium has taken no pool for a week. What waits goes into the coin's own pool in parts."""
        r, t = self.r, self.t
        if self.coin.aside and r.random() < 0.5:
            t.next(max(0, self.coin.ended + PATIENCE + r.randint(-2, 1) - t.w.slot))
        for _ in range(r.choice((1, 2, 5))):
            if self.coin.aside or r.random() < 0.1:
                t.do(t.w.admin, t.keep(self.mint))
                t.next(PAUSE + r.randint(-1, 1))

    def roles(self) -> None:
        t = self.t
        who = self.r.choice((self.creator(), self.creator(), self.anybody()))
        t.do(who.key, t.offer(who, self.mint, self.anybody().id))
        who = self.anybody()
        t.do(who.key, t.accept(who, self.mint))

    def odd(self) -> None:
        """Calls that no client makes."""
        r, t, b, p = self.r, self.t, self.b, self.t.w.places(self.mint)
        user = self.trader()
        line = Ask(True, False, 0, self.coin.market_id, 1, 1, 1, 0)
        steps = [(t.w.admin, t.quote(self.mint, encode_request(1, [line] * r.choice((0, 1, 1, 2)))))]
        steps.append((t.users[0].key, t.open(self.mint, t.users[0])))
        live = [key for key, m in b.markets.items() if m.status == Status.ACTIVE]
        if user and p.maker in b.folios:
            for n in range(1, 1 + len(live)):
                orders = {key: Order(r.random() < 0.5, 1_000, 10**6) for key in r.sample(live, n)}
                steps.append((user.key, t.trades(user, self.mint, orders)))
        signer, step = r.choice(steps)
        t.do(signer, step)

    def forget(self) -> None:
        """Nobody comes for a week."""
        r, t = self.r, self.t
        if r.random() < 0.5:
            self.squeeze()
        t.next(MAX_STALENESS + r.randint(-1, 2))
        if self.market:
            t.do(t.w.admin, t.start_wind_down(self.mint))

    def finish(self) -> None:
        """One of the steps that end a market, or start it again. Mostly one that works."""
        r, t, b, p = self.r, self.t, self.b, self.t.w.places(self.mint)
        steps = [t.open(self.mint, self.anybody())] + ([] if self.asleep else [t.tend(self.mint, r.choice((0, 1)))])
        steps += [t.close_emptied(key, t.w.admin.pubkey()) for key, folio in b.folios.items() if folio.bankrupt]
        if self.market:
            steps += [t.resolve(self.mint), t.close_market(self.mint)]
            for key in self.holders():
                place = b.folios[key].in_market(p.market).place
                steps += [t.refresh(key), t.liquidate(key), t.clear_dead_leg(self.mint, key)]
                steps.append(t.claim_resolved(self.mint, key, place))
        t.next(r.choice((0, 1)))
        steps = [step for step in steps if b.look(step[1]).error is None or r.random() < 0.1]
        if steps:
            step = r.choice(steps)
            payer = next((u for u in t.users if u.id == step[0].accounts[0].pubkey), None)
            t.do(payer.key if payer else t.w.admin, step)


# direct tests


def with_long(terms: ConfigTerms = ConfigTerms(), quantity: int = 40_000_000, **options) -> tuple[Twin, User, Pubkey]:
    """A coin, and a user who is long with the vault on the other side. Everything is up to date."""
    t = Twin(terms, **options)
    ann = t.user(10**13)
    mint = t.launch(ann)
    t.do(ann.key, t.buy(ann, mint, 5 * SOL), t.open_portfolio(ann), t.deposit(ann, t.folio(ann), 10**10))
    t.next()
    assert t.do(ann.key, t.tend(mint), t.trade(ann, mint, True, quantity)).error is None
    t.wait_and_tend(mint, 20)
    return t, ann, mint


def test_config_terms() -> None:
    """`set_config` takes and refuses the same terms, also one step beside every edge, and with a raise beyond 64 bits."""
    r, t, answers = Random(5), Twin(), Counter()
    names = [f.name for f in fields(ConfigTerms) if f.name != "tiers"]
    for _ in range(600):
        terms = random_terms(r)
        if r.random() < 0.2:
            terms = replace(terms, x0=10**15, y0=terms.sale + r.randint(1, 10**11))
        for _ in range(r.randint(0, 2)):
            step = r.choice((-1, 1, 1, r.randint(-10**6, 10**6), 2**r.randrange(64)))
            if r.random() < 0.6:
                name = r.choice(names)
                terms = replace(terms, **{name: getattr(terms, name) + step})
                if name in ("sale", "lp", "out") and r.random() < 0.8:
                    terms = replace(terms, stock=SUPPLY - terms.sale - terms.lp - terms.out)
            else:
                n, name, tiers = r.randrange(3), r.choice([f.name for f in fields(Tier)]), list(terms.tiers)
                tiers[n] = replace(tiers[n], **{name: getattr(tiers[n], name) + step})
                terms = replace(terms, tiers=tuple(tiers))
        numbers = *(getattr(terms, name) for name in names), *(n for tier in terms.tiers for n in astuple(tier))
        if all(0 <= n <= MAX for n in numbers):
            answers[t.do(t.w.admin, t.set_config(terms)).error] += 1
    assert answers.keys() == {None, Err.PARAMS, OVERFLOW} and min(answers.values()) > 10, answers


def test_rise_that_waits() -> None:
    """Ann's long is as old as the coin. The mark waits where the long would be more than 12% of the coins that the curve has at that price,
    and goes on when she closes a part of it."""
    t = Twin()
    ann, whale = t.user(10**13), t.user(10**13)
    mint, marks = t.launch(whale), []
    t.do(whale.key, t.buy(whale, mint, SOL))
    t.do(ann.key, t.open_portfolio(ann), t.deposit(ann, t.folio(ann), 10**10))
    t.wait_and_tend(mint, 3)
    assert t.do(ann.key, t.tend(mint), t.trade(ann, mint, True, 10**12)).error is None
    for amount in 90 * SOL, 140 * SOL:
        assert t.do(whale.key, t.buy(whale, mint, amount)).error is None
    for _ in range(3):
        t.wait_and_tend(mint, 400)
        coin = t.b.coins[mint]
        assert 0.115 < coin.longs * SU / isqrt(coin.x * coin.y * 10**10 // coin.mark) <= 0.12
        marks.append(coin.mark)
        steps = t.tend(mint), t.refresh(t.folio(ann)), t.trade(ann, mint, False, coin.longs // 10, reduce=True)
        assert t.do(ann.key, *steps).error is None
    assert marks == sorted(set(marks)) and marks[-1] < exit_price(coin, coin.x, coin.y)
    assert t.do(ann.key, t.trade(ann, mint, False, t.b.coins[mint].longs, reduce=True)).error is None
    mark_follows(t, mint)


def test_rise_with_an_old_short() -> None:
    """Ben's short is as old as the coin, and after the rise it is more than 12% of the curve's coins. That holds nothing back. What he owes
    does, until somebody collects it: then the mark goes on, and as soon as it is there he can close. A part of it costs him less than the
    mark, as far as Core's band goes, and all of it costs the mark."""
    t = Twin()
    ben, whale = t.user(10**13), t.user(10**13)
    mint = t.launch(whale)
    t.do(whale.key, t.buy(whale, mint, SOL))
    t.do(ben.key, t.open_portfolio(ben), t.deposit(ben, t.folio(ben), 10**12))
    t.wait_and_tend(mint, 3)
    assert t.do(ben.key, t.tend(mint), t.trade(ben, mint, False, 10**12)).error is None
    for amount in 90 * SOL, 140 * SOL:
        assert t.do(whale.key, t.buy(whale, mint, amount)).error is None
    t.wait_and_tend(mint, 400)
    waits = t.b.coins[mint].mark
    t.wait_and_tend(mint, 5)
    assert t.b.coins[mint].mark == waits
    for _ in range(600):
        t.next(4)
        assert t.do(ben.key, t.refresh(t.folio(ben)), t.tend(mint)).error is None
    coin = t.b.coins[mint]
    assert waits * 10 < coin.mark == exit_price(coin, coin.x, coin.y) and coin.shorts * SU * 100 > coin.y * 12
    folio, prices = t.folio(ben), []
    while left := t.b.coins[mint].shorts:
        quantity = left if prices else max(left // 10, 10**6)
        assert t.do(ben.key, t.refresh(folio), t.trade(ben, mint, True, quantity, reduce=True)).error is None
        prices.append(t.b.coins[mint].answer_price)
    least = cl(coin.mark, 10**4 - coin.im + coin.mm, 10**4)
    assert prices[0] == cl(least, 10**4 + coin.spread_bps, 10**4) and prices[1] > prices[0], (prices, coin.mark)


def test_longs_that_core_closes() -> None:
    """A market ends while users are long. The vault then sells the coins that it held for them. If they are short, it buys those back that
    it had sold for them."""

    def forgotten(t: Twin, mint: Pubkey) -> None:
        """Nobody comes for a week, and Core closes both sides."""
        t.next(MAX_STALENESS + 1)
        folios = [t.w.places(mint).maker, t.folio(ann)]
        for step in (t.start_wind_down(mint), *map(t.refresh, folios), *(t.clear_dead_leg(mint, folio) for folio in folios)):
            assert t.do(ann.key, step).error is None

    # The coin account knows only half of them. No story leads there: the vault always has the coins of every open long
    t, ann, mint = with_long()
    forgotten(t, mint)
    t.put_coin(mint, stock=t.b.coins[mint].net_long * SU // 2)
    assert t.do(ann.key, t.tend(mint)).error is None
    assert (t.b.coins[mint].net_long, t.b.coins[mint].stock) == (0, 0)

    # Nobody ever paid into the market, so nothing is left in it and it can be closed without `tend`. The next `tend` or `open` does that,
    # whichever comes first
    for first, buys in product(("tend", "open"), (True, False)):
        t = Twin()
        ann = t.user(10**13)
        mint = t.launch(ann)
        t.do(ann.key, t.open_portfolio(ann), t.deposit(ann, t.folio(ann), 10**10), t.deposit(ann, t.w.places(mint).maker, 10**10))
        t.next()
        assert t.do(ann.key, t.tend(mint), t.trade(ann, mint, buys, 40_000_000)).error is None
        forgotten(t, mint)
        t.next()
        for step in t.resolve(mint), t.close_market(mint):
            assert t.do(ann.key, step).error is None
        coin = t.b.coins[mint]
        assert (coin.net_long, coin.net_short) == ((40_000_000, 0) if buys else (0, 40_000_000))
        assert t.do(ann.key, t.tend(mint) if first == "tend" else t.open(mint, ann)).error is None
        new = t.b.coins[mint]
        assert new.net_long == new.net_short == 0
        assert new.stock - coin.stock == (-40_000_000 * SU if buys else coin.back(40_000_000))
        assert t.do(ann.key, t.open(mint, ann), t.tend(mint)).error is None


def test_shorts_at_the_end_of_the_sale() -> None:
    """The vault buys its coins back while the curve has fewer of them left. It takes all but one unit, so that somebody can still end the
    sale."""
    t, ann, mint = with_long()
    ben = t.user(10**13)
    t.do(ben.key, t.open_portfolio(ben), t.deposit(ben, t.folio(ben), 10**10))
    assert t.do(ben.key, t.tend(mint), t.trade(ben, mint, False, 10**8)).error is None
    all_, *_ = t.b.coins[mint].bought(90 * SOL)
    assert t.do(ann.key, t.buy(ann, mint, all_ - MILLI)).error is None
    t.next(MAX_STALENESS + 1)
    before = t.b.coins[mint]
    assert t.do(ann.key, t.start_wind_down(mint), t.tend(mint)).error is None
    coin = t.b.coins[mint]
    assert 0 < coin.stock - before.stock < before.net_short * SU and coin.y == coin.y_end + 1
    assert t.do(ann.key, t.buy(ann, mint, MILLI)).error is None and t.b.coins[mint].status == 2


def test_vault_without_contracts() -> None:
    """Ann goes broke, and Core cuts the other side in half. The vault had one contract there, now it has a unit and no contract. No order
    is filled until `tend` clears it (Core op 13). Then everybody else can close: "whoever is in can always get out" (SPEC 4)."""
    t = Twin()
    ann, ben, cat, whale = t.user(10**10), t.user(10**10), t.user(10**10), t.user(10**12)
    mint, size = t.launch(whale), 20_000_000
    p = t.w.places(mint)
    t.do(whale.key, t.buy(whale, mint, 50 * SOL))
    t.next()
    t.do(whale.key, t.tend(mint), t.deposit(whale, p.maker, 10 * SOL))
    for user, buys, quantity in (ann, True, size), (cat, False, 2 * size - 1), (ben, True, size):
        t.do(user.key, t.open_portfolio(user), t.deposit(user, t.folio(user), 5 * SOL))
        assert t.do(user.key, t.trade(user, mint, buys, quantity)).error is None
    t.do(ann.key, t.withdraw(ann, t.b.folios[t.folio(ann)].withdrawable))
    t.do(whale.key, t.sell(whale, mint, t.b.tokens[whale.coins[mint]] * 6 // 10))
    while t.do(ann.key, t.tend(mint), t.refresh(t.folio(ann))).error is None:
        t.next(2)
    t.do(ann.key, t.tend(mint))
    assert t.do(ben.key, t.liquidate(t.folio(ann))).error is None
    m, (place, *_) = t.b.markets[p.market], t.b.folios[p.maker].positions
    assert (m.oiShort, m.rawBasisShort, place.rawBasis, contracts(place, m)) == (size, 2 * size, 1, 0)
    assert t.do(ben.key, t.trade(ben, mint, False, size, reduce=True)).error == Err.STALE
    t.wait_and_tend(mint, 60)
    assert not any(place.rawBasis for place in t.b.folios[p.maker].positions)
    assert t.do(ben.key, t.tend(mint), t.trade(ben, mint, False, size, reduce=True)).error is None


def test_shorts_without_a_long() -> None:
    """The only long goes broke, and Ben's short is left with units and no contract. Nobody can go long, and the market's buffer waits,
    until somebody has cleared it with Core's op 13."""
    t = Twin()
    ann, ben, whale = t.user(10**11), t.user(10**11), t.user(10**13)
    mint = t.launch(whale)
    p = t.w.places(mint)
    t.do(whale.key, t.buy(whale, mint, 50 * SOL))
    t.wait_and_tend(mint, 100)
    for user, buys, quantity in (ben, False, 10**7), (ann, True, 10**10):
        t.do(user.key, t.open_portfolio(user), t.deposit(user, t.folio(user), 5 * SOL))
        assert t.do(user.key, t.tend(mint), t.trade(user, mint, buys, quantity)).error is None
    t.do(ann.key, t.withdraw(ann, t.b.folios[t.folio(ann)].withdrawable))
    assert t.do(whale.key, t.tend(mint, 1), t.sell(whale, mint, t.b.tokens[whale.coins[mint]] * 9 // 10)).error is None
    while t.do(ann.key, t.tend(mint), t.refresh(t.folio(ann))).error is None:
        t.next(2)
    t.do(ann.key, t.tend(mint))
    assert t.do(ben.key, t.liquidate(t.folio(ann))).error is None

    left = t.b.markets[p.market].bankruptcyBuffer
    t.wait_and_tend(mint, 200)
    m = t.b.markets[p.market]
    assert (m.status, m.oiShort, m.rawBasisShort, m.bankruptcyBuffer) == (Status.ACTIVE, 0, 10**7, left) and left > FIRST_MONEY
    order = t.deposit(ann, t.folio(ann), SOL), t.tend(mint), t.trade(ann, mint, True, 10**7)
    assert t.do(ann.key, *order).error == OVERFLOW
    assert t.do(whale.key, t.refresh(t.folio(ben)), t.clear_dead_leg(mint, t.folio(ben))).error is None
    assert t.do(ann.key, *order).error is None


def test_price_of_nothing() -> None:
    """A coin whose price is less than the smallest unit cannot be sold short. No story leads there, the first price is at least 10^4."""
    t = Twin()
    ann = t.user(10**13)
    mint = t.launch(ann)
    t.do(ann.key, t.buy(ann, mint, 5 * SOL), t.open_portfolio(ann), t.deposit(ann, t.folio(ann), 10**10))
    t.wait_and_tend(mint, 3)
    t.put_coin(mint, x=10)
    assert t.do(ann.key, t.trade(ann, mint, False, 1_000)).error == Err.LIMIT


def with_both_sides() -> tuple[Twin, User, User, Pubkey]:
    """A coin with the default terms and 0.6 SOL of spot money. Ben is short 0.003 SOL, then Ann takes the largest long. Ben must
    still be able to close: "whoever is in can always get out" (SPEC 4)."""
    t = Twin()
    ann, ben, whale = (t.user(10**11) for _ in range(3))
    mint = t.launch(whale)
    t.do(whale.key, t.buy(whale, mint, 600 * MILLI))
    for user, buys, quantity in (ben, False, 10**7), (ann, True, 10**10):
        t.do(user.key, t.open_portfolio(user), t.deposit(user, t.folio(user), SOL))
        t.wait_and_tend(mint, 3)
        assert t.do(user.key, t.tend(mint), t.trade(user, mint, buys, quantity)).error is None
    t.wait_and_tend(mint, 10)
    return t, ann, ben, mint


def small_side_closes(t: Twin, ben: User, mint: Pubkey) -> None:
    vault = t.b.folios[t.w.places(mint).maker]
    error = t.do(ben.key, t.tend(mint), t.refresh(t.folio(ben)), t.trade(ben, mint, True, 10**7, reduce=True)).error
    coin = t.b.coins[mint]
    assert error is None, f"error {error}, the vault had {vault.money} in Core, and must have {must(coin, coin.mark)}"


def test_small_side_after_a_large_trade() -> None:
    """When Ben closes, the vault's position grows, and Core wants its initial margin. Ann's own trade moved the price by 3%, and the vault
    has nothing to spare."""
    t, ann, ben, mint = with_both_sides()
    small_side_closes(t, ben, mint)


def test_small_side_after_tend() -> None:
    """Ann closes a tenth, and three quarters of the claim are not in the SOL vault. Step 8 of `tend` still leaves the initial margin of
    the larger side in Core, not only that of the net position."""
    t, ann, ben, mint = with_both_sides()
    held = contracts(t.b.folios[t.folio(ann)].positions[0], t.b.markets[t.w.places(mint).market])
    assert t.do(ann.key, t.tend(mint), t.trade(ann, mint, False, held // 10, reduce=True)).error is None
    small_side_closes(t, ben, mint)


def test_price_that_the_vault_cannot_pay() -> None:
    """Ann holds the largest position. A trade on the other side gets the curve's price, which is better than the mark, as long as the vault
    has the difference above its margin. If it has less, the trade is filled at the mark, and the margin stays."""
    for buys in True, False:
        t = Twin()
        ann, ben, whale = (t.user(10**11) for _ in range(3))
        mint = t.launch(whale)
        p = t.w.places(mint)
        t.do(whale.key, t.buy(whale, mint, 600 * MILLI))
        for user in ann, ben:
            t.do(user.key, t.open_portfolio(user), t.deposit(user, t.folio(user), SOL))
        t.wait_and_tend(mint, 3)
        assert t.do(ann.key, t.tend(mint), t.trade(ann, mint, not buys, 10**10)).error is None
        for poor in False, True:
            t.wait_and_tend(mint, 10)
            coin, maker = t.b.coins[mint], t.b.folios[p.maker]
            assert coin.mark == exit_price(coin, coin.x, coin.y)
            if poor:  # the vault has the initial margin of Ann's side and nothing more
                t.put_vault(mint, maker.capital - maker.money + must(coin, coin.mark), maker.positions[0])
            assert t.do(ben.key, t.trade(ben, mint, buys, 10**6)).error is None
            price, coin = t.b.coins[mint].answer_price, t.b.coins[mint]
            at_mark = cl(coin.mark, 10**4 + coin.spread_bps, 10**4) if buys else fl(coin.mark, 10**4 - coin.spread_bps, 10**4)
            assert price == at_mark if poor else (price < at_mark if buys else price > at_mark), (buys, poor, price, at_mark)
            assert t.b.folios[p.maker].money >= must(coin, coin.mark)


def mark_follows(t: Twin, mint: Pubkey) -> None:
    t.wait_and_tend(mint, 400)
    coin, mark = t.b.coins[mint], t.b.markets[t.w.places(mint).market].markPrice
    exit_ = exit_price(coin, coin.x, coin.y)
    assert mark == exit_, f"mark {mark}, exit price {exit_}, the vault could spare {t.b._spare(coin)}"


def test_price_that_stops() -> None:
    """While the vault has money, the mark follows the exit price, also with the largest step that a tier may have. Step 4 of `tend` pays
    nothing while no more than a sixteenth of the target is missing, and the rest is enough for a step."""
    tier = Tier(im=10_000, mm=6_000, liq=0, step=500, max_long=100, max_short=100)
    t = Twin(replace(ConfigTerms(), tiers=(tier,) * 3))
    ann, whale = t.user(10**14), t.user(10**14)
    mint = t.launch(whale)
    for amount in 90 * SOL, 1000 * SOL:
        t.do(whale.key, t.buy(whale, mint, amount))
    t.do(ann.key, t.open_portfolio(ann), t.deposit(ann, t.folio(ann), 10**12))
    t.wait_and_tend(mint, 3)
    assert t.do(ann.key, t.trade(ann, mint, True, 10**10)).error is None
    t.do(whale.key, t.buy(whale, mint, t.b.coins[mint].x))
    mark_follows(t, mint)


def test_short_in_a_crash() -> None:
    """Ann is short up to the limit, and the only holder sells all his coins at once, behind a `tend` that took everything out of Core that
    can be missed. The mark follows as far as the vault has money. When she closes a half, less has to stay in Core, and it goes on."""
    t, shares = Twin(), []
    ann, whale = t.user(10**12), t.user(10**12)
    mint = t.launch(whale)
    t.do(whale.key, t.buy(whale, mint, 79 * SOL))
    t.do(ann.key, t.open_portfolio(ann), t.deposit(ann, t.folio(ann), 10**10))
    t.wait_and_tend(mint, 3)
    assert t.do(ann.key, t.tend(mint), t.trade(ann, mint, False, 10**12)).error is None
    t.wait_and_tend(mint, 5)
    first = t.b.coins[mint].mark
    assert t.do(whale.key, t.tend(mint, 1), t.sell(whale, mint, t.b.tokens[whale.coins[mint]])).error is None
    while not shares or shares[-1] < 1:
        t.wait_and_tend(mint, 120)
        coin = t.b.coins[mint]
        shares.append((first - coin.mark) / (first - exit_price(coin, coin.x, coin.y)))
        assert t.do(ann.key, t.refresh(t.folio(ann)), t.trade(ann, mint, True, coin.shorts // 2, reduce=True)).error is None
    assert 0.5 < shares[0] < 0.95 and len(shares) == 2, shares


def test_nine_coins() -> None:
    """One portfolio has room for eight markets. All of them trade together, and the ninth is refused."""
    t = Twin()
    ann, whale = t.user(10**13), t.user(10**13)
    mints = [t.launch(whale, tier=i % 3) for i in range(9)]
    for mint in mints:
        t.do(whale.key, t.buy(whale, mint, 10 * SOL))
    t.do(ann.key, t.open_portfolio(ann), t.deposit(ann, t.folio(ann), 10**11))
    t.next()
    errors = [t.do(ann.key, t.tend(mint), t.refresh(t.folio(ann)), t.trade(ann, mint, i % 2 == 0, 10**7)).error
              for i, mint in enumerate(mints)]
    assert errors == [None] * 8 + ["InvalidArgument"], errors


def test_loss_that_is_not_booked() -> None:
    """Steps 4 and 5 count a loss before Core has booked it, as far as no unpaid gain covers it."""
    for gain in 0, 300 * MILLI, 10**10:
        t, ann, mint = with_long()
        maker = t.b.folios[t.w.places(mint).maker]
        place, = maker.positions
        t.put_vault(mint, maker.capital, replace(place, entryK=place.entryK + 10**10 * 50 * MILLI // place.rawBasis, posPnl=gain))
        t.next()
        assert t.do(ann.key, t.tend(mint)).error is None


def test_broke_vault() -> None:
    """If the vault's portfolio is broke, `tend` fails until somebody sends Core op 12. Then its account can be closed and made
    again."""
    t, ann, mint = with_long()
    p = t.w.places(mint)
    place, = t.b.folios[p.maker].positions
    t.put_vault(mint, 0, replace(place, entryK=place.entryK + 10**10 * 90 * MILLI // place.rawBasis))
    t.put_tokens(p.sol_vault, 0)
    t.next()
    assert t.do(ann.key, t.tend(mint)).error == CoreErr.INSUFFICIENT_MARGIN
    for step in (t.liquidate(p.maker), t.close_emptied(p.maker, ann.id), t.tend(mint), t.open(mint, ann), t.tend(mint)):
        assert t.do(ann.key, step).error is None
        t.next()


def test_wallet_with_too_little() -> None:
    """A wallet is empty, or it has the rent of an account without data. Otherwise the transaction is refused as a whole."""
    t = Twin()
    ann, ben = t.user(SOL), t.user(0)
    mint = t.launch(ann)
    vault, buy = t.w.places(mint).sol_vault, t.buy(ben, mint, MILLI)
    for left, error in (rent(0) - 1, POOR), (1, POOR), (rent(0), None):
        rest = t.b.sol[ben.id] - MILLI - t.b.terms.min_fee - left
        assert t.do(ben.key, buy, t.send(ben, vault, rest)).error == error, left
    for left, error in (rent(0) - 1, POOR), (0, None):
        assert t.do(ben.key, t.send(ben, vault, rent(0) - left)).error == error, left


def test_move_without_money() -> None:
    """What waits for Raydium belongs to nobody in the sale. If the SOL vault had less, nothing would move, and nobody could sell."""
    t = Twin()
    ann = t.user(200 * SOL)
    mint = t.launch(ann)
    assert t.do(ann.key, t.buy(ann, mint, 90 * SOL)).error is None
    vault, aside = t.w.places(mint).sol_vault, t.b.coins[mint].aside
    sale = t.sell(ann, mint, 1_000_000 * COIN)
    t.put_tokens(vault, aside - 1)
    assert [t.do(ann.key, *steps).error for steps in (t.migrate(ann, mint), [sale])] == [Err.CASH] * 2
    t.put_tokens(vault, aside)
    assert t.do(ann.key, sale).error == Err.CASH
    if t.w.has_raydium:
        assert t.do(ann.key, *t.migrate(ann, mint)).error is None
        assert t.b.tokens[vault] == 0
    t.put_tokens(vault, SOL)
    assert t.do(ann.key, sale).error is None


def test_keep_in_parts() -> None:
    """Each part is a 512th of the pool at most, and comes 50 slots after the last one. Raydium may still take the rest. At the end nothing
    waits, and the pool has all of it."""
    terms = ConfigTerms()
    small = replace(terms, lp=terms.lp + terms.out * 4 // 5, out=terms.out - terms.out * 4 // 5)
    for moved in range(1 + Twin().w.has_raydium):
        t = Twin(small)
        ann = t.user(200 * SOL)
        mint = t.launch(ann)
        assert t.do(ann.key, t.buy(ann, mint, 90 * SOL)).error is None
        sold_out, keep, parts = t.b.coins[mint], t.keep(mint), 0
        t.next(PATIENCE)
        while (before := t.b.coins[mint]).aside:
            assert t.do(ann.key, keep).error is None
            coin = t.b.coins[mint]
            assert 0 < (coin.x - before.x) * PART <= before.x and 0 < (coin.y - before.y) * PART <= before.y
            if coin.aside:
                assert t.do(ann.key, keep).error == Err.EARLY
                t.next(PAUSE - 1)
                assert t.do(ann.key, keep).error == Err.EARLY
                t.next()
            parts += 1
            if moved and parts == 3:
                assert t.do(ann.key, *t.migrate(ann, mint)).error is None
                break
        assert (coin.out == 0) == (not moved) and t.do(ann.key, keep).error == Err.MOVED
        if not moved:
            assert (coin.x, coin.y) == (sold_out.x + sold_out.aside, sold_out.y + sold_out.out) and parts > 10


def test_coins_that_stay() -> None:
    """Who buys behind net shorts, before the mark has followed, leaves the coins to the vault that this may cost it. So does who ends the
    sale."""
    for amount in 10 * SOL, 90 * SOL:
        t = Twin()
        ann, ben = t.user(200 * SOL), t.user(10 * SOL)
        mint = t.launch(ann)
        t.do(ann.key, t.buy(ann, mint, 40 * SOL))
        t.do(ben.key, t.open_portfolio(ben), t.deposit(ben, t.folio(ben), 5 * SOL))
        t.next()
        assert t.do(ben.key, t.tend(mint), t.trade(ben, mint, False, 10**8)).error is None
        t.wait_and_tend(mint, 20)
        before, had = t.b.coins[mint], t.b.tokens[t.coins_of(ann, mint)]
        _, gets, kept = before.bought(amount)
        assert kept and t.do(ann.key, t.buy(ann, mint, amount, gets + 1)).error == Err.SLIPPAGE
        assert t.do(ann.key, t.buy(ann, mint, amount, gets)).error is None
        coin = t.b.coins[mint]
        assert (t.b.tokens[ann.coins[mint]] - had, coin.others - before.others) == (gets, gets)
        assert coin.stock >= before.stock + kept and (coin.status == 2) == (amount > 80 * SOL)
        # nothing stays with the vault once the mark has followed
        for _ in range(80):
            t.next(4)
            assert t.do(ann.key, t.tend(mint), t.refresh(t.folio(ben))).error is None
        coin = t.b.coins[mint]
        assert coin.mark == coin.exit() and not coin.bought(SOL // 20)[2]


def test_last_coins() -> None:
    """What stays with the vault is rounded up, and that can be more than a few last coins are. Who buys them gets one unit, and the sale
    ends."""
    t = Twin()
    ann, ben = t.user(200 * SOL), t.user(10 * SOL)
    mint = t.launch(ann)
    t.do(ann.key, t.buy(ann, mint, 60 * SOL))
    t.do(ben.key, t.open_portfolio(ben), t.deposit(ben, t.folio(ben), 5 * SOL))
    t.next()
    assert t.do(ben.key, t.tend(mint), t.trade(ben, mint, False, 10**8)).error is None
    all_, *_ = t.b.coins[mint].bought(90 * SOL)
    assert t.do(ann.key, t.buy(ann, mint, all_ - 60)).error is None  # what is left now costs 60 lamports
    coin = t.b.coins[mint]
    # with so many net shorts the exit price is a unit higher behind the purchase, and that is worth more than these coins
    t.put_coin(mint, net_short=next(n for n in range(coin.net_short, 0, -1) if replace(coin, net_short=n).bought(SOL)[1] == 1))
    assert t.do(ann.key, t.buy(ann, mint, SOL, 2)).error == Err.SLIPPAGE
    assert t.do(ann.key, t.buy(ann, mint, SOL, 1)).error is None and t.b.coins[mint].status == 2


def history(seed: int, steps: int) -> bool:
    start, at, h = time(), 0, None
    try:
        h = History(seed)
        for at in range(1, steps + 1):
            h.step()
        what = "ok"
    except Exception as problem:
        what = f"FAILED at step {at}: {problem}"
        if not isinstance(problem, AssertionError):
            traceback.print_exc()
    size = f"{h.t.sent} transactions, {len(h.b.coins)} coins, " if h else ""
    print(f"seed {seed}, {steps} steps, {size}{time() - start:.0f} s: {what}", flush=True)
    return what == "ok"


def test_histories() -> None:
    """The last seeds and the tests above are enough to see every condition true and false."""
    failed = [seed for seed in (*range(20), 21, 44, 52, 98, 104, 119, 143, 194, 260) if not history(seed, 120)]
    assert not failed, f"seeds {failed}"


def table() -> list[str]:
    """Prints what was seen. Returns the conditions that never were both, true and false."""
    print("\nrefused:", ", ".join(f"{error}: {n}" for error, n in sorted(REFUSED.items(), key=str)))
    print(f"\n{'condition':72}{'true':>9}{'false':>9}")
    names = sorted({name for name, _ in SEEN})
    for name in names:
        print(f"{name:72}{SEEN[name, True]:9}{SEEN[name, False]:9}")
    return [name for name in names if not (SEEN[name, True] and SEEN[name, False])]


def main() -> bool:
    if len(sys.argv) > 1:
        first, number, steps = map(int, sys.argv[1:])
        good = [history(seed, steps) for seed in range(first, first + number)]
        table()
        return all(good)
    good = True
    for name, test in [(n, f) for n, f in globals().items() if n.startswith("test_")]:
        try:
            test()
            print(f"{name}: ok", flush=True)
        except Exception as problem:
            good = False
            print(f"{name}: FAILED: {problem}", flush=True)
            traceback.print_exc()
    if missing := table():
        print("\nFAILED: never both:", ", ".join(missing))
    return good and not missing


if __name__ == "__main__":
    sys.exit(not main())
