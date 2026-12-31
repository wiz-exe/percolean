"""Writes sdk/test/vectors.json: what both real programs did in LiteSVM. The tests of the SDK compute the same and compare.

    .venv/Scripts/python.exe tests/vectors.py                    the file of the SDK
    .venv/Scripts/python.exe tests/vectors.py seed other.json    other random histories; the tests read them with VECTORS=other.json

    network         the programs and the fixed accounts
    addresses       keys, and the addresses that follow from them
    records         accounts, and the fields that tests/lib reads in them
    instructions    for every builder of the SDK its arguments, and the instruction that a program has accepted
    stories         histories. All accounts of both programs before and after every transaction, also after refused ones

A number that is a bigint in TypeScript is written "12n", a key in base58, bytes as {"hex": "00"}. Everything comes from fixed seeds:
the same programs give the same file.
"""
from __future__ import annotations

import json
import random
import sys
from collections import Counter
from dataclasses import fields
from pathlib import Path
from struct import unpack_from
from typing import Any, Sequence

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.instruction import Instruction  # noqa: E402
from solders.keypair import Keypair  # noqa: E402
from solders.pubkey import Pubkey  # noqa: E402

from lib import core as c  # noqa: E402
from lib import keeper  # noqa: E402
from lib.core import TOKEN_PROGRAM, Dex, Market, Portfolio, Side, markets_of  # noqa: E402
from lib.pad import Coin, Config, ConfigTerms, Err, Event  # noqa: E402
from lib.world import COIN, ROOT, SU, USD, Reply, User, World  # noqa: E402

OUT = ROOT / "sdk/test/vectors.json"
ATA_PROGRAM = Pubkey.from_string("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL")
METADATA_PROGRAM = Pubkey.from_string("metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s")
EXAMPLES = 3  # of each instruction


# how it is written


def big(n: int) -> str:
    return f"{n}n"


def plain(value: Any) -> Any:
    if isinstance(value, Small):
        return int(value)
    if isinstance(value, bool) or value is None:
        return value
    if isinstance(value, bytes):
        return {"hex": value.hex()}
    if isinstance(value, dict):
        return {k: plain(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [plain(v) for v in value]
    return big(value) if isinstance(value, int) else str(value)


class Small(int):
    """A number that is no bigint in TypeScript."""


def camel(name: str) -> str:
    head, *rest = name.split("_")
    return head + "".join(x.capitalize() for x in rest)


class Tape:
    """Account bytes, each version once. A later version of an account is written as the words that have changed."""

    def __init__(self) -> None:
        self.blobs: list = []
        self.known: dict[bytes, int] = {}
        self.latest: dict[Pubkey, bytes] = {}

    def put(self, address: Pubkey, data: bytes | None) -> int | None:
        if data is None:
            return None
        if data not in self.known:
            self.known[data] = len(self.blobs)
            old = self.latest.get(address, b"")
            if len(old) == len(data):
                changed = [at for at in range(0, len(data), 8) if old[at:at + 8] != data[at:at + 8]]
                self.blobs.append([self.known[old], *(x for at in changed for x in (at, data[at:at + 8].hex()))])
            else:
                self.blobs.append(data.hex())
        self.latest[address] = data
        return self.known[data]


# the arguments that made an instruction


def _terms(data: bytes) -> dict:
    n = unpack_from("<30Q", data, 1)
    names = [camel(f.name) for f in fields(ConfigTerms) if f.name != "tiers"]
    tier = "im", "mm", "liq", "step", "maxLong", "maxShort"
    return dict(zip(names, n)) | {"tiers": [dict(zip(tier, n[at:at + 6])) for at in (12, 18, 24)]}


def _u64(data: bytes, at: int = 1) -> int:
    return unpack_from("<Q", data, at)[0]


def _order(data: bytes) -> dict:
    lines = [unpack_from("<BBQQ", data, at) for at in range(1, len(data), 18)]
    (reduce, buys, quantity, limit), = (line for line in lines if line[2])
    return {"buys": bool(buys), "quantity": quantity, "limit": limit, "reduce": bool(reduce)}


def _spot(k: list, d: bytes, mint: dict) -> dict:
    return {"user": k[0], "mint": k[7], "usdc": k[2], "coins": k[3], "amount": _u64(d), "least": _u64(d, 9)}


def _taken(k: list, d: bytes, mint: dict) -> dict:
    lines = [_u64(d, at) for at in range(1, len(d), 8)]
    line, = (n for n, quantity in enumerate(lines) if quantity)
    return {"loser": k[1], "taker": k[2], "owner": k[3], "market": k[4 + line], "quantity": lines[line], "markets": k[4:]}


# (program, op): the builder of the SDK, and how to read its arguments from the accounts, the data and {coin account: mint}
READERS = {
    ("pad", 0): ("initConfig", lambda k, d, mint: {"admin": k[0], "treasury": k[5], "terms": _terms(d)}),
    ("pad", 1): ("setConfig", lambda k, d, mint: {"admin": k[0], "treasury": k[2], "terms": _terms(d)}),
    ("pad", 3): ("newMint", lambda k, d, mint: {"creator": k[0], "salt": d[1:]}),
    ("pad", 4): ("launch", lambda k, d, mint: {"creator": k[0], "mint": k[2], "tier": Small(d[1])}),
    ("pad", 5): ("open", lambda k, d, mint: {"payer": k[0], "mint": mint[k[1]]}),
    ("pad", 6): ("buy", _spot),
    ("pad", 7): ("sell", _spot),
    ("pad", 8): ("tend", lambda k, d, mint: {"mint": mint[k[0]], "back": bool(d[1])}),
    ("pad", 9): ("openPortfolio", lambda k, d, mint: {"user": k[0]}),
    ("pad", 10): ("claimCreator", lambda k, d, mint: {"creator": k[0], "mint": mint[k[1]], "to": k[3]}),
    ("pad", 11): ("claimProtocol", lambda k, d, mint: {"mint": mint[k[1]], "treasury": k[3]}),
    ("pad", 12): ("offer", lambda k, d, mint: {"who": k[0], "account": k[1], "successor": Pubkey.from_bytes(d[1:])}),
    ("pad", 13): ("accept", lambda k, d, mint: {"who": k[0], "account": k[1]}),
    ("core", 6): ("deposit", lambda k, d, mint: {"portfolio": k[1], "signer": k[2], "from": k[3], "amount": _u64(d)}),
    ("core", 7): ("withdraw", lambda k, d, mint: {"portfolio": k[1], "owner": k[2], "to": k[3], "amount": _u64(d), "markets": k[7:]}),
    ("core", 10): ("refresh", lambda k, d, mint: {"portfolio": k[1], "markets": k[2:]}),
    ("core", 12): ("liquidate", lambda k, d, mint: {"portfolio": k[1], "markets": k[2:]}),
    ("core", 13): ("clearDeadLeg", lambda k, d, mint: {"market": k[0], "portfolio": k[1]}),
    ("core", 14): ("startWindDown", lambda k, d, mint: {"market": k[0]}),
    ("core", 15): ("takeover", _taken),
    ("core", 16): ("resolveMarket", lambda k, d, mint: {"market": k[0]}),
    ("core", 17): ("claimResolved", lambda k, d, mint: {"market": k[0], "portfolio": k[1], "place": Small(d[1])}),
    ("core", 19): ("closePortfolio", lambda k, d, mint: {"portfolio": k[0], "owner": k[1]}),
    ("core", 21): ("claimReward", lambda k, d, mint: {"market": k[1], "recipient": k[2], "to": k[3], "amount": _u64(d)}),
    ("core", 23): ("trade", lambda k, d, mint: {"user": k[2], "mint": mint[k[5]], "order": _order(d), "markets": k[7:]}),
    ("core", 26): ("closeMarket", lambda k, d, mint: {"market": k[0], "rentTo": k[1]}),
    ("core", 27): ("closeEmptied", lambda k, d, mint: {"portfolio": k[0], "to": k[1]}),
}


class Book:
    """Everything that goes into the file."""

    def __init__(self, seed: str) -> None:
        self.seed = seed
        self.tape = Tape()
        self.instructions: dict[str, list[dict]] = {}
        self.records: list[dict] = []
        self.stories: list[Recorded] = []

    def example(self, program: str, x: Instruction, mints: dict[Pubkey, Pubkey]) -> None:
        name, arguments = READERS[program, x.data[0]]
        found = self.instructions.setdefault(f"{program}.{name}", [])
        if len(found) < EXAMPLES:
            flags = {(False, False): "r", (False, True): "w", (True, False): "s", (True, True): "ws"}
            keys = [[str(a.pubkey), flags[a.is_signer, a.is_writable]] for a in x.accounts]
            args = arguments([a.pubkey for a in x.accounts], bytes(x.data), mints)
            found.append({"args": plain(args), "keys": keys, "data": bytes(x.data).hex()})

    def record(self, record: type, address: Pubkey, data: bytes | None) -> None:
        if data is not None:
            row = {"kind": record.__name__, "blob": self.tape.put(address, data), "fields": self._fields(record.decode(data))}
            self.records.append(row)

    def _fields(self, record: Any) -> dict:
        small = {f.name for f in fields(record) if f.metadata.get("kind") in ("u8", "u16", "u32")} | {"place"}
        found = {}
        for f in fields(record):
            value = getattr(record, f.name)
            if f.name == "positions":
                found["positions"] = [self._fields(p) for p in value]
            elif f.name != "magic":
                found[camel(f.name)] = plain(Small(value) if f.name in small else value)
        return found

    def write(self, out: Path) -> None:
        w = self.stories[0]
        some = [(u.id, m) for u, m in zip(w.users, w.mints * len(w.users))]
        network = {"pad": w.pad_id, "core": w.core_id, "quoteMint": w.usdc_mint, "treasury": w.treasury}
        file = {
            "about": "Written by tests/vectors.py. Do not edit.",
            "network": plain(network | {"config": w.pad.config, "dex": w.pad.dex, "coreVault": w.pad.core_vault}),
            "addresses": [_addresses(w, u, m, bytes([n] * 32)) for n, (u, m) in enumerate(some)],
            "instructions": self.instructions,
            "records": self.records,
            "stories": [s.story() for s in self.stories],
            "blobs": self.tape.blobs,
        }
        dense = lambda value: json.dumps(value, separators=(",", ":"))
        rows = lambda value: "[\n" + ",\n".join(map(dense, value)) + "\n]" if isinstance(value, list) else dense(value)
        text = ",\n".join(f"{dense(k)}:{rows(v)}" for k, v in file.items())
        out.write_text("{\n" + text + "\n}\n", encoding="utf-8", newline="\n")


def _addresses(w: World, user: Pubkey, mint: Pubkey, salt: bytes) -> dict:
    places = {camel(k): v for k, v in vars(w.places(mint)).items()}
    return plain(places | {
        "user": user, "salt": salt, "minted": w.pad.mint_of(user, salt), "portfolio": w.pad.portfolio_of(user),
        "tokens": _pda(ATA_PROGRAM, user, TOKEN_PROGRAM, mint),
        "metadata": _pda(METADATA_PROGRAM, b"metadata", METADATA_PROGRAM, mint)})


def _pda(program: Pubkey, *seeds: Pubkey | bytes) -> Pubkey:
    return Pubkey.find_program_address([bytes(s) for s in seeds], program)[0]


# a bank that writes down every transaction


class Recorded(World):
    def __init__(self, book: Book, title: str, terms: ConfigTerms = ConfigTerms()):
        self.book, self.title = book, title
        self.keys: dict[Pubkey, int] = {}
        self.steps: list[dict] = []
        self.states: list[dict] = []
        self.count: Counter = Counter()
        super().__init__(terms)
        book.stories.append(self)

    def state(self) -> dict:
        def blob(address: Pubkey) -> int | None:
            return self.book.tape.put(address, self.data(address))

        coins = [[blob(p.coin), blob(p.market), blob(p.maker), big(self.tokens(p.usdc_vault))] for p in map(self.places, self.mints)]
        return {"slot": big(self.slot), "coins": coins, "folios": [blob(self.pad.portfolio_of(u.id)) for u in self.users]}

    def _index(self, state: dict) -> int:
        if not self.states or self.states[-1] != state:
            self.states.append(state)
        return len(self.states) - 1

    def try_send(self, instructions: Sequence[Instruction], signers: Sequence[Keypair]) -> Reply:
        before = self._index(self.state())
        reply = super().try_send(instructions, signers)
        after = self._index(self.state())
        named = [("pad" if x.program_id == self.pad_id else "core", x) for x in instructions]
        calls = [[p, bytes(x.data).hex(), [self.keys.setdefault(a.pubkey, len(self.keys)) for a in x.accounts]] for p, x in named]
        error = None if reply.error is None else [reply.failed_at, reply.error]
        self.steps.append({"from": before, "to": after, "calls": calls, "error": error,
                           "events": [[big(n) for n in e] for e in reply.events], "units": reply.units, "size": reply.size})
        if error:
            self.count[f"error {error[1]}"] += 1
        else:
            self.check()
            mints = {self.places(m).coin: m for m in self.mints}
            for program, x in named:
                self.count[f"{program} {x.data[0]}"] += 1
                self.book.example(program, x, mints)
        return reply

    def story(self) -> dict:
        return {"title": self.title, "mints": [str(m) for m in self.mints], "users": [str(u.id) for u in self.users],
                "keys": [str(k) for k in self.keys], "states": self.states, "steps": self.steps}

    def keep(self) -> None:
        """The accounts as they are now, with their fields."""
        self.book.record(Config, self.pad.config, self.data(self.pad.config))
        self.book.record(Dex, self.pad.dex, self.data(self.pad.dex))
        for p in map(self.places, self.mints):
            for record, address in (Coin, p.coin), (Market, p.market), (Portfolio, p.maker):
                self.book.record(record, address, self.data(address))
        for u in self.users:
            self.book.record(Portfolio, self.pad.portfolio_of(u.id), self.data(self.pad.portfolio_of(u.id)))


# random histories


class Wanderer:
    """Does random things, many of them foolish. The programs decide what is refused."""

    def __init__(self, w: Recorded, coins: int, tier: int | None):
        self.w, self.rng = w, random.Random(w.title + w.book.seed)
        self.people = [w.user(1_000_000) for _ in range(4)]
        self.keeper = w.user(1_000_000)
        for n in range(coins):
            mint = w.launch(self.people[n], n if tier is None else tier)
            w.buy(self.people[n], mint, 1_500 * USD)
            w.next()
            w.tend(mint)
        for user, dollars in zip((self.keeper, *self.people), (100_000, 3, 10, 30)):
            w.deposit(user, dollars * USD)

    def amount(self, least: float, most: float) -> int:
        """Small and large ones are equally likely."""
        return int(least * (most / least) ** self.rng.random())

    def buy(self, user: User, mint: Pubkey) -> None:
        w, amount = self.w, self.amount(1, 3_000 * USD)
        steps = [w.pad.buy(user.id, mint, user.usdc, w.coins_of(user, mint), amount, self.rng.choice((0, 0, 0, 0, 2**63)))]
        w.try_send(steps + ([w.pad.tend(mint)] if self.rng.random() < 0.5 else []), [user.key])

    def sell(self, user: User, mint: Pubkey) -> None:
        w = self.w
        held = w.tokens(w.coins_of(user, mint))
        amount = min(held, self.rng.choice((held, held // 2, held // 10, self.amount(1, 10**12))))
        steps = [w.pad.sell(user.id, mint, user.usdc, w.coins_of(user, mint), amount, self.rng.choice((0, 0, 0, 0, 2**63)))]
        if self.rng.random() < 0.3:
            steps.insert(0, w.pad.tend(mint, 1))
        w.try_send(steps + ([w.pad.tend(mint)] if self.rng.random() < 0.5 else []), [user.key])

    def tend(self, user: User, mint: Pubkey) -> None:
        self.w.try_send([self.w.pad.tend(mint, int(self.rng.random() < 0.2))], [user.key])

    def money(self, user: User, mint: Pubkey) -> None:
        w, folio = self.w, self.w.pad.portfolio_of(user.id)
        if w.data(folio) is None:
            steps = [w.pad.open_portfolio(user.id), w.core.deposit(folio, user.id, user.usdc, self.amount(USD, 40 * USD))]
        elif self.rng.random() < 0.5:
            steps = [w.core.deposit(folio, user.id, user.usdc, self.amount(1, 40 * USD))]
        else:
            p = w.portfolio(user)
            amount = self.rng.choice((max(1, p.withdrawable), max(1, p.capital), self.amount(1, 40 * USD)))
            steps = [w.refresh_ix(user), w.core.withdraw(folio, user.id, user.usdc, amount, markets_of(p))]
        w.try_send(steps, [user.key])

    def trade(self, user: User, mint: Pubkey) -> None:
        w, p = self.w, self.w.places(mint)
        if None in map(w.data, (w.pad.portfolio_of(user.id), p.market, p.maker)):
            return
        held = w.position(user, mint)
        if held and self.rng.random() < 0.5:
            quantity = self.rng.choice((abs(held), max(1, abs(held) // 3), abs(held) + 1))
            order = w.trade_ix(user, mint, held < 0, quantity, reduce=True)
        else:
            carries = max(1, w.equity(user)) * c.BPS // w.coin(mint).im
            share = self.rng.choice((1, 30, 60, 90, 95, 98, 100, 110))
            quantity = max(1, carries * share // 100 * c.CONTRACT // max(1, w.market(mint).markPrice))
            order = w.trade_ix(user, mint, self.rng.random() < 0.6, quantity)
        first = [w.refresh_ix(user)] if self.rng.random() < 0.8 else []
        w.try_send([w.pad.tend(mint), *first, order], [user.key])

    def care(self, user: User, mint: Pubkey) -> None:
        """What a keeper does with a portfolio, also when there is no reason for it."""
        w, market = self.w, self.w.places(mint).market
        folio = self.rng.choice([w.pad.portfolio_of(user.id), w.places(mint).maker])
        if None in map(w.data, (folio, market)):
            return
        w.try_send([self.rng.choice((keeper.refresh_ix, keeper.bury_ix))(w, folio)], [self.keeper.key])
        place = keeper.read(w, folio).in_market(market)
        if place and place.side != Side.FLAT and (self.rng.random() < 0.1 or c.contracts(place, w.market(mint)) == 0):
            w.try_send([w.core.clear_dead_leg(market, folio)], [self.keeper.key])

    def takeover(self, user: User, mint: Pubkey) -> None:
        w, market = self.w, self.w.places(mint).market
        loser = w.pad.portfolio_of(user.id)
        if None in map(w.data, (loser, market)) or not keeper.read(w, loser).in_market(market):
            return
        piece = abs(w.position(user, mint)) // self.rng.choice((2, 5, 20, 100, 10**4))
        asked = self.rng.choice((c.EVERYTHING, c.EVERYTHING, max(1, piece)))
        reply = w.try_send(keeper.takeover_ixs(w, self.keeper, loser, mint, asked), [self.keeper.key])
        held = w.position(self.keeper, mint) if reply.error is None else 0
        if held:
            order = w.trade_ix(self.keeper, mint, held < 0, abs(held), reduce=True)
            w.try_send([w.pad.tend(mint), w.refresh_ix(self.keeper), order], [self.keeper.key])

    def claim(self, user: User, mint: Pubkey) -> None:
        w = self.w
        creator = next(u for u in self.people if u.id == w.coin(mint).creator)
        w.try_send([w.pad.claim_creator(creator.id, mint, creator.usdc)], [creator.key])
        w.try_send([w.pad.claim_protocol(mint, w.treasury)], [self.keeper.key])

    def storm(self, user: User, mint: Pubkey) -> None:
        """Somebody moves the price far, and the market follows step by step."""
        w = self.w
        coins = w.coins_of(user, mint)
        held = w.tokens(coins)
        if held > 10**12 and self.rng.random() < 0.6:
            w.try_send([w.pad.sell(user.id, mint, user.usdc, coins, held)], [user.key])
        else:
            w.try_send([w.pad.buy(user.id, mint, user.usdc, coins, self.amount(500 * USD, 5_000 * USD))], [user.key])
        for _ in range(self.rng.randrange(1, 12)):
            w.next(self.rng.choice((1, 2)))
            self.tend(user, mint)
            for other in self.people:
                if self.rng.random() < 0.4:
                    self.takeover(other, mint)
                if self.rng.random() < 0.1:
                    self.care(other, mint)

    def wander(self, steps: int) -> None:
        acts = {self.buy: 3, self.sell: 2, self.tend: 2, self.money: 3, self.trade: 12, self.care: 1, self.takeover: 1,
                self.claim: 0.5, self.storm: 1.5}
        for _ in range(steps):
            act, = self.rng.choices(list(acts), list(acts.values()))
            act(self.rng.choice(self.people), self.rng.choice(self.w.mints))
            if self.rng.random() < 0.5:
                self.w.next(self.rng.choice((1, 1, 2, 3, 10, 500)))


# histories with a plan


def ending(book: Book, tier: int) -> None:
    """Nobody tends a market with positions for 1.5 million slots. It is taken to its last account, and the coin gets a new market."""
    w = Recorded(book, f"an old market ends, tier {tier}")
    ann, ben, cat = (w.user(1_000_000) for _ in range(3))
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 3_000 * USD)
    w.next()
    w.tend(mint)
    for user, coins in ((ben, 300_000), (cat, -200_000), (ann, 100_000)):
        w.deposit(user, 40 * USD)
        w.trade(user, mint, coins)
        w.next(3)
    w.buy(cat, mint, 700 * USD)
    w.next(3)
    w.tend(mint)
    w.keep()
    w.next(c.MAX_STALENESS + 1)
    keeper.start_wind_down(w, mint)
    keeper.end(w, mint)
    w.tend(mint)
    w.send([w.pad.open(ann.id, mint)], [ann.key])
    w.next()
    w.trade(ben, mint, 50_000)


def roles(book: Book) -> None:
    """The instructions that no other history has."""
    w = Recorded(book, "roles and empty portfolios")
    ann, ben = w.user(1_000), w.user(1_000)
    mint = w.launch(ann, 0)
    coin = w.places(mint).coin
    w.send([w.pad.offer(ann.id, coin, ben.id)], [ann.key])
    w.send([w.pad.accept(ben.id, coin)], [ben.key])
    w.send([w.pad.offer(w.admin.pubkey(), w.pad.config, ben.id)], [w.admin])
    w.send([w.pad.accept(ben.id, w.pad.config)], [ben.key])
    w.send([w.pad.set_config(ben.id, w.treasury, ConfigTerms(fee_bps=120))], [ben.key])
    w.open_portfolio(ann)
    book.example("core", w.core.claim_reward(w.places(mint).market, coin, w.places(mint).usdc_vault), {})  # only `tend` can send it
    w.keep()
    w.send([w.core.close_portfolio(w.pad.portfolio_of(ann.id), ann.id)], [ann.key])


def room(w: World, mint: Pubkey, buys: bool) -> int:
    """How many whole coins the users may still add to this side."""
    coin = w.coin(mint)
    share, held = (coin.max_long, coin.longs) if buys else (coin.max_short, coin.shorts)
    return (coin.base * share // 10**8 - held) * SU // COIN


def waits(w: World, mint: Pubkey) -> bool:
    """A `tend` two slots later, and whether Core got its old price again although the curve is somewhere else."""
    before = w.coin(mint).mark
    w.next(2)
    (mark, curve, _, _), = w.tend(mint).of(Event.PRICE)
    return mark == before != curve


def fall(book: Book, tier: int) -> None:
    """Somebody sells half of his coins into longs at their limit, and pays extra. Then the price waits for losers nobody settles."""
    w = Recorded(book, f"a fall into longs, tier {tier}")
    ann, ben, cat = (w.user(1_000_000) for _ in range(3))
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 1_500 * USD)
    w.next()
    w.tend(mint)
    for user, percent in (ben, 60), (cat, 95):
        w.deposit(user, 60 * USD)
        w.trade(user, mint, room(w, mint, True) * percent // 100)
        w.next(2)
    coins = w.tokens(ann.coins[mint])
    assert w.sell(ann, mint, coins // 2).of(Event.EXTRA)
    for user in ben, cat, ben, cat:
        while not waits(w, mint):
            pass
        assert waits(w, mint)
        w.refresh(user)
    assert w.sell(ann, mint, coins // 4).of(Event.EXTRA)  # now the curve is below the mark already
    keeper.follow(w, mint)
    assert not w.sell(ann, mint, coins // 100).of(Event.EXTRA)
    w.keep()


def rally(book: Book, tier: int, tends: int, longs: bool) -> None:
    """The price rises for many steps, and nobody closes a broke short before the end. Then the buffer pays, or the market ends."""
    w = Recorded(book, f"a rally of {tends} steps, tier {tier}" + (", with a long" if longs else ""))
    ann, ben, cat = (w.user(1_000_000) for _ in range(3))
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 1_000 * USD)
    w.next()
    w.tend(mint)
    for user, cents, coins in (ben, (265, 175, 105)[tier], -900_000), (cat, 20_000, 400_000 if longs else -400_000):
        w.deposit(user, cents * USD // 100)
        w.trade(user, mint, coins)
    w.buy(ann, mint, 4_000 * USD)
    for _ in range(tends):
        w.next(2)
        w.tend(mint)
    keeper.settle(w, w.pad.portfolio_of(ben.id))
    w.keep()
    keeper.clear_dead(w, mint)
    if w.market(mint).status == c.Status.WIND_DOWN:
        w.next()
        keeper.end(w, mint)
        w.tend(mint)
    keeper.close_emptied(w, w.pad.portfolio_of(ben.id), cat.id)
    w.next(2)
    w.tend(mint)


def alone(book: Book, longs: bool) -> None:
    """The only user with a position goes broke. The vault is left with units that are worth no contract, and `tend` clears them."""
    w = Recorded(book, f"the only {'long' if longs else 'short'} goes broke")
    ann, ben, cat = (w.user(1_000_000) for _ in range(3))
    mint = w.launch(ann)
    w.buy(ann, mint, 1_000 * USD)
    w.next()
    w.tend(mint)
    for user in ben, cat:
        w.deposit(user, 500 * USD)
    w.trade(ben, mint, 5_000_000 if longs else -5_000_000)
    w.next(2)
    w.tend(mint)
    w.refresh(ben)
    w.withdraw(ben, w.portfolio(ben).withdrawable)
    if longs:
        all_of_ann = w.tokens(ann.coins[mint])
        w.send([w.pad.tend(mint, 1), w.pad.sell(ann.id, mint, ann.usdc, ann.coins[mint], all_of_ann * 95 // 100)], [ann.key])
    else:
        w.buy(ann, mint, 3 * w.coin(mint).x // 10)
    keeper.follow(w, mint, lambda: w.equity(ben) < 0)
    for owner in w.pad.portfolio_of(ben.id), w.places(mint).maker:
        keeper.settle(w, owner)
    coins = 1_000 if longs else -1_000
    w.trade(cat, mint, coins, tend=False, fails=Err.STALE)
    w.trade(cat, mint, coins)
    keeper.follow(w, mint)
    w.trade(cat, mint, -coins)


def called_back(book: Book, tier: int) -> None:
    """The vault gets its money back for a large sale, but for the margin of the open longs. A `tend` that does it gives no price."""
    w = Recorded(book, f"the vault calls its money back, tier {tier}")
    ann, ben = w.user(1_000_000), w.user(1_000_000)
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 200 * USD)
    w.next()
    w.tend(mint)
    w.deposit(ben, 60 * USD)
    w.trade(ben, mint, room(w, mint, True) * 95 // 100)
    w.buy(ann, mint, 100 * USD)
    for _ in range(2):
        w.next(2)
        assert not w.tend(mint, 1).of(Event.PRICE)
    w.next(2)
    assert w.tend(mint).of(Event.PRICE)
    everything = w.tokens(ann.coins[mint])
    w.sell(ann, mint, everything, fails=Err.CASH)
    w.close(ben, mint)
    w.sell(ann, mint, everything, fails=Err.CASH)
    w.keep()
    w.send([w.pad.tend(mint, 1), w.pad.sell(ann.id, mint, ann.usdc, ann.coins[mint], everything)], [ann.key])
    w.next(2)
    w.tend(mint)


def outgrown(book: Book) -> None:
    """A long from the first minutes becomes worth more than 12% of the curve's money. The price waits until some of it closes."""
    w = Recorded(book, "a long that has grown too large")
    ann, ben = w.user(1_000_000), w.user(1_000_000)
    mint = w.launch(ann, 0)
    w.buy(ann, mint, 150 * USD)
    w.next()
    w.tend(mint)
    w.deposit(ben, 1_000 * USD)
    w.trade(ben, mint, room(w, mint, True))
    for _ in range(2):  # the rest of the sale, and then the pool
        w.buy(ann, mint, 20_000 * USD)
    while not waits(w, mint):
        pass
    assert waits(w, mint)
    w.trade(ben, mint, -w.position(ben, mint) * SU // COIN // 3, reduce=True)
    assert not waits(w, mint)
    w.keep()


def crash(book: Book, tier: int) -> None:
    """The only holder sells everything while somebody is short up to the limit. The price follows as far as the vault has money for the
    margins, and it goes on when half of the short closes."""
    w = Recorded(book, f"a crash with a short, tier {tier}")
    ann, ben = w.user(1_000_000), w.user(1_000_000)
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 1_000 * USD)
    w.next()
    w.tend(mint)
    w.deposit(ben, 1_000 * USD)
    w.trade(ben, mint, -room(w, mint, False))
    w.next(2)
    w.tend(mint)
    w.keep()
    everything = w.tokens(ann.coins[mint])
    w.send([w.pad.tend(mint, 1), w.pad.sell(ann.id, mint, ann.usdc, ann.coins[mint], everything)], [ann.key])
    while not waits(w, mint):
        pass
    assert waits(w, mint)
    w.keep()
    w.refresh(ben)
    w.trade(ben, mint, -w.position(ben, mint) * SU // COIN // 2, reduce=True)
    assert not waits(w, mint)
    w.keep()


def squeeze(book: Book, tier: int, longs: bool) -> None:
    """The price goes against two users, one of them with a position in another coin too. A keeper takes over what he can."""
    w = Recorded(book, f"a keeper and {'longs' if longs else 'shorts'}, tier {tier}")
    crowd = Wanderer(w, 2, tier)
    ann, ben, cat, dan = crowd.people
    mint, other = w.mints
    w.buy(ann, mint, 3_000 * USD)
    w.next(2)
    w.tend(mint)
    for user, m, sign, share in (ben, mint, 1, 85), (cat, other, 1, 35), (cat, mint, 1, 45), (dan, mint, -1, 10):
        if user is dan:
            w.deposit(dan, 60 * USD)
        most = w.equity(user) * c.BPS // w.coin(m).im * share // 100 * c.CONTRACT // max(1, w.market(m).markPrice)
        w.send([w.pad.tend(m), w.refresh_ix(user), w.trade_ix(user, m, (sign > 0) == longs, most)], [user.key])
        w.next(2)
    for _ in range(14):
        if longs:
            w.sell(ann, mint, w.tokens(ann.coins[mint]) // 8)
        else:
            w.buy(ann, mint, 350 * USD)
        w.next(2)
        w.tend(mint)
        for user in ben, cat:
            crowd.takeover(user, mint)
    w.keep()


def main(seed: str = "", out: str = str(OUT)) -> None:
    book = Book(seed)
    roles(book)
    for tier in range(3):
        ending(book, tier)
        fall(book, tier)
        called_back(book, tier)
    for tier, tends, longs in (1, 12, False), (1, 14, True), (0, 30, False), (2, 25, True):
        rally(book, tier, tends, longs)
    for longs in True, False:
        alone(book, longs)
    outgrown(book)
    crash(book, 2)
    for tier in range(3):
        for longs in True, False:
            squeeze(book, tier, longs)
    for tier, steps in enumerate((60, 90, 90)):
        w = Recorded(book, f"one coin at {(2, 3, 5)[tier]}x")
        Wanderer(w, 1, tier).wander(steps)
        w.keep()
    w = Recorded(book, "three coins")
    Wanderer(w, 3, None).wander(160)
    w.keep()
    missing = {f"{p}.{name}" for (p, _), (name, _) in READERS.items()} - set(book.instructions)
    assert not missing, f"no example of {missing}"
    book.write(Path(out))
    count = sum((s.count for s in book.stories), Counter())
    print(", ".join(f"{what}: {n}" for what, n in sorted(count.items())))
    print(f"{out}: {Path(out).stat().st_size:,} bytes, {sum(len(s.steps) for s in book.stories):,} transactions")


if __name__ == "__main__":
    if len(sys.argv) not in (1, 3):
        sys.exit(__doc__)
    main(*sys.argv[1:])
