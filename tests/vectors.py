"""Writes sdk/test/vectors.json: what both real programs did in LiteSVM. The tests of the SDK compute the same and compare.

    .venv/Scripts/python.exe tests/vectors.py                    the file of the SDK
    .venv/Scripts/python.exe tests/vectors.py seed other.json    other random histories; the tests read them with VECTORS=other.json

    network         the programs and the fixed accounts
    addresses       keys, and the addresses that follow from them
    records         accounts, and the fields that tests/lib reads in them
    instructions    for every builder of the SDK its arguments, and the instruction that a program has accepted
    stories         histories. All accounts of both programs before and after every transaction, also after refused ones, and the
                    instructions for both programs in it. Of each coin: its record, market and vault in Core, the SOL in its vault,
                    and the SOL that Raydium has paid for it and that nobody has collected

A number that is a bigint in TypeScript is written "12n", a key in base58, bytes as {"hex": "00"}. Everything comes from fixed seeds:
the same programs give the same file. Raydium's program must be in build/raydium (scripts/raydium.ts).
"""
from __future__ import annotations

import json
import random
import sys
from collections import Counter
from dataclasses import fields, replace
from pathlib import Path
from struct import unpack_from
from typing import Any, Sequence

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.instruction import Instruction  # noqa: E402
from solders.keypair import Keypair  # noqa: E402
from solders.pubkey import Pubkey  # noqa: E402

from lib import core as c  # noqa: E402
from lib import keeper, raydium  # noqa: E402
from lib.core import Dex, Market, Portfolio, Side, markets_of  # noqa: E402
from lib.pad import PATIENCE, PAUSE, Coin, Config, ConfigTerms, Err, Event  # noqa: E402
from lib.raydium import AMM_CONFIG, collect_fees, swap  # noqa: E402
from lib.tokens import SOL_MINT, ata, close, create_ata, pay, sync  # noqa: E402
from lib.world import COIN, MILLI, ROOT, SOL, SU, Reply, User, World  # noqa: E402

OUT = ROOT / "sdk/test/vectors.json"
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
    n = unpack_from("<31Q", data, 1)
    names = [camel(f.name) for f in fields(ConfigTerms) if f.name != "tiers"]
    tier = "im", "mm", "liq", "step", "maxLong", "maxShort"
    return dict(zip(names, n)) | {"tiers": [dict(zip(tier, n[at:at + 6])) for at in (13, 19, 25)]}


def _u64(data: bytes, at: int = 1) -> int:
    return unpack_from("<Q", data, at)[0]


def _order(data: bytes) -> dict:
    lines = [unpack_from("<BBQQ", data, at) for at in range(1, len(data), 18)]
    (reduce, buys, quantity, limit), = (line for line in lines if line[2])
    return {"buys": bool(buys), "quantity": quantity, "limit": limit, "reduce": bool(reduce)}


def _spot(k: list, d: bytes, mint: dict) -> dict:
    return {"user": k[0], "mint": mint[k[1]], "coins": k[2], "amount": _u64(d), "least": _u64(d, 9)}


def _taken(k: list, d: bytes, mint: dict) -> dict:
    lines = [_u64(d, at) for at in range(1, len(d), 8)]
    line, = (n for n, quantity in enumerate(lines) if quantity)
    return {"loser": k[1], "taker": k[2], "owner": k[3], "market": k[4 + line], "quantity": lines[line], "markets": k[4:]}


# (program, op): the builder of the SDK, and how to read its arguments from the accounts, the data and {coin account: mint}
READERS = {
    ("pad", 0): ("initConfig", lambda k, d, mint: {"admin": k[0], "treasury": k[5], "ammConfig": k[9], "terms": _terms(d)}),
    ("pad", 1): ("setConfig", lambda k, d, mint: {"admin": k[0], "treasury": k[2], "ammConfig": k[3], "terms": _terms(d)}),
    ("pad", 3): ("newMint", lambda k, d, mint: {"creator": k[0], "salt": d[1:]}),
    ("pad", 4): ("launch", lambda k, d, mint: {"creator": k[0], "mint": k[2], "tier": Small(d[1])}),
    ("pad", 5): ("open", lambda k, d, mint: {"payer": k[0], "mint": mint[k[1]]}),
    ("pad", 6): ("buy", _spot),
    ("pad", 7): ("sell", _spot),
    ("pad", 8): ("tend", lambda k, d, mint: {"mint": mint[k[0]], "back": bool(d[1])}),
    ("pad", 9): ("openPortfolio", lambda k, d, mint: {"user": k[0]}),
    ("pad", 10): ("claimCreator", lambda k, d, mint: {"creator": k[0], "mint": mint[k[1]]}),
    ("pad", 11): ("claimProtocol", lambda k, d, mint: {"mint": mint[k[1]], "treasury": k[0]}),
    ("pad", 12): ("offer", lambda k, d, mint: {"who": k[0], "account": k[1], "successor": Pubkey.from_bytes(d[1:])}),
    ("pad", 13): ("accept", lambda k, d, mint: {"who": k[0], "account": k[1]}),
    ("pad", 14): ("migrate", lambda k, d, mint: {"payer": k[0], "mint": k[13], "ammConfig": k[10]}),
    ("pad", 15): ("collect", lambda k, d, mint: {"mint": mint[k[0]]}),
    ("pad", 16): ("keep", lambda k, d, mint: {"mint": mint[k[0]]}),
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
        network = {"pad": w.pad_id, "core": w.core_id, "treasury": w.treasury, "ammConfig": AMM_CONFIG}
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
    places, pool = {camel(k): v for k, v in vars(w.places(mint)).items()}, w.pad.pool_of(mint)
    return plain(places | {
        "user": user, "salt": salt, "minted": w.pad.mint_of(user, salt), "portfolio": w.pad.portfolio_of(user), "tokens": ata(user, mint),
        "poolPlaces": {"lpMint": pool.lp_mint, "solVault": pool.pool_sol, "coinVault": pool.pool_coins, "observations": pool.observations},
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

        coins = []
        for mint in self.mints:
            p = self.places(mint)
            money = (self.tokens(key) for key in (p.sol_vault, self.pad.pool_of(mint).mover_sol))
            coins.append([*map(blob, (p.coin, p.market, p.maker)), *map(big, money)])
        return {"slot": big(self.slot), "coins": coins, "folios": [blob(self.pad.portfolio_of(u.id)) for u in self.users]}

    def _index(self, state: dict) -> int:
        if not self.states or self.states[-1] != state:
            self.states.append(state)
        return len(self.states) - 1

    def try_send(self, instructions: Sequence[Instruction], signers: Sequence[Keypair]) -> Reply:
        before = self._index(self.state())
        reply = super().try_send(instructions, signers)
        after = self._index(self.state())
        programs = {self.pad_id: "pad", self.core_id: "core"}
        named = [(programs[x.program_id], x) for x in instructions if x.program_id in programs]
        calls = [[p, bytes(x.data).hex(), [self.keys.setdefault(a.pubkey, len(self.keys)) for a in x.accounts]] for p, x in named]
        if not named:
            return reply
        error = None
        if reply.error is not None:
            assert instructions[reply.failed_at].program_id in programs, reply
            error = [sum(x.program_id in programs for x in instructions[:reply.failed_at]), reply.error]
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
        self.people = [w.user(10_000) for _ in range(4)]
        self.keeper = w.user(10_000)
        for n in range(coins):
            mint = w.launch(self.people[n], n if tier is None else tier)
            w.buy(self.people[n], mint, 15 * SOL)
            w.next()
            w.tend(mint)
        for user, milli in zip((self.keeper, *self.people), (1_000_000, 8, 25, 75)):
            w.deposit(user, milli * MILLI)

    def amount(self, least: float, most: float) -> int:
        """Small and large ones are equally likely."""
        return int(least * (most / least) ** self.rng.random())

    def buy(self, user: User, mint: Pubkey) -> None:
        w, amount = self.w, self.amount(1, 30 * SOL)
        steps = [w.pad.buy(user.id, mint, w.coins_of(user, mint), amount, self.rng.choice((0, 0, 0, 0, 2**63)))]
        w.try_send(steps + ([w.pad.tend(mint)] if self.rng.random() < 0.5 else []), [user.key])

    def sell(self, user: User, mint: Pubkey) -> None:
        w = self.w
        held = w.tokens(w.coins_of(user, mint))
        amount = min(held, self.rng.choice((held, held // 2, held // 10, self.amount(1, 10**12))))
        steps = [w.pad.sell(user.id, mint, w.coins_of(user, mint), amount, self.rng.choice((0, 0, 0, 0, 2**63)))]
        if self.rng.random() < 0.3:
            steps.insert(0, w.pad.tend(mint, 1))
        w.try_send(steps + ([w.pad.tend(mint)] if self.rng.random() < 0.5 else []), [user.key])

    def tend(self, user: User, mint: Pubkey) -> None:
        self.w.try_send([self.w.pad.tend(mint, int(self.rng.random() < 0.2))], [user.key])

    def money(self, user: User, mint: Pubkey) -> None:
        w, folio = self.w, self.w.pad.portfolio_of(user.id)
        if w.data(folio) is None:
            steps = [w.pad.open_portfolio(user.id), *w.deposit_ixs(user, self.amount(3 * MILLI, 100 * MILLI))]
        elif self.rng.random() < 0.5:
            steps = w.deposit_ixs(user, self.amount(1, 100 * MILLI))
        else:
            p = w.portfolio(user)
            amount = self.rng.choice((max(1, p.withdrawable), max(1, p.capital), self.amount(1, 100 * MILLI)))
            steps = [w.refresh_ix(user), *w.withdraw_ixs(user, amount)]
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
        w.try_send([w.pad.claim_creator(creator.id, mint)], [creator.key])
        w.try_send([w.pad.claim_protocol(mint, w.treasury)], [self.keeper.key])

    def storm(self, user: User, mint: Pubkey) -> None:
        """Somebody moves the price far, and the market follows step by step."""
        w = self.w
        coins = w.coins_of(user, mint)
        held = w.tokens(coins)
        if held > 10**12 and self.rng.random() < 0.6:
            w.try_send([w.pad.sell(user.id, mint, coins, held)], [user.key])
        else:
            w.try_send([w.pad.buy(user.id, mint, coins, self.amount(5 * SOL, 50 * SOL))], [user.key])
        for _ in range(self.rng.randrange(1, 16)):
            w.next(self.rng.choice((1, 2, 3, 4, 4)))
            self.tend(user, mint)
            for other in self.people:
                if self.rng.random() < 0.4:
                    self.takeover(other, mint)
                if self.rng.random() < 0.1:
                    self.care(other, mint)

    def move(self, user: User, mint: Pubkey) -> None:
        """To Raydium, or not at all, and the fees from there."""
        w = self.w
        late = self.rng.random() < 0.3
        if w.coin(mint).aside and late:
            w.next(PATIENCE)
            for _ in range(self.rng.randrange(4)):
                w.try_send([w.pad.keep(mint)], [user.key])
                w.next(PAUSE)
        w.try_send([w.pad.keep(mint)] if late else move_ixs(w, user, mint), [user.key])
        if w.coin(mint).pool != c.NOBODY:
            trade_on_raydium(w, user, mint, self.amount(SOL, 20 * SOL))
        w.try_send([w.pad.collect(mint)], [user.key])

    def wander(self, steps: int) -> None:
        acts = {self.buy: 3, self.sell: 2, self.tend: 2, self.money: 3, self.trade: 12, self.care: 1, self.takeover: 1,
                self.claim: 0.5, self.storm: 1.5, self.move: 0.5}
        for _ in range(steps):
            act, = self.rng.choices(list(acts), list(acts.values()))
            act(self.rng.choice(self.people), self.rng.choice(self.w.mints))
            if self.rng.random() < 0.5:
                self.w.next(self.rng.choice((1, 1, 2, 3, 10, 500)))


# Raydium


def move_ixs(w: World, payer: User, mint: Pubkey) -> list[Instruction]:
    mover = w.places(mint).mover
    return [*(create_ata(payer.id, mover, token) for token in (SOL_MINT, mint)), w.pad.migrate(payer.id, mint, AMM_CONFIG)]


def trade_on_raydium(w: World, user: User, mint: Pubkey, amount: int) -> None:
    """He buys for so much there and sells the coins again. Then Raydium pays the fees of the pool's creator to the mover."""
    w.next()
    wrapped = create_ata(user.id, user.id, SOL_MINT), pay(user.id, user.wrapped, amount), sync(user.wrapped)
    w.send([*wrapped, create_ata(user.id, user.id, mint), swap(w.pad, user.id, mint, True, amount)], [user.key])
    w.send([swap(w.pad, user.id, mint, False, w.tokens(ata(user.id, mint))), close(user.wrapped, user.id, user.id)], [user.key])
    w.send([collect_fees(w.pad, user.id, mint)], [user.key])


# histories with a plan


def ending(book: Book, tier: int) -> None:
    """Nobody tends a market with positions for 1.5 million slots. It is taken to its last account, and the coin gets a new market."""
    w = Recorded(book, f"an old market ends, tier {tier}")
    ann, ben, cat = (w.user(10_000) for _ in range(3))
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 30 * SOL)
    w.next()
    w.tend(mint)
    for user, coins in ((ben, 300_000), (cat, -200_000), (ann, 100_000)):
        w.deposit(user, 400 * MILLI)
        w.trade(user, mint, coins)
        w.next(3)
    w.buy(cat, mint, 7 * SOL)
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
    ann, ben = w.user(10), w.user(10)
    mint = w.launch(ann, 0)
    coin = w.places(mint).coin
    w.send([w.pad.offer(ann.id, coin, ben.id)], [ann.key])
    w.send([w.pad.accept(ben.id, coin)], [ben.key])
    w.send([w.pad.offer(w.admin.pubkey(), w.pad.config, ben.id)], [w.admin])
    w.send([w.pad.accept(ben.id, w.pad.config)], [ben.key])
    w.send([w.pad.set_config(ben.id, w.treasury, AMM_CONFIG, ConfigTerms(fee_bps=120))], [ben.key])
    w.open_portfolio(ann)
    book.example("core", w.core.claim_reward(w.places(mint).market, coin, w.places(mint).sol_vault), {})  # only `tend` can send it
    w.keep()
    w.send([w.core.close_portfolio(w.pad.portfolio_of(ann.id), ann.id)], [ann.key])


def room(w: World, mint: Pubkey, buys: bool) -> int:
    """How many whole coins the users may still add to this side."""
    coin = w.coin(mint)
    share, held = (coin.max_long, coin.longs) if buys else (coin.max_short, coin.shorts)
    return (coin.base() * share // 10**8 - held) * SU // COIN


def waits(w: World, mint: Pubkey) -> bool:
    """A `tend` four slots later, and whether Core got its old price again although the vault's exit price is somewhere else."""
    before = w.coin(mint).mark
    w.next(4)
    w.tend(mint)
    coin = w.coin(mint)
    return coin.mark == before != coin.exit()


def chase(w: World, mint: Pubkey, loser: User | None = None) -> None:
    """`keeper.follow` with whole steps: a price every fourth slot, until it is at the exit price. It collects from everybody, or only from
    `loser`."""
    for _ in range(300):
        w.next(4)
        if keeper.late(w, mint) * 2_000 > w.coin(mint).x:
            w.refresh(loser) if loser else keeper.collect(w, mint)
        w.tend(mint)
        if w.coin(mint).mark == w.coin(mint).exit():
            return
    raise AssertionError("300 prices, and still not there")


def until_it_waits(w: World, mint: Pubkey) -> None:
    for _ in range(300):
        if waits(w, mint):
            assert waits(w, mint)
            return
    raise AssertionError("the price is at the exit price and never had to wait")


def fall(book: Book, tier: int) -> None:
    """Somebody sells half of his coins into longs at their limit, and pays extra. Then the price waits for losers nobody settles."""
    w = Recorded(book, f"a fall into longs, tier {tier}")
    ann, ben, cat = (w.user(10_000) for _ in range(3))
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 60 * SOL)
    w.next()
    w.tend(mint)
    for user, percent in (ben, 60), (cat, 95):
        w.deposit(user, 150 * MILLI)
        w.trade(user, mint, room(w, mint, True) * percent // 100)
        w.next(2)
    coins = w.tokens(ann.coins[mint])
    assert w.sell(ann, mint, coins // 2).of(Event.EXTRA)
    for user in ben, cat, ben, cat:
        until_it_waits(w, mint)
        w.refresh(user)
    assert w.sell(ann, mint, coins // 4).of(Event.EXTRA)  # now the exit price is below the mark already
    chase(w, mint)
    assert not w.sell(ann, mint, coins // 100).of(Event.EXTRA)
    w.keep()


def rally(book: Book, tier: int, tends: int, longs: bool) -> None:
    """The price rises for many steps, and nobody closes a broke short before the end. Then the buffer pays, or the market ends."""
    w = Recorded(book, f"a rally of {tends} steps, tier {tier}" + (", with a long" if longs else ""))
    ann, ben, cat = (w.user(10_000) for _ in range(3))
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 10 * SOL)
    w.next()
    w.tend(mint)
    for user, milli, coins in (ben, (26, 17, 10)[tier], -900_000), (cat, 2_000, 400_000 if longs else -400_000):
        w.deposit(user, milli * MILLI)
        w.trade(user, mint, coins)
    w.buy(ann, mint, 40 * SOL)
    for _ in range(tends):
        w.next(4)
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
    """The only user with a position goes broke. The vault is left with units that are worth no contract, and `tend` clears them. Nobody
    can open the same position again before Core's price is near the exit price."""
    w = Recorded(book, f"the only {'long' if longs else 'short'} goes broke")
    ann, ben, cat = (w.user(10_000) for _ in range(3))
    mint = w.launch(ann)
    w.buy(ann, mint, 10 * SOL)
    w.next()
    w.tend(mint)
    for user in ben, cat:
        w.deposit(user, 5 * SOL)
    w.trade(ben, mint, 5_000_000 if longs else -5_000_000)
    w.next(2)
    w.tend(mint)
    w.refresh(ben)
    w.withdraw(ben, w.portfolio(ben).withdrawable)
    if longs:
        all_of_ann = w.tokens(ann.coins[mint])
        w.send([w.pad.tend(mint, 1), w.pad.sell(ann.id, mint, ann.coins[mint], all_of_ann * 95 // 100)], [ann.key])
    else:
        w.buy(ann, mint, 3 * w.coin(mint).x // 10)
    keeper.follow(w, mint, lambda: w.equity(ben) < 0)
    for owner in w.pad.portfolio_of(ben.id), w.places(mint).maker:
        keeper.settle(w, owner)
    coins = 1_000 if longs else -1_000
    w.trade(cat, mint, coins, tend=False, fails=Err.STALE)
    w.trade(cat, mint, coins, fails=Err.FAR)
    w.tend(mint)
    w.trade(cat, mint, coins, tend=False, fails=Err.FAR)
    keeper.follow(w, mint)
    w.trade(cat, mint, coins)
    w.next(2)
    w.trade(cat, mint, -coins, reduce=True)


def called_back(book: Book, tier: int) -> None:
    """The vault gets its money back for a large sale, but for the margin of the open longs. A `tend` that does it gives no price. A short
    right after it gets Core's price, although its coins bring more on the curve: the vault has nothing above its margin to pay that."""
    w = Recorded(book, f"the vault calls its money back, tier {tier}")
    ann, ben, cat = (w.user(10_000) for _ in range(3))
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 500 * MILLI)
    w.next()
    w.tend(mint)
    w.deposit(ben, 600 * MILLI)
    w.trade(ben, mint, room(w, mint, True) * 95 // 100)
    w.deposit(cat, 600 * MILLI)
    w.tend(mint, 1)
    coin = w.coin(mint)
    (_, price, _, _), = w.trade(cat, mint, -300_000, tend=False).of(Event.PERP_SELL)
    assert price == coin.mark * (c.BPS - coin.spread_bps) // c.BPS
    w.close(cat, mint)
    w.buy(ann, mint, 250 * MILLI)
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
    w.send([w.pad.tend(mint, 1), w.pad.sell(ann.id, mint, ann.coins[mint], everything)], [ann.key])
    w.next(2)
    w.tend(mint)


def pooled(w: World, tier: int) -> tuple[User, User, Pubkey]:
    """Somebody has bought all coins of the curve, so that the pool is open, and somebody else has money for longs and shorts."""
    ann, ben = w.user(10_000), w.user(10_000)
    mint = w.launch(ann, tier)
    w.buy(ann, mint, 90 * SOL)
    w.next()
    w.tend(mint)
    w.deposit(ben, 100 * SOL)
    return ann, ben, mint


def sold_out(book: Book, tier: int, most: int, terms: ConfigTerms = ConfigTerms()) -> None:
    """The last buy ends the sale while somebody is long and somebody short. A part of the money waits for Raydium: nobody can take it out
    with a claim, a sale or a `tend`. After seven days it goes into the coin's own pool, `most` parts of it. Raydium takes what is left
    then, and its fees come back."""
    w = Recorded(book, f"a sale ends, and the coin keeps {most} parts of the rest at most, tier {tier}", terms)
    ann, ben, cat = (w.user(10_000) for _ in range(3))
    mint = w.launch(ann, tier)
    p = w.places(mint)
    w.buy(ann, mint, 60 * SOL)
    w.next()
    w.tend(mint)
    for user, coins in (ben, 500_000), (cat, -700_000):
        w.deposit(user, 20 * SOL)
        w.trade(user, mint, coins)
        w.next(3)
    both = [w.pad.keep(mint)], move_ixs(w, ben, mint)
    for steps in both:
        w.send(steps, [ben.key], fails=Err.MOVED)
    w.send([w.pad.buy(ann.id, mint, ann.coins[mint], 30 * SOL), w.pad.tend(mint)], [ann.key])
    coin = w.coin(mint)
    assert coin.status == 2 and coin.aside and coin.ended == w.slot
    w.keep()
    w.next(2)
    w.tend(mint, 1)
    w.send([w.pad.claim_creator(ann.id, mint)], [ann.key])
    w.send([w.pad.claim_protocol(mint, w.treasury)], [ben.key])
    w.buy(ben, mint, 2 * SOL)
    w.sell(ann, mint, w.tokens(ann.coins[mint]) // 50)
    chase(w, mint)
    w.trade(ben, mint, 100_000)
    w.close(cat, mint)
    assert (w.coin(mint).aside, w.coin(mint).out) == (coin.aside, coin.out) and w.tokens(p.sol_vault) >= coin.aside
    w.send([w.pad.keep(mint)], [ben.key], fails=Err.EARLY)
    w.next(PATIENCE - (w.slot - coin.ended) - 1)
    parts = 0
    while w.coin(mint).aside and parts < most:
        w.send([w.pad.keep(mint)], [ben.key], fails=Err.EARLY)
        w.next()
        w.send([w.pad.keep(mint)], [ben.key])
        if parts == 1:
            w.buy(ben, mint, 2 * SOL)
        w.next(PAUSE - 1)
        parts += 1
    if w.coin(mint).aside:
        w.send(move_ixs(w, ben, mint), [ben.key])
        w.send([w.pad.collect(mint)], [ben.key], fails=Err.KEY)
        trade_on_raydium(w, ben, mint, 10 * SOL)
        w.send([w.pad.collect(mint)], [ben.key])
        w.send([w.pad.collect(mint)], [ben.key], fails=Err.NOTHING)
    assert not w.coin(mint).aside and not w.coin(mint).out
    w.keep()
    for steps in both:
        w.send(steps, [ben.key], fails=Err.MOVED)
    w.buy(ann, mint, 3 * SOL)
    chase(w, mint)
    w.trade(cat, mint, 200_000)
    w.close(ben, mint)
    w.sell(ann, mint, w.tokens(ann.coins[mint]) // 50)
    w.send([w.pad.claim_creator(ann.id, mint)], [ann.key])
    w.send([w.pad.claim_protocol(mint, w.treasury)], [ben.key])
    w.keep()


def closed_at(reply: Reply) -> int:
    (_, price, _, _), = reply.of(Event.PERP_BUY_REDUCES) + reply.of(Event.PERP_SELL_REDUCES)
    return price


def ends_of_band(coin: Coin, buys: bool) -> tuple[int, int]:
    """The best price that a close can have, and the worst, beyond which Core refuses it."""
    band, spread = coin.im - coin.mm, coin.spread_bps
    if buys:
        return -(-coin.mark * (c.BPS - band) // c.BPS * (c.BPS + spread) // c.BPS), coin.mark + coin.mark * band // c.BPS
    return coin.mark * (c.BPS + band) // c.BPS * (c.BPS - spread) // c.BPS, coin.mark - coin.mark * band // c.BPS


def outgrown(book: Book) -> None:
    """The pool shrinks until a long at the limit would be more than 12% of its coins. The price waits until some of it closes."""
    w = Recorded(book, "a long that has grown too large")
    ann, ben, mint = pooled(w, 0)
    w.trade(ben, mint, room(w, mint, True))
    w.buy(ann, mint, 120 * SOL)
    until_it_waits(w, mint)
    w.trade(ben, mint, -w.position(ben, mint) * SU // COIN // 3, reduce=True)
    assert not waits(w, mint)
    w.keep()


def crowded(book: Book, longs: bool) -> None:
    """The price of a 5x coin rises until one side has more of the pool's coins than Core's band is wide. Nobody gets a new position on the
    other side. Who has one closes it at the last price of the band, and `relief` pays the rest, but not for all of it at once. In the
    large side a small part closes at the other end of the band."""
    w = Recorded(book, f"very many {'longs' if longs else 'shorts'}", ConfigTerms(fee_vault_bps=2_500))
    ann, ben, mint = pooled(w, 2)
    cat, way = w.user(10_000), 1 if longs else -1
    w.deposit(cat, 100 * SOL)
    most = room(w, mint, longs)
    w.trade(ben, mint, way * most)
    w.trade(cat, mint, -way * most * 3 // 5)
    w.buy(ann, mint, 50 * SOL)
    chase(w, mint, cat if longs else ben)
    w.trade(cat, mint, -way * 1_000, fails=Err.LIMIT)
    w.keep()
    held = abs(w.position(cat, mint)) * SU // COIN
    w.trade(cat, mint, way * held, reduce=True, fails=c.Err.EXEC_PRICE_CLAMP)
    _, worst = ends_of_band(w.coin(mint), longs)
    # a very small trade in front of him brings the curve a little ahead of Core's price. That does not stop him
    w.buy(ann, mint, 50_000) if longs else w.sell(ann, mint, 100 * COIN)
    coin = w.coin(mint)
    assert way * (coin.exit() - coin.mark) > 0
    assert closed_at(w.trade(cat, mint, way * (held * 3 // 4), reduce=True)) == worst
    w.trade(cat, mint, way * (held // 4), reduce=True, fails=c.Err.EXEC_PRICE_CLAMP)
    w.keep()
    best, _ = ends_of_band(w.coin(mint), not longs)
    assert closed_at(w.trade(ben, mint, -way * 50_000, reduce=True)) == best
    # the fees of two large trades pay for the rest, once the price is where it goes
    w.sell(ann, mint, w.buy(ann, mint, 20 * SOL).of(Event.BUY)[0][1])
    chase(w, mint, ben)
    w.close(cat, mint)
    w.keep()


def few_fees(book: Book) -> None:
    """Hardly anybody trades longs and shorts of this coin. Its fund is empty before the bankruptcy buffer has what it should, and whatever
    the next trades bring goes there, also when the vault calls its money back."""
    w = Recorded(book, "an empty fund")
    ann, ben, cat = (w.user(10_000) for _ in range(3))
    mint = w.launch(ann, 0)
    w.buy(ann, mint, 50 * SOL)
    w.next()
    w.tend(mint)
    assert w.coin(mint).fund == 0
    for user in ben, cat:
        w.deposit(user, SOL)
    w.trade(ben, mint, -room(w, mint, False))
    for back in 0, 1, 0:
        w.trade(cat, mint, room(w, mint, True))
        w.next(4)
        w.close(cat, mint)
        before = w.market(mint).bankruptcyBuffer
        w.next(4)
        w.tend(mint, back)
        assert w.coin(mint).fund == 0 and w.market(mint).bankruptcyBuffer > before
    w.keep()
    w.close(ben, mint)
    w.next()
    w.tend(mint)


def behind_a_sale(book: Book, tier: int) -> None:
    """In one transaction somebody sells coins, asks for more than fits, and buys the coins back. The limit counts the coins that the
    pool's money buys at Core's price, so the sale does not raise it."""
    w = Recorded(book, f"a sale in front of an order, tier {tier}")
    ann, ben, mint = pooled(w, tier)
    w.deposit(ann, 20 * SOL)
    for buys in True, False:
        w.next(2)
        w.tend(mint)
        coin, most = w.coin(mint), room(w, mint, buys)
        places, part = (ann.id, mint, ann.coins[mint]), coin.step * 3 // 2
        order = w.trade_ix(ann, mint, buys, 10**10)
        w.send([w.pad.sell(*places, coin.y * part // c.BPS), order, w.pad.buy(*places, coin.x * part // c.BPS)], [ann.key])
        assert 0 < abs(w.position(ann, mint)) * SU // COIN < most
        w.keep()
        w.close(ann, mint)


def crash(book: Book, tier: int) -> None:
    """The only holder sells everything while somebody is short up to the limit. The price follows as far as the vault has money for the
    margins, and it goes on when half of the short closes."""
    w = Recorded(book, f"a crash with a short, tier {tier}")
    ann, ben = w.user(10_000), w.user(10_000)
    mint = w.launch(ann, tier)
    w.buy(ann, mint, (8, 5, 3)[tier] * SOL)
    w.next()
    w.tend(mint)
    w.deposit(ben, 10 * SOL)
    w.trade(ben, mint, -room(w, mint, False))
    w.next(2)
    w.tend(mint)
    w.keep()
    everything = w.tokens(ann.coins[mint])
    w.send([w.pad.tend(mint, 1), w.pad.sell(ann.id, mint, ann.coins[mint], everything)], [ann.key])
    until_it_waits(w, mint)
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
    w.buy(ann, mint, 30 * SOL)
    w.next(2)
    w.tend(mint)
    for user, m, sign, share in (ben, mint, 1, 85), (cat, other, 1, 35), (cat, mint, 1, 45), (dan, mint, -1, 10):
        if user is dan:
            w.deposit(dan, 150 * MILLI)
        most = w.equity(user) * c.BPS // w.coin(m).im * share // 100 * c.CONTRACT // max(1, w.market(m).markPrice)
        w.send([w.pad.tend(m), w.refresh_ix(user), w.trade_ix(user, m, (sign > 0) == longs, most)], [user.key])
        w.next(2)
    for turn in range(40):
        if turn > 17 and w.count["core 15"] > 1:
            break
        if longs:
            w.sell(ann, mint, w.tokens(ann.coins[mint]) // 8)
        else:
            w.buy(ann, mint, 3500 * MILLI)
        for _ in range(2):
            w.next(4)
            if keeper.late(w, mint) * 2_000 > w.coin(mint).x:
                keeper.collect(w, mint)
            w.tend(mint)
        for user in ben, cat:
            crowd.takeover(user, mint)
    assert w.count["core 15"] > 1
    w.keep()


def main(seed: str = "", out: str = str(OUT)) -> None:
    assert raydium.is_here(), "node scripts/raydium.ts brings Raydium's program"
    book = Book(seed)
    roles(book)
    for tier in range(3):
        ending(book, tier)
        fall(book, tier)
        called_back(book, tier)
    for tier, tends, longs in (1, 28, False), (1, 32, True), (0, 52, False), (2, 50, True):
        rally(book, tier, tends, longs)
    for longs in True, False:
        alone(book, longs)
        crowded(book, longs)
    outgrown(book)
    few_fees(book)
    first = ConfigTerms()
    little = first.out // 15
    for tier, most, terms in (1, 0, first), (2, 3, first), (0, 99, replace(first, lp=first.lp + first.out - little, out=little)):
        sold_out(book, tier, most, terms)
    for tier in range(3):
        behind_a_sale(book, tier)
        crash(book, tier)
        for longs in True, False:
            squeeze(book, tier, longs)
    for tier, steps in enumerate((60, 90, 90)):
        w = Recorded(book, f"one coin at {(2, 3, 5)[tier]}x, and four people")
        Wanderer(w, 1, tier).wander(steps)
        w.keep()
    w = Recorded(book, "people trade three coins")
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
