"""Wrong accounts at every place of every instruction, and the attacks that need more than one wrong account.

Each wrong transaction must be refused and change nothing, or it is harmless for one of the reasons in `why_harmless`.

    .venv/Scripts/python.exe tests/test_accounts.py [name of a test ...]
"""
import sys
from collections import Counter
from contextlib import contextmanager
from functools import cache
from pathlib import Path
from random import Random
from struct import pack
from typing import Callable, Iterable, Iterator, NamedTuple

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.instruction import AccountMeta, Instruction  # noqa: E402
from solders.pubkey import Pubkey  # noqa: E402

from lib import keeper as k  # noqa: E402
from lib.core import Err as CoreErr  # noqa: E402
from lib.core import INSTRUCTIONS_SYSVAR, SYSTEM_PROGRAM, TOKEN_PROGRAM, _r, _s, _w  # noqa: E402
from lib.core import Ask, Market, Order, Portfolio, Side, Status, Terms, encode_request, margin_of, markets_of  # noqa: E402
from lib.pad import PATIENCE, RAYDIUM, RAYDIUM_AUTHORITY, RAYDIUM_FEES, Coin, Config, Err, Event, Op, Pad  # noqa: E402
from lib.raydium import AMM_CONFIG, is_here  # noqa: E402
from lib.tokens import ATA_PROGRAM, SOL_MINT, create_ata, pay, sync, transfer  # noqa: E402
from lib.world import COIN, MILLI, PAD_PROGRAM, SOL, Reply, World  # noqa: E402
from lib.wrong import STRANGER, TOKEN_2022, Bank, Changes, Lab, State, mixtures, run, swap, with_accounts, with_data  # noqa: E402

FAKE = Pubkey.from_bytes(b"the same program somewhere else.")  # a copy of the pad, with an admin of its own


class Town:
    """Two coins with markets, positions and debts, a third that is sold out and waits for Raydium, and what an attacker can make: a copy of
    the pad with its own coin, a dex of his own whose maker names our coin, and blank accounts that belong to the pad and to Core. Everybody
    has an account for wrapped SOL, and every mover has one with SOL in it."""

    def __init__(self):
        w = self.w = World()
        self.pad, self.core = w.pad, w.core
        self.ann, self.bob, self.cat, self.eve = (w.user(400) for _ in range(4))
        self.people = {"ann": self.ann, "bob": self.bob, "cat": self.cat, "eve": self.eve}
        self.c = w.launch(self.cat, 2)
        w.buy(self.cat, self.c, 100 * SOL)
        w.next(PATIENCE)
        self.a, self.b = w.launch(self.ann, 1), w.launch(self.bob, 0)
        for user in self.people.values():
            w.wrap(user, 20 * SOL)
        for mint in self.a, self.b:
            w.buy(self.cat, mint, 20 * SOL)
            w.buy(self.eve, mint, SOL)
        for _ in range(30):
            w.next(2)
            w.tend(self.a)
            w.tend(self.b)
        for user in self.cat, self.eve:
            w.deposit(user, 10 * SOL)
        for mint in self.a, self.b:
            w.long(self.cat, mint, 750_000)
            w.short(self.eve, mint, 250_000)

        lab = self.lab = Lab(w)
        w.vm.add_program(FAKE, PAD_PROGRAM.read_bytes())
        lab.owners.append(FAKE)
        self.fake = fake = Pad(FAKE, w.core_id)
        # a salt that nobody has used, whose mints may be launched here and there
        self.salt = next(salt for salt in iter(lambda: w.salt(self.eve.id), None) if bytes(fake.mint_of(self.eve.id, salt))[0] > 6)
        self.f = fake.mint_of(self.eve.id, self.salt)
        lab.accepted(fake.init_config(w.admin.pubkey(), self.eve.id, AMM_CONFIG))
        lab.accepted([fake.new_mint(self.eve.id, self.salt), fake.launch(self.eve.id, self.f), fake.open(self.eve.id, self.f)])
        self.eve.coins[self.f] = w.token_account(self.f, self.eve.id, 0)
        lab.accepted(fake.buy(self.eve.id, self.f, self.eve.coins[self.f], 10 * SOL))
        for pad, mint in (self.pad, self.a), (self.pad, self.b), (self.pad, self.c), (fake, self.f):
            mover, money = pad.of(mint).mover, pad.pool_of(mint).mover_sol
            accounts = [create_ata(self.eve.id, mover, token) for token in (SOL_MINT, mint)]
            lab.accepted([*accounts, pay(self.eve.id, money, SOL), sync(money)])
        w.next()
        lab.accepted(fake.tend(self.f))
        self.own = lab.own_dex(self.eve, w.places(self.a).coin)
        w.tend(self.a)
        w.tend(self.b)
        w.refresh(self.cat)
        w.refresh(self.eve)
        self.known = self.names()

    @contextmanager
    def undone(self) -> Iterator[None]:
        """Afterwards the bank and the clock are as before."""
        before, slot = self.lab.bank(), self.w.slot
        try:
            yield
        finally:
            self.lab.restore(before)
            self.w.next(slot - self.w.slot)

    def describe(self, ix: Instruction, bad: Instruction) -> str:
        """What is different in the wrong instruction."""
        names = {key: name for name, key in self.known.items()}
        parts = [f"{i} is {names.get(b.pubkey, b.pubkey)}" + " s" * b.is_signer + " w" * b.is_writable
                 for i, (a, b) in enumerate(zip(ix.accounts, bad.accounts)) if a != b]
        return ", ".join(parts) + f" ({len(bad.accounts)} accounts, {len(bytes(bad.data))} bytes)"

    def names(self) -> dict[str, Pubkey]:
        w, own = self.w, self.own
        known = {"no account": w.new_key().pubkey(), "System": SYSTEM_PROGRAM, "Token": TOKEN_PROGRAM, "Token-2022": TOKEN_2022,
                 "Core": w.core_id, "pad": w.pad_id, "copy of the pad": FAKE, "instructions": INSTRUCTIONS_SYSVAR,
                 "SOL": SOL_MINT, "treasury": w.treasury, "admin": w.admin.pubkey(), "own dex": own.core.dex,
                 "own market": own.market, "own maker": own.maker, "Raydium": RAYDIUM, "its authority": RAYDIUM_AUTHORITY,
                 "its fees": RAYDIUM_FEES, "its config": AMM_CONFIG, "associated accounts": ATA_PROGRAM}
        for name, owner, size in (("zeros like a coin", w.pad_id, Coin.SIZE), ("zeros like a config", w.pad_id, Config.SIZE),
                                  ("zeros like a market", w.core_id, Market.SIZE),
                                  ("zeros like a portfolio", w.core_id, Portfolio.SIZE)):
            known[name] = w.new_key().pubkey()
            self.lab.put(known[name], (owner, SOL, bytes(size)))
        for which, pad, mint in (("our", self.pad, self.a), ("other", self.pad, self.b), ("sold out", self.pad, self.c),
                                 ("fake", self.fake, self.f)):
            known |= {f"{which} {name}": key for name, key in vars(pad.of(mint)).items()}
            known |= {f"{which} {name}": key for name, key in vars(pad.pool_of(mint)).items() if which in ("sold out", "fake")}
            known |= {f"{which} {name}": getattr(pad, name) for name in ("config", "dex", "core_vault") if which in ("our", "fake")}
            known |= {f"{which} coins of {name}": user.coins[mint] for name, user in self.people.items() if mint in user.coins}
        for name, user in self.people.items():
            known |= {name: user.id, f"wrapped SOL of {name}": user.wrapped}
        return known | {f"portfolio of {name}": self.pad.portfolio_of(self.people[name].id) for name in ("cat", "eve")}


# one good instruction of every kind, in a state in which it does all its work


def launched(t: Town) -> Pubkey:
    mint = t.pad.mint_of(t.eve.id, t.salt)
    t.lab.accepted([t.pad.new_mint(t.eve.id, t.salt), t.pad.launch(t.eve.id, mint)])
    return mint


def init_config(t: Town) -> Instruction:
    for key in t.pad.config, t.pad.dex, t.pad.core_vault:
        t.lab.put(key, None)
    return t.pad.init_config(t.w.admin.pubkey(), t.w.treasury, AMM_CONFIG)


def launch(t: Town) -> Instruction:
    t.lab.accepted(t.pad.new_mint(t.eve.id, t.salt))
    return t.pad.launch(t.eve.id, t.pad.mint_of(t.eve.id, t.salt))


def open_all(t: Town) -> Instruction:
    return t.pad.open(t.cat.id, launched(t))


def open_market(t: Town) -> Instruction:
    ix = t.pad.open(t.cat.id, launched(t))
    t.lab.accepted(swap(ix, 4, t.w.places(t.a).market))
    return ix


def open_maker(t: Town) -> Instruction:
    ix = t.pad.open(t.cat.id, launched(t))
    t.lab.accepted(swap(ix, 5, t.w.places(t.a).maker))
    return ix


def tend_pays(t: Town) -> Instruction:
    """More positions and a higher price: money for the buffer and for the vault's portfolio, a price, a refresh."""
    t.w.deposit(t.ann, 10 * SOL)
    t.w.long(t.ann, t.a, 700_000)
    t.w.buy(t.cat, t.a, 20 * SOL)
    t.w.next(2)
    return t.pad.tend(t.a)


def tend_brings_back(t: Town) -> Instruction:
    t.w.next(2)
    return t.pad.tend(t.a, back=1)


def tend_empties(t: Town) -> Instruction:
    """Somebody has given the market's buffer more than it needs."""
    t.lab.accepted(t.core.deposit_bankruptcy_buffer(t.w.places(t.a).market, t.eve.id, t.eve.wrapped, 5 * SOL))
    t.w.next(2)
    return t.pad.tend(t.a)


def tend_clears(t: Town) -> Instruction:
    """The only long was broke. The vault has units on the other side, and no contract."""
    w, market = t.w, t.w.places(t.a).market
    for user in t.cat, t.eve:
        w.close(user, t.a)
    w.deposit(t.bob, 750_000 * w.market(t.a).markPrice // 10**4 * 37 // 100)
    w.long(t.bob, t.a, 750_000)
    w.sell(t.cat, t.a, w.tokens(t.cat.coins[t.a]) * 9 // 10)
    while w.equity(t.bob) >= 0:
        w.next(2)
        k.collect(w, t.a)
        w.tend(t.a)
    t.lab.accepted(t.core.liquidate(t.pad.portfolio_of(t.bob.id), [market]))
    place = w.maker(t.a).in_market(market)
    assert place.rawBasis and w.market(t.a).oiShort == 0
    return t.pad.tend(t.a)


def tend_ends(t: Town) -> Instruction:
    """A market that nobody needs any more: its buffer comes back, what Core cannot give to anybody is a reward, and the vault's portfolio
    is free."""
    w, at = t.w, t.w.places(t.a)
    t.lab.accepted(t.core.deposit_cross_margin_buffer(at.market, t.eve.id, t.eve.wrapped, 10 * MILLI))
    w.next(1_512_001)
    w.tend(t.b)
    t.lab.accepted(t.core.start_wind_down(at.market))
    for key in t.pad.portfolio_of(t.cat.id), t.pad.portfolio_of(t.eve.id), at.maker:
        t.lab.accepted([t.core.refresh(key, markets_of(Portfolio.decode(w.data(key)))), t.core.clear_dead_leg(at.market, key)])
    w.next()
    t.lab.accepted(t.core.resolve_market(at.market))
    for key in t.pad.portfolio_of(t.cat.id), t.pad.portfolio_of(t.eve.id), at.maker:
        if place := Portfolio.decode(w.data(key)).in_market(at.market):
            t.lab.accepted(t.core.claim_resolved(at.market, key, place.place))
    assert w.market(t.a).rewardAccrued and w.market(t.a).bankruptcyBuffer and w.maker(t.a).capital
    return t.pad.tend(t.a)


def accept(account: str):
    def scene(t: Town) -> Instruction:
        key, role = (t.pad.config, t.w.admin.pubkey()) if account == "config" else (t.w.places(t.a).coin, t.ann.id)
        t.lab.accepted(t.pad.offer(role, key, t.eve.id))
        return t.pad.accept(t.eve.id, key)
    return scene


SCENES = {
    "init_config": init_config,
    "set_config": lambda t: t.pad.set_config(t.w.admin.pubkey(), t.w.treasury, AMM_CONFIG, t.w.terms),
    "new_mint": lambda t: t.pad.new_mint(t.eve.id, t.salt),
    "launch": launch,
    "open, all": open_all,
    "open, the market is there": open_maker,
    "open, the maker is there": open_market,
    "open, nothing to do": lambda t: t.pad.open(t.cat.id, t.a),
    "buy": lambda t: t.pad.buy(t.eve.id, t.a, t.eve.coins[t.a], SOL),
    "buy, the last one": lambda t: t.pad.buy(t.eve.id, t.a, t.eve.coins[t.a], 120 * SOL),
    "sell": lambda t: t.pad.sell(t.eve.id, t.a, t.eve.coins[t.a], 10**13),
    "tend, nothing to do": lambda t: t.pad.tend(t.a),
    "tend, money goes to Core": tend_pays,
    "tend, money comes back": tend_brings_back,
    "open_portfolio": lambda t: t.pad.open_portfolio(t.bob.id),
    "claim_creator": lambda t: t.pad.claim_creator(t.ann.id, t.a),
    "claim_protocol": lambda t: t.pad.claim_protocol(t.a, t.w.treasury),
    "offer, coin": lambda t: t.pad.offer(t.ann.id, t.w.places(t.a).coin, t.eve.id),
    "offer, config": lambda t: t.pad.offer(t.w.admin.pubkey(), t.pad.config, t.eve.id),
    "accept, coin": accept("coin"),
    "accept, config": accept("config"),
    "quote, inside Core's op 23": lambda t: t.w.trade_ix(t.eve, t.a, True, 10_000),
    "tend, the buffer is too full": tend_empties,
    "tend, units without a contract": tend_clears,
    "tend, the market has ended": tend_ends,
    "collect": lambda t: t.pad.collect(t.c),
    "keep": lambda t: t.pad.keep(t.c),
}
if is_here():
    SCENES["migrate"] = lambda t: t.pad.migrate(t.eve.id, t.c, AMM_CONFIG)


# what may be accepted


class Case(NamedTuple):
    """A good instruction, and the bank before and after it."""

    ix: Instruction
    start: Bank
    right: Bank


def signers(ix: Instruction) -> set[Pubkey]:
    return {m.pubkey for m in ix.accounts if m.is_signer}


def moves(good: Instruction, bad: Instruction) -> dict[int, tuple[Pubkey, Pubkey]]:
    """The places at which another account stands: which one there was, and which one there is."""
    return {i: (a.pubkey, b.pubkey) for i, (a, b) in enumerate(zip(good.accounts, bad.accounts)) if a.pubkey != b.pubkey}


def after(changes: Changes) -> dict[Pubkey, State | None]:
    return {key: new for key, (_, new) in changes.items()}


def tokens(state: State) -> int:
    return int.from_bytes(state[2][64:72], "little") if len(state[2]) == 165 else 0


def paid(lab: Lab, case: Case, bad: Instruction) -> bool:
    """The accounts of the wrong instruction paid and received what those of the good one would have, and whoever is poorer now has signed.
    The coin account signs for its vaults, and in `collect` the mover for his account."""
    now, bank, moved = lab.bank(), dict(case.right), moves(case.ix, bad).values()
    for old, _ in moved:
        bank[old] = case.start[old]
    for old, new in moved:
        owner, lamports, data = case.start[new]
        if gain := tokens(case.right[old]) - tokens(case.start[old]):
            data = data[:64] + (tokens(case.start[new]) + gain).to_bytes(8, "little") + data[72:]
        bank[new] = owner, lamports + case.right[old][1] - case.start[old][1], data
    poorer = {Pubkey(state[2][32:64]) if len(state[2]) == 165 else key for key, state in now.items()
              if state[1] < case.start[key][1] or tokens(state) < tokens(case.start[key])}
    signs = (0, 2) if bad.data[0] == Op.COLLECT else (1,)
    return now == bank and poorer <= signers(bad) | {bad.accounts[place].pubkey for place in signs}


def named(lab: Lab, case: Case, bad: Instruction) -> bool:
    """Only the treasury and the record of Raydium in the config are others."""
    config = bad.accounts[1].pubkey
    owner, lamports, data = case.right[config]
    for place, at in zip((5, 9) if bad.data[0] == Op.INIT_CONFIG else (2, 3), (176, 496)):
        data = data[:at] + bytes(bad.accounts[place].pubkey) + data[at + 32:]
    return bad.accounts[0].is_signer and lab.bank() == case.right | {config: (owner, lamports, data)}


def rewarded(lab: Lab, case: Case, bad: Instruction) -> bool:
    """Another account got what the move leaves over, for which nobody signs, or another account of the mover was used up by it."""
    bank = dict(case.right)
    for place, (old, new) in moves(case.ix, bad).items():
        bank[old] = case.start[old]
        if place == 0:
            owner, lamports, data = case.start.get(new, (SYSTEM_PROGRAM, 0, b""))
            bank[new] = owner, lamports + case.right[old][1] - case.start[old][1], data
        else:
            del bank[new]
    return lab.bank() == bank


def finished(lab: Lab, case: Case, bad: Instruction) -> bool:
    """The good instruction after it makes the rest. The payers together have paid the same."""
    lab.accepted(case.ix)
    payers = {case.ix.accounts[0].pubkey, bad.accounts[0].pubkey}

    def without(bank: Bank) -> tuple[Bank, int]:
        return {k: v for k, v in bank.items() if k not in payers}, sum(bank[k][1] for k in payers)

    return bad.accounts[0].is_signer and without(lab.bank()) == without(case.right)


PAYS = "the signer pays, or it is his money, and he names who gets it"
ALLOWED = {  # at which places another account may stand, what must be true then, and why that is harmless
    Op.INIT_CONFIG: ({5, 9}, named, "the admin names the treasury and Raydium's config"),
    Op.SET_CONFIG: ({2, 3}, named, "the admin names the treasury and Raydium's config"),
    Op.OPEN: (set(range(10)), finished, "anybody may pay, and the next open makes what was left out"),
    Op.BUY: ({0, 2}, paid, PAYS), Op.SELL: ({0, 2}, paid, PAYS),
    Op.MIGRATE: ({0, 6}, rewarded, "who sends it names who gets the rest, and any account of the mover for SOL will do"),
    Op.COLLECT: ({3}, paid, "another account of the mover, its SOL is for the coin too")}


def why_harmless(t: Town, cases: list[Case], bad: Instruction) -> str | None:
    """Why a wrong instruction, which was accepted just now, did no harm. None if there is no reason."""
    now, start = t.lab.bank(), cases[0].start
    if any(now == case.right and signers(case.ix) <= signers(bad) for case in cases):
        return "the same happens"
    if now == start:
        return "nothing happens"
    pairs = [(start.get(old), start.get(new)) for old, new in moves(cases[0].ix, bad).values()]
    if all(old and old == new and old[0] in (t.w.pad_id, t.w.core_id) for old, new in pairs):
        return "cannot exist, only its program writes such an account"
    places, holds, reason = ALLOWED.get(bad.data[0], (set(), None, None))
    for case in cases:
        if moves(case.ix, bad).keys() <= places and holds(t.lab, case, bad):
            return reason
    return None


# the matrix


@cache
def town() -> Town:
    return Town()


class Outcome(NamedTuple):
    scene: str
    ix: Instruction
    bad: Instruction
    reply: Reply
    why: str  # "refused", or why it is harmless


def outcomes(wrong: Callable[[Town, Instruction], Iterable[Instruction]]) -> Iterator[Outcome]:
    """Each good instruction with each wrong version of it. Fails at the end if one was accepted without a reason."""
    t, bad_ones = town(), []
    lab = t.lab
    for name, scene in SCENES.items():
        with t.undone():
            ix = scene(t)
            tries, start, cases = list(wrong(t, ix)), lab.bank(), []  # `wrong` may forge accounts
            lab.accepted(ix)
            lab.undo()
            for good in ix, *(with_accounts(ix, other.accounts) for other in relatives(t, ix)):
                if lab.send(good).error is None:
                    cases.append(Case(good, start, lab.bank()))
                    lab.restore(start)
            for bad, reply, _ in lab.each(tries):
                why = "refused" if reply.error is not None else why_harmless(t, cases, bad)
                if why is None:
                    bad_ones.append(f"{name}: {t.describe(ix, bad)}")
                yield Outcome(name, ix, bad, reply, why)
    assert not bad_ones, f"{len(bad_ones)} accepted without a reason:\n  " + "\n  ".join(bad_ones)


def reasons(found: Iterable[Outcome]) -> str:
    return ", ".join(f"{n:,} {why}" for why, n in Counter(o.why for o in found).most_common())


def every_known_account(t: Town, ix: Instruction) -> Iterator[Instruction]:
    """Every account of the town and of the instruction itself at every place. A wallet signs, and does not sign."""
    for place, meta in enumerate(ix.accounts):
        for key in dict.fromkeys([*t.known.values(), *(m.pubkey for m in ix.accounts)]):
            if key != meta.pubkey:
                yield swap(ix, place, key, signs=False)
                if key in t.lab.keys:
                    yield swap(ix, place, key, signs=True)


def twins(t: Town, ix: Instruction) -> Iterator[Instruction]:
    """The right bytes at another address: with the same owner, with a stranger's program, with Token-2022."""
    for place, meta in enumerate(ix.accounts):
        if t.lab.vm.get_account(meta.pubkey):
            for owner in None, STRANGER, TOKEN_2022:
                yield swap(ix, place, t.lab.twin(meta.pubkey, owner))


def other_flags(t: Town, ix: Instruction) -> Iterator[Instruction]:
    """One flag taken away or added. Only wallets can sign."""
    for place, meta in enumerate(ix.accounts):
        yield swap(ix, place, writes=not meta.is_writable)
        if meta.pubkey in t.lab.keys:
            yield swap(ix, place, signs=not meta.is_signer)


def other_shapes(t: Town, ix: Instruction) -> Iterator[Instruction]:
    """One account less, one more, less data, more data."""
    metas, data = list(ix.accounts), bytes(ix.data)
    for place in range(len(metas)):
        yield with_accounts(ix, metas[:place] + metas[place + 1:])
    for key in t.known.values():
        yield with_accounts(ix, metas + [_r(key)])
        yield with_accounts(ix, [_r(key)] + metas)
    for other in data[:-1], data[:1], b"", data + b"\0", data + bytes(8), data + data:
        if other != data:
            yield with_data(ix, other)


def relatives(t: Town, ix: Instruction) -> list[Instruction]:
    """The same instruction for the other coins, for the coin of the copy, from another user, or in the attacker's own dex."""
    pad, fake, a, b, c, f, w = t.pad, t.fake, t.a, t.b, t.c, t.f, t.w
    ann, bob, cat, eve, admin = t.ann.id, t.bob.id, t.cat.id, t.eve.id, w.admin.pubkey()
    if ix.program_id == w.core_id:
        own, theirs, others = t.own, fake.of(f), len(ix.accounts) - 7
        order = Order(True, 10_000, 10**12)
        return [w.trade_ix(t.eve, b, True, 10_000), w.trade_ix(t.cat, a, True, 10_000),
                own.core.trade_with_matcher(own.taker, eve, own.maker, w.pad_id, pad.of(a).coin,
                                            [own.market] * others, {own.market: order}),
                w.core.trade_with_matcher(pad.portfolio_of(eve), eve, theirs.maker, FAKE, theirs.coin,
                                          [theirs.market] * others, {theirs.market: order})]
    mint = pad.mint_of(eve, t.salt)

    def spot(op: str) -> list[Instruction]:
        return [getattr(p, op)(u.id, m, u.coins[m], 1)
                for p, m, u in ((pad, b, t.eve), (fake, f, t.eve), (pad, a, t.cat), (pad, b, t.cat), (pad, c, t.cat))]

    in_own_dex = pad.tend(a)
    for place, key in (1, t.own.market), (2, t.own.maker), (5, t.own.core.dex), (7, t.own.core.vault):
        in_own_dex = swap(in_own_dex, place, key)
    return {
        Op.INIT_CONFIG: lambda: [fake.init_config(admin, eve, AMM_CONFIG)],
        Op.SET_CONFIG: lambda: [fake.set_config(admin, eve, AMM_CONFIG, w.terms)],
        Op.NEW_MINT: lambda: [fake.new_mint(cat, t.salt)],
        Op.LAUNCH: lambda: [fake.launch(eve, mint), pad.launch(ann, a), fake.launch(eve, f)],
        Op.OPEN: lambda: [pad.open(eve, b), pad.open(eve, c), fake.open(eve, f), fake.open(cat, mint)],
        Op.BUY: lambda: spot("buy"),
        Op.SELL: lambda: spot("sell"),
        Op.TEND: lambda: [pad.tend(b), pad.tend(c), fake.tend(f), in_own_dex],
        Op.OPEN_PORTFOLIO: lambda: [fake.open_portfolio(ann)],
        Op.CLAIM_CREATOR: lambda: [pad.claim_creator(bob, b), pad.claim_creator(cat, c), fake.claim_creator(eve, f)],
        Op.CLAIM_PROTOCOL: lambda: [*(pad.claim_protocol(mint, w.treasury) for mint in (b, c)), fake.claim_protocol(f, eve)],
        Op.OFFER: lambda: [pad.offer(ann, pad.of(a).coin, eve), pad.offer(bob, pad.of(b).coin, eve), pad.offer(cat, pad.of(c).coin, eve),
                           pad.offer(admin, pad.config, eve), fake.offer(admin, fake.config, eve)],
        Op.ACCEPT: lambda: [pad.accept(cat, pad.of(b).coin), pad.accept(cat, pad.config), fake.accept(cat, fake.of(f).coin)],
        Op.MIGRATE: lambda: [pad.migrate(eve, b, AMM_CONFIG), fake.migrate(eve, f, AMM_CONFIG)],
        Op.COLLECT: lambda: [pad.collect(b), fake.collect(f)],
        Op.KEEP: lambda: [pad.keep(b), fake.keep(f)],
    }[ix.data[0]]()


def mixed(t: Town, ix: Instruction) -> Iterator[Instruction]:
    """Some accounts from the good instruction, the others from a relative."""
    for other in relatives(t, ix):
        yield from mixtures(ix, other)


def several_changes(t: Town, ix: Instruction) -> Iterator[Instruction]:
    """Two to five changes at once, 300 times: mostly another account of the same kind, else any account, another flag, or two
    accounts that change places. Anybody can make the token accounts of a coin a second time, so their twins take part."""
    rnd, bank, last = Random(3), t.lab.bank(), len(ix.accounts) - 1

    def kind(key: Pubkey) -> tuple[Pubkey, int] | None:
        state = bank.get(key)
        return state and (state[0], len(state[2]))

    keys = dict.fromkeys([*t.known.values(), *(m.pubkey for good in (ix, *relatives(t, ix)) for m in good.accounts)])
    keys = [*keys, *(t.lab.twin(m.pubkey) for m in ix.accounts if kind(m.pubkey) == (TOKEN_PROGRAM, 165))]
    bank = t.lab.bank()
    for _ in range(300):
        metas = list(ix.accounts)
        for _ in range(rnd.randint(2, 5)):
            place, change = rnd.randint(0, last), rnd.random()
            old = metas[place]
            if change < 0.1:
                metas[place] = AccountMeta(old.pubkey, old.is_signer, not old.is_writable)
            elif change < 0.2:
                other = rnd.randint(0, last)
                metas[place], metas[other] = metas[other], old
            else:
                key = rnd.choice([k for k in keys if change < 0.4 or kind(k) == kind(ix.accounts[place].pubkey)])
                metas[place] = AccountMeta(key, key in t.lab.keys, old.is_writable)
        if metas != list(ix.accounts):
            yield with_accounts(ix, metas)


def test_every_known_account():
    """(a) An empty address, (b) every other account that there is, (d) the same account twice, which is always 1000."""
    found = list(outcomes(every_known_account))
    for o in found:
        if o.ix.program_id == town().w.pad_id and len({m.pubkey for m in o.bad.accounts}) < len(o.bad.accounts):
            assert o.reply.error == Err.CALL, o.reply.error
    return reasons(found)


def test_twins():
    """(c) The right content at another address, or owned by another program."""
    return reasons(outcomes(twins))


def test_flags():
    """(e) More rights than SPEC asks for change nothing. Each right that it asks for is needed in one of the scenes."""
    asked, needed, found = set(), set(), list(outcomes(other_flags))
    for o in found:
        place, old, new = next((i, a, b) for i, (a, b) in enumerate(zip(o.ix.accounts, o.bad.accounts)) if a != b)
        if old.is_signer < new.is_signer or old.is_writable < new.is_writable:
            assert o.why == "the same happens"
        elif o.ix.program_id == town().w.pad_id:
            right = Op(o.ix.data[0]).name, place, "s" if old.is_signer else "w"
            asked.add(right)
            needed |= {right} if o.why == "refused" else set()
    assert asked == needed, f"never needed: {asked - needed}"
    return reasons(found)


def test_shapes():
    """(f) Every wrong number of accounts and every wrong length of the data is 1000."""
    found = list(outcomes(other_shapes))
    for o in found:
        assert o.why == "refused" and (o.reply.error == Err.CALL or o.ix.program_id != town().w.pad_id), o.reply.error
    return reasons(found)


def test_mixtures():
    """The accounts of two good instructions in one, in every combination."""
    return reasons(outcomes(mixed))


def test_several_changes():
    return reasons(outcomes(several_changes))


# attacks that need more than wrong accounts


def test_through_another_program():
    """The attacker's program makes the call for the people who have signed. The result is the same. Only op 23 is refused,
    because `quote` wants Core's instruction at the top of the transaction."""
    t, count = town(), 0
    for scene in SCENES.values():
        with t.undone():
            ix = scene(t)
            relay = t.lab.relay([ix])
            if ix.program_id == t.w.core_id:
                t.lab.refused(relay, Err.CALLER)
                continue
            right = t.lab.accepted(ix)
            t.lab.undo()
            assert t.lab.accepted(relay) == right
            count += 1
    return f"{count} calls"


def test_money_at_an_address_before_it_is_made():
    """SPEC 5.1: lamports that somebody sent there do no harm. The payer adds what is missing. What is too much in a vault for SOL is a gift
    to the coin or to nobody."""
    t, count = town(), 0
    lab = t.lab
    for name, places in (("init_config", (1, 2, 4)), ("new_mint", (1,)), ("launch", (3, 4, 5)), ("open, all", (4, 5, 6)),
                         ("open_portfolio", (1,))):
        with t.undone():
            ix = SCENES[name](t)
            payer, start = ix.accounts[0].pubkey, lab.bank()
            lab.accepted(ix)
            right = lab.bank()
            lab.restore(start)
            wallet, had, _ = right[payer]
            for key in (ix.accounts[place].pubkey for place in places):
                owner, rent, data = right.get(key, (SYSTEM_PROGRAM, 0, b""))  # the hand is never made
                is_money = len(data) == 165 and data[:32] == bytes(SOL_MINT)
                for sent in 1, t.w.rent(0), rent - 1, rent, rent + 1, SOL:
                    if sent > 0:
                        lab.put(key, (SYSTEM_PROGRAM, sent, b""))
                        lab.accepted(ix)
                        amount = max(0, sent - rent) if is_money else tokens((owner, rent, data))
                        filled = data[:64] + amount.to_bytes(8, "little") + data[72:] if len(data) == 165 else data
                        made, richer = (owner, max(rent, sent), filled), (wallet, had + min(sent, rent), b"")
                        assert lab.bank() == right | {key: made, payer: richer}, (name, key, sent)
                        lab.restore(start)
                        count += 1
    return f"{count} gifts"


def test_only_the_pad_may():
    """SPEC 5: ops 2 and 22 need the signature of our dex, op 11 is not there. What exists cannot be made a second time."""
    t = town()
    w, lab, core, own, eve, at = t.w, t.lab, t.core, t.own, t.eve.id, t.pad.of(t.a)
    mine, cats = t.pad.portfolio_of(eve), t.pad.portfolio_of(t.cat.id)
    with t.undone():
        blank = lab.key().pubkey()
        lab.put(blank, (w.core_id, SOL, bytes(Market.SIZE)))
        terms = Terms(3_334, 1_800, 150, 0, 300, eve, eve)
        lab.refused(swap(core.create_market(blank, eve, terms), 0, signs=False), "MissingRequiredSignature")
        lab.accepted(own.core.create_market(blank, eve, terms))  # in a dex of his own he may
        matcher = core.set_matcher(mine, eve, STRANGER)
        lab.refused(swap(matcher, 3, signs=False), "MissingRequiredSignature")
        lab.refused(swap(matcher, 3, own.core.dex), CoreErr.DEX_MISMATCH)
        lab.refused(with_accounts(matcher, list(matcher.accounts)[:3]), "NotEnoughAccountKeys")  # the shape of upstream
        lab.accepted(own.core.set_matcher(own.taker, eve, STRANGER))
        trade = Instruction(w.core_id, bytes([11]) + pack("<BBQQ", 0, 0, 1_000, w.market(t.a).markPrice),
                            [_r(core.dex), _w(mine), _w(cats), _s(eve), _s(t.cat.id), _w(at.market)])
        lab.refused(trade, "InvalidInstructionData")
        for again, places in ((core.init_dex(eve, True), (0,)), (core.create_market(at.market, eve, terms), (0, 1)),
                              (core.init_portfolio(at.maker, eve), (1,)), (core.init_portfolio(mine, eve), (1,))):
            for place in places:
                again = swap(again, place, signs=False)
            lab.refused(again, "MissingRequiredSignature")


def test_other_portfolios():
    """A user may have a second portfolio in our dex, at any address: it trades like the one of `open_portfolio`. One of
    another dex cannot take part, and nobody but the vault can be the maker."""
    t = town()
    w, lab, core, bob, at = t.w, t.lab, t.core, t.bob, t.pad.of(t.a)

    def trade(taker: Pubkey, owner: Pubkey, maker: Pubkey) -> Instruction:
        order = Order(True, 10_000, 10**12)
        return core.trade_with_matcher(taker, owner, maker, w.pad_id, at.coin, [at.market], {at.market: order})

    with t.undone():
        first, second = t.pad.portfolio_of(bob.id), lab.key().pubkey()
        lab.accepted(t.pad.open_portfolio(bob.id))
        lab.put(second, (w.core_id, lab.state(first)[1], bytes(Portfolio.SIZE)))
        lab.accepted(core.init_portfolio(second, bob.id))
        lab.accepted([core.deposit(key, bob.id, bob.wrapped, SOL) for key in (first, second)])
        one = lab.accepted(trade(first, bob.id, at.maker))
        lab.undo()
        two = lab.accepted(trade(second, bob.id, at.maker))
        assert after(one).pop(first) == after(two).pop(second)
        assert {k: v for k, v in one.items() if k != first} == {k: v for k, v in two.items() if k != second}
        for foreign in trade(t.own.taker, t.eve.id, at.maker), trade(first, bob.id, t.own.maker):
            lab.refused(foreign, "InvalidAccountData")
        for taker, maker in (at.maker, at.maker), (first, second):
            lab.refused(trade(taker, bob.id, maker), "InvalidArgument")


def test_the_matcher_of_a_stranger():
    """In a dex of his own the attacker's program is the matcher. Core gives it three accounts: its own, the maker and the
    instructions. It cannot call the pad or Core from there, because neither they nor our coin are among them."""
    t = town()
    w, lab, own, at = t.w, t.lab, t.own, t.pad.of(t.a)
    boss = lab.key().pubkey()
    with t.undone():
        maker = lab.key().pubkey()
        lab.put(maker, (w.core_id, SOL, bytes(Portfolio.SIZE)))
        lab.put(lab.script, (STRANGER, SOL, bytes(144)))
        lab.accepted([own.core.init_portfolio(maker, boss), own.core.set_matcher(maker, boss, lab.script)])
        trade = own.core.trade_with_matcher(own.taker, t.eve.id, maker, STRANGER, lab.script, [own.market],
                                            {own.market: Order(True, 1_000, 10**12)})
        given = [_w(lab.script), _r(maker), _r(INSTRUCTIONS_SYSVAR)]
        lab.play(STRANGER, given, bytes(64), [])
        lab.refused(trade, "InvalidAccountData")  # it was called, and gave no answer
        ours = w.trade_ix(t.eve, t.a, True, 1_000)
        quote = Instruction(w.pad_id, bytes([Op.QUOTE]) + bytes(63), [_w(at.coin), _r(at.maker), _r(INSTRUCTIONS_SYSVAR)])
        for call in quote, t.pad.tend(t.a), ours, trade:
            lab.play(STRANGER, given, bytes(64), [call])
            lab.refused(trade, "MissingAccount")


def test_a_takeover_of_the_vault():
    """Core lets anybody take over a position with less than the maintenance margin (op 15), and with less than 0.001 SOL. I8 keeps the
    vault above both. Here the attacker lets `tend` draw back all money that can be missed, moves the curve against the vault and tries
    after every price."""
    taken, tries = [], 0
    for tier in range(3):
        for buys in True, False:
            for worth in 2, 10, 50:  # in thousandths of a SOL. The last one is more than a side may have
                w = World()
                ann, eve, rich = (w.user(100) for _ in range(3))
                mint = w.launch(ann, tier)
                w.buy(ann, mint, (1 if buys else 30) * SOL)
                k.follow(w, mint)
                for user in eve, rich:
                    w.deposit(user, SOL)
                lab, maker, market = Lab(w), w.places(mint).maker, w.places(mint).market
                lab.accepted(w.trade_ix(eve, mint, buys, worth * MILLI * 10**6 // w.market(mint).markPrice))
                for _ in range(3):
                    w.next()
                    w.tend(mint, back=1)
                w.buy(ann, mint, 30 * SOL) if buys else w.sell(ann, mint, w.tokens(ann.coins[mint]) * 9 // 10)
                attack = [w.core.refresh(maker, [market]),
                          w.core.takeover(maker, w.pad.portfolio_of(rich.id), rich.id, [market], market)]
                for back in (0, 1) * 30:
                    if not back:
                        w.next()
                    w.tend(mint, back)
                    tries += 1
                    if lab.send(*attack).error != CoreErr.POSITION_HEALTHY:
                        fee = (w.portfolio(rich).money - SOL) / SOL
                        taken.append(f"tier {tier}, {'long' if buys else 'short'} of {worth / 1_000} SOL: the taker gets {fee:.6f} SOL")
                        break
    assert not taken, "\n  ".join(taken)
    return f"{tries} tries"


class Pair(NamedTuple):
    gain: float  # hers, in SOL
    owed: float  # what the short owed when op 12 closed it: the buffer paid no more than that
    money: float  # of the vault
    claim: float  # of all holders
    ends: int  # how often the buffer was not enough, and the market ended


def pair(tier: int, patience: int, rounds: int = 1, lone: bool = False, keeper: bool = False) -> Pair:
    """One attacker is long with one wallet and short with another, the short with the least margin, while the price rises fast.
    `lone`: she is the creator and pays for the rise herself. Otherwise somebody else buys. A keeper takes from the short whatever has less
    than the maintenance margin, and she closes as much of the long: with more of it she would only bet on the price. Without him the
    short is closed `patience` slots after it is broke, or when the price has arrived."""
    w = World()
    ann, bob, cat, kim = (w.user(500) for _ in range(4))  # bob is ann's second wallet, kim is the keeper
    mint = w.launch(ann if lone else cat, tier)
    at, his = w.places(mint), w.pad.portfolio_of(bob.id)
    w.deposit(kim, 100 * SOL)
    for user in ann, bob:
        w.open_portfolio(user)

    def cash() -> int:
        if lone:
            w.send([w.pad.claim_creator(ann.id, mint)], [ann.key])
        return w.sol(ann) + w.sol(bob)

    def rise() -> int:
        """The mark goes to the curve. Returns what the short owes if op 12 has to close it."""
        broke = 0
        for n in range(200):
            w.next(2)
            mark, curve, *_ = w.tend(mint).of(Event.PRICE)[0]
            if lone and n < 15:  # as little of the vault's money in Core as possible
                w.tend(mint, back=1)
            place, market, equity = w.portfolio(bob).in_market(at.market), w.market(mint), w.equity(bob)
            if keeper and place and place.side != Side.FLAT and equity < margin_of(place, market, market.mmBps):
                w.send(k.takeover_ixs(w, kim, his, mint), [kim.key])
                w.refresh(ann)
                w.trade(ann, mint, -(w.position(ann, mint) + w.position(bob, mint)) // 100, reduce=True)
            broke += 2 * (equity < 0)
            if broke > patience or abs(mark - curve) * 1_000 <= curve:
                break
        w.tend(mint)
        return max(0, -w.equity(bob))

    w.buy(cat, mint, 5 * SOL)
    k.follow(w, mint)
    for _ in range(20):  # the vault's money reaches Core
        w.next(2)
        w.tend(mint)
    had, owed, ends = cash(), 0, 0
    for _ in range(rounds):
        coin = w.coin(mint)
        coins = coin.base() * min(coin.max_long, coin.max_short) // 10**10
        mark = w.market(mint).markPrice
        worth, fair = coins * mark // 10**4, min(mark, coin.x * 10**10 // (coin.y + coins * COIN))
        price = fair * (10**4 - coin.spread_bps) // 10**4
        w.deposit(bob, worth * coin.im // 10**4 + coins * (mark - price) // 10**4 + 200_000)
        w.deposit(ann, worth * 2)
        w.short(bob, mint, coins, tend=False)
        w.long(ann, mint, coins, tend=False)
        w.buy(ann if lone else cat, mint, coin.x * (35, 22, 14)[tier] // 100)
        if debt := rise():
            owed += debt
            k.bury(w, his)
            if w.market(mint).status == Status.ACTIVE:
                w.tend(mint)
                k.clear_dead(w, mint)
        if lone:
            w.sell(ann, mint, w.tokens(ann.coins[mint]))
        if w.market(mint).status == Status.ACTIVE:
            k.follow(w, mint)
            for user in ann, bob, kim:
                if w.position(user, mint):
                    w.refresh(user)
                    w.close(user, mint)
        else:
            ends += 1
            k.end(w, mint)
            w.send([w.pad.open(kim.id, mint)], [kim.key])
        for user in ann, bob:
            if w.portfolio(user).withdrawable:
                w.withdraw(user, w.portfolio(user).withdrawable)
        k.follow(w, mint)
    gain, coin = cash() - had, w.coin(mint)
    money = w.tokens(at.sol_vault) - coin.owed + w.market(mint).bankruptcyBuffer + w.maker(mint).money
    return Pair(*(n / SOL for n in (gain, owed, money, coin.claim)), ends)


def test_a_pair_alone():
    """SPEC 4: the limits are set so that no lone attacker gains from a pair, also if he is the creator and nobody else watches the
    market."""
    once = {slots: pair(0, slots, lone=True) for slots in (0, 4, 6, 8)}
    line = ", ".join(f"{slots}: {one.gain:+.5f}" for slots, one in once.items())
    many = pair(0, 99, rounds=8, lone=True)
    assert all(one.gain <= 0 for one in (many, *once.values())), f"8 rounds: {many}. One round: {once}"
    assert many.money >= many.claim * 3 / 4, many  # I7: what goes into the buffer never comes from this part
    return (f"her gain by slots until the short is closed {line}; in 8 rounds {many.gain:+.5f}, in {many.ends} of them the market ended, "
            f"and the vault has {many.money:.3f} for a claim of {many.claim:.3f}")


def test_a_pair_in_a_rally():
    """SPEC 8: other people move the price. A keeper who takes the short over in time leaves her nothing but costs. If nobody comes before
    it is broke, she wins at most what the buffer paid for it."""
    lines = []
    for tier in range(3):
        kept, late = pair(tier, 0, keeper=True), [pair(tier, slots) for slots in (0, 2, 4, 99)]
        assert kept.gain < 0 and not kept.owed and not kept.ends, kept
        assert all(one.gain <= one.owed for one in late), late
        lines.append(f"tier {tier} {kept.gain:+.5f} with a keeper, " + ", ".join(f"{one.gain:+.5f} of {one.owed:.5f}" for one in late))
    return "; ".join(lines)


def as_sysvar(ix: Instruction) -> bytes:
    """What the instructions sysvar holds in a transaction with only this instruction."""
    metas = b"".join(bytes([m.is_signer | m.is_writable << 1]) + bytes(m.pubkey) for m in ix.accounts)
    body = pack("<H", len(ix.accounts)) + metas + bytes(ix.program_id) + pack("<H", len(ix.data)) + bytes(ix.data)
    return pack("<HH", 1, 4) + body + pack("<H", 0)


def test_a_false_sysvar():
    """The right content at another address. Core and `quote` both compare the address."""
    t = town()
    w, lab, at = t.w, t.lab, t.pad.of(t.a)
    with t.undone():
        trade = w.trade_ix(t.eve, t.a, True, 10_000)
        false = lab.key().pubkey()
        for owner in Pubkey.from_string("Sysvar1111111111111111111111111111111111111"), STRANGER, w.pad_id:
            lab.put(false, (owner, SOL, as_sysvar(trade)))
            coin, mark = w.coin(t.a), w.market(t.a).markPrice
            ask = Ask(True, False, Side.SHORT, coin.market_id, 10_000, mark, coin.im - coin.mm, coin.net_long)
            quote = Instruction(w.pad_id, encode_request(coin.request + 1, [ask]), [_w(at.coin), _r(at.maker), _r(false)])
            lab.refused(swap(trade, 6, false), "InvalidArgument")
            lab.refused(quote, Err.CALLER)
            lab.refused(lab.relay([quote]), Err.CALLER)
        lab.accepted(trade)


def test_a_coin_without_a_market():
    """The stored keys of the market and the maker are 0 then, which is the address of the System program."""
    t = town()
    w, lab, pad = t.w, t.lab, t.pad
    with t.undone():
        mint = launched(t)
        tend, make = pad.tend(mint), pad.open(t.cat.id, mint)
        lab.refused(tend, Err.KEY)
        lab.refused(swap(swap(tend, 1, SYSTEM_PROGRAM), 2, SYSTEM_PROGRAM), Err.CALL)  # the same account twice
        lab.accepted(swap(make, 5, pad.of(t.a).maker))  # only the market
        w.next()
        lab.refused(tend, Err.KEY)
        mark = w.market(mint).markPrice
        assert not lab.accepted(swap(pad.tend(mint, 1), 2, SYSTEM_PROGRAM))  # back = 1 gives no price
        changes = lab.accepted(swap(tend, 2, SYSTEM_PROGRAM))
        assert changes.keys() == {pad.of(mint).market, pad.of(mint).coin}
        assert w.coin(mint).mark == w.market(mint).markPrice > mark
        lab.undo()
        lab.accepted(make)
        lab.accepted([tend, w.trade_ix(t.eve, mint, True, 1_000)] if w.maker(mint).money else tend)


def frozen(state: State) -> State:
    owner, lamports, data = state
    return owner, lamports, data[:108] + b"\2" + data[109:]


def test_closed_and_frozen_accounts():
    """A token account that is closed or frozen stops the instructions that need it, and nothing else."""
    t = town()
    w, lab, pad, eve, mine = t.w, t.lab, t.pad, t.eve, t.pad.portfolio_of(t.eve.id)
    all_of_them = {
        "buy": pad.buy(eve.id, t.a, eve.coins[t.a], 10 * MILLI), "sell": pad.sell(eve.id, t.a, eve.coins[t.a], 10**12),
        "buy the other": pad.buy(eve.id, t.b, eve.coins[t.b], 10 * MILLI), "tend": pad.tend(t.a), "tend the other": pad.tend(t.b),
        "claim_creator": pad.claim_creator(t.ann.id, t.a), "claim_protocol": pad.claim_protocol(t.a, w.treasury),
        "set_config": pad.set_config(w.admin.pubkey(), w.treasury, AMM_CONFIG, w.terms), "trade": w.trade_ix(eve, t.a, True, 1_000),
        "deposit": t.core.deposit(mine, eve.id, eve.wrapped, 10 * MILLI),
        "withdraw": t.core.withdraw(mine, eve.id, eve.wrapped, 10 * MILLI, markets_of(w.portfolio(eve))),
        "collect": pad.collect(t.c), "keep": pad.keep(t.c)}
    needed_by = {eve.coins[t.a]: {"buy", "sell"}, eve.wrapped: {"deposit", "withdraw"}, pad.pool_of(t.c).mover_sol: {"collect"}}

    def stopped() -> set[str]:
        return {name for (_, reply, _), name in zip(lab.each(all_of_them.values()), all_of_them) if reply.error is not None}

    with t.undone():
        assert stopped() == set()
        for key, names in needed_by.items():
            state = lab.state(key)
            for now in None, (SYSTEM_PROGRAM, SOL, b""), frozen(state):
                lab.put(key, now)
                assert stopped() == names, (names, stopped())
            lab.put(key, state)


def test_an_empty_wallet():
    """A wallet with no SOL at all cannot get less than the rent of an account without data. What is owed waits then until there is more, or
    until the admin names a treasury that has some."""
    t = town()
    w, lab, pad, coin = t.w, t.lab, t.pad, t.pad.of(t.a).coin
    least, rich = w.rent(0), lab.key().pubkey()
    for field, wallet, claim in (("protocol_owed", w.treasury, pad.claim_protocol(t.a, w.treasury)),
                                 ("creator_owed", t.ann.id, pad.claim_creator(t.ann.id, t.a))):
        with t.undone():
            lab.put(wallet, None)
            lab.edit(coin, Coin, **{field: least - 1})
            lab.refused(claim, "InsufficientFundsForRent")
            if field == "protocol_owed":
                had = w.lamports(rich)
                lab.accepted([pad.set_config(w.admin.pubkey(), rich, AMM_CONFIG, w.terms), pad.claim_protocol(t.a, rich)])
                assert (w.lamports(rich), w.coin(t.a).protocol_owed) == (had + least - 1, 0)
                lab.undo()
            lab.edit(coin, Coin, **{field: least})
            lab.accepted(claim)
            assert lab.state(wallet) == (SYSTEM_PROGRAM, least, b"")


def test_a_delegate():
    """Token lets somebody else move a user's coins as far as the user has allowed it, and who sells them gets the SOL. The pad adds
    nothing to that."""
    t = town()
    w, lab, eve, bob, amount = t.w, t.lab, t.eve, t.bob, 10**12
    with t.undone():
        owner, lamports, data = lab.state(eve.coins[t.a])
        sell = t.pad.sell(bob.id, t.a, eve.coins[t.a], amount)
        lab.refused(sell, 4)
        for allowed, error in (amount - 1, 1), (amount, None):
            named = data[:72] + pack("<I", 1) + bytes(bob.id) + data[108:121] + pack("<Q", allowed) + data[129:]
            lab.put(eve.coins[t.a], (owner, lamports, named))
            had = w.sol(bob)
            assert lab.send(sell).error == error
            assert (w.sol(bob) > had) == (error is None)


def test_one_transaction_or_many():
    """Our instructions in any order in one transaction do the same as one by one in the same slot, or fail at the same place
    with the same error, and then none of them has happened."""
    t, rnd, seen = town(), Random(1), Counter()
    w, lab, pad, core, ann, bob, cat, eve = t.w, t.lab, t.pad, t.core, t.ann, t.bob, t.cat, t.eve
    mint, at, his = pad.mint_of(eve.id, t.salt), pad.of(t.a), pad.portfolio_of(bob.id)

    def of_bob(order: Order) -> Instruction:
        return core.trade_with_matcher(his, bob.id, at.maker, w.pad_id, at.coin, [at.market], {at.market: order})

    with t.undone():
        coins = w.token_account(mint, eve.id, 0)
        launching = [pad.new_mint(eve.id, t.salt), pad.launch(eve.id, mint, 2), pad.open(eve.id, mint),
                     pad.buy(eve.id, mint, coins, 500 * MILLI), pad.sell(eve.id, mint, coins, 10**12), pad.claim_creator(eve.id, mint)]
        first_trade = [pad.open_portfolio(bob.id), core.deposit(his, bob.id, bob.wrapped, 500 * MILLI), pad.tend(t.a),
                       of_bob(Order(True, 50_000, 10**12)), of_bob(Order(False, 50_000, 1, only_reduce=True))]
        trading = [w.trade_ix(eve, t.a, True, 10_000), w.trade_ix(eve, t.a, True, 20_000, reduce=True),
                   w.trade_ix(eve, t.b, False, 30_000), w.trade_ix(cat, t.a, False, 40_000, reduce=True),
                   w.trade_ix(cat, t.b, True, 50_000)]
        roles = [pad.claim_creator(ann.id, t.a), pad.offer(ann.id, at.coin, bob.id), pad.accept(bob.id, at.coin),
                 pad.claim_creator(bob.id, t.a), pad.claim_protocol(t.a, w.treasury)]
        spot = [pad.buy(eve.id, t.a, eve.coins[t.a], 7 * SOL), pad.sell(cat.id, t.a, cat.coins[t.a], 10**14), pad.tend(t.a, 1),
                pad.tend(t.a), pad.tend(t.b), core.deposit(at.maker, eve.id, eve.wrapped, 30 * MILLI)]
        waiting = [pad.collect(t.c), pad.sell(cat.id, t.c, cat.coins[t.c], 10**13), pad.claim_creator(cat.id, t.c), pad.tend(t.c),
                   pad.migrate(eve.id, t.c, AMM_CONFIG), pad.keep(t.c)]
        everything = launching + first_trade + trading + roles + spot + waiting
        for _ in range(480):
            steps = list(rnd.choice([launching, first_trade, trading, roles, spot, waiting]))
            for _ in range(rnd.randrange(4)):
                i, j = rnd.randrange(len(steps)), rnd.randrange(len(steps))
                change = rnd.randrange(3)
                if change == 0:
                    steps[i], steps[j] = steps[j], steps[i]
                elif change == 1:
                    steps.insert(i, rnd.choice(everything))
                elif len(steps) > 1:
                    del steps[i]
            start, failed = lab.bank(), (None, None)
            for i, ix in enumerate(steps):
                if (error := lab.send(ix).error) is not None:
                    failed = i, error
                    break
            one_by_one = lab.bank()
            lab.restore(start)
            reply = lab.send(*steps)
            if reply.error == "MaxInstructionTraceLengthExceeded":  # Solana takes 64 calls in a transaction
                failed, one_by_one = (reply.failed_at, reply.error), start
            assert (reply.failed_at, reply.error) == failed, (failed, reply)
            assert lab.bank() == (one_by_one if reply.error is None else start)
            w.check()
            lab.restore(start)
            seen["accepted" if reply.error is None else reply.error] += 1
    return ", ".join(f"{n} {what}" for what, n in seen.most_common())


def test_closing_and_opening_at_once():
    """An ended market and a portfolio, closed with Core and opened again in the same transaction: as in two transactions."""
    t = town()
    lab, pad, core, at, ann = t.lab, t.pad, t.core, t.pad.of(t.a), t.ann.id
    with t.undone():
        ended, close_market, open_market = tend_ends(t), core.close_market(at.market, at.coin), pad.open(ann, t.a)
        close_portfolio, open_portfolio = core.close_portfolio(pad.portfolio_of(ann), ann), pad.open_portfolio(ann)
        lab.accepted([ended, open_portfolio])
        for close, make in (close_market, open_market), (close_portfolio, open_portfolio):
            start = lab.bank()
            lab.accepted([close, make])
            at_once = lab.bank()
            lab.restore(start)
            lab.accepted(close)
            lab.accepted(make)
            assert lab.bank() == at_once


def test_a_lone_attacker():
    """The creator of a coin, who gets a part of the fees back, starts with money only and sends anything in any order, in one
    slot or a few, also money and coins straight to the vaults, the vault's portfolio and the buffer. She can always get out,
    and never with more than she had. A gain waits in Core until the losers are settled, which anybody may do with op 10, here
    for cat and eve."""
    t, rnd, results = town(), Random(2), []
    w, lab, pad, core, ann, mint, at = t.w, t.lab, t.pad, t.core, t.ann, t.a, t.pad.of(t.a)
    mine, coins = pad.portfolio_of(ann.id), w.coins_of(ann, mint)

    def spend(op: str, amount: int) -> Instruction:
        return getattr(pad, op)(ann.id, mint, coins, amount)

    def cash() -> int:
        return w.sol(ann) + w.tokens(ann.wrapped)

    def close() -> list[Instruction]:
        held = w.position(ann, mint)
        return [pad.tend(mint), w.trade_ix(ann, mint, held < 0, abs(held), reduce=True)] if held else []

    def withdraw() -> list[Instruction]:
        lab.send(w.refresh_ix(ann))
        amount = w.portfolio(ann).withdrawable
        return [core.withdraw(mine, ann.id, ann.wrapped, amount, markets_of(w.portfolio(ann)))] if amount else []

    def order(buys: bool) -> list[Instruction]:
        money = core.deposit(mine, ann.id, ann.wrapped, rnd.choice([200, 1_000, 10_000]) * MILLI)
        return [money, pad.tend(mint), w.trade_ix(ann, mint, buys, 2**63)]

    def wait() -> list[Instruction]:
        w.next()
        return [pad.tend(mint)]

    def give() -> list[Instruction]:
        amount = int(10**rnd.uniform(0, 10))
        return [rnd.choice([transfer(ann.wrapped, SOL_MINT, at.sol_vault, ann.id, amount),
                            transfer(coins, mint, at.coin_vault, ann.id, amount),
                            pay(ann.id, rnd.choice([at.sol_vault, at.coin, at.maker]), amount), sync(at.sol_vault),
                            core.deposit(at.maker, ann.id, ann.wrapped, amount),
                            core.deposit_bankruptcy_buffer(at.market, ann.id, ann.wrapped, amount)])]

    claim = pad.claim_creator(ann.id, mint)
    choices = {"buy": lambda: [spend("buy", int(10**rnd.uniform(-2, 2) * SOL))], "long": lambda: order(True),
               "sell": lambda: [spend("sell", w.tokens(coins) // rnd.randrange(1, 4) + 1)], "short": lambda: order(False),
               "tend": lambda: [pad.tend(mint, rnd.randrange(2))], "claim": lambda: [claim], "close": close,
               "withdraw": withdraw, "wait": wait, "give": give}
    with t.undone():
        lab.accepted([pad.open_portfolio(ann.id), claim])
        money = cash()
        for _ in range(250):
            with t.undone():
                sent = rnd.choices(list(choices), k=rnd.randrange(2, 12))
                for name in sent:
                    if steps := choices[name]():
                        lab.send(*steps)
                for _ in range(12):
                    lab.accepted([pad.tend(mint, 1), w.refresh_ix(t.cat), w.refresh_ix(t.eve)])
                    for steps in close(), [spend("sell", w.tokens(coins))], withdraw(), [claim]:
                        if steps:
                            lab.send(*steps)
                    if not (w.tokens(coins) or w.portfolio(ann).positions or w.portfolio(ann).money):
                        break
                    w.next()
                else:
                    raise AssertionError(f"she cannot get out after {sent}")
                gain = cash() - money
                assert gain <= 0, f"{gain} after {sent}"
                results.append(gain)
    trades = [-gain / SOL for gain in results if gain]
    return f"{len(trades)} of {len(results)} lost money, between {min(trades):.6f} and {max(trades):,.3f} SOL"


if __name__ == "__main__":
    run(globals())
