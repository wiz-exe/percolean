"""Tools for an attacker: changed instructions, forged accounts, a program that makes any call, a dex of his own, and a
look at the whole bank before and after each transaction.

    lab = Lab(w)
    lab.refused(swap(ix, 3, eve.usdc), Err.KEY)      # refused with this error, and no account of the bank has changed
    changes = lab.accepted(swap(ix, 3, eve.usdc))    # {key: (before, after)} of all accounts that have changed
    lab.undo()                                       # the bank as it was before the last accepted transaction
    lab.twin(places.coin, owner=STRANGER)            # the address of a new account with the same bytes
    lab.edit(places.coin, Coin, creator_owed=1)      # writes fields of an account
    lab.relay([ix, ix])                              # a program of the attacker makes both calls in one instruction
"""
from __future__ import annotations

import sys
import time
from itertools import combinations
from struct import pack, pack_into
from typing import Iterable, Iterator, NamedTuple, Sequence

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.signature import Signature
from solders.transaction import Transaction

from .core import INSTRUCTIONS_SYSVAR, SYSTEM_PROGRAM, TOKEN_PROGRAM, Core, Dex, Market, Portfolio, Terms, _r
from .world import SOL, Reply, User, World

TOKEN_2022 = Pubkey.from_string("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb")
STRANGER = Keypair.from_seed(b"a program that is not ours......").pubkey()  # the program of the attacker

State = tuple[Pubkey, int, bytes]  # owner, lamports, data
Bank = dict[Pubkey, State]
Changes = dict[Pubkey, tuple[State | None, State | None]]  # before, after


# a changed instruction


def swap(ix: Instruction, place: int, key: Pubkey | None = None, signs: bool | None = None,
         writes: bool | None = None) -> Instruction:
    """Another account at this place, or other flags."""
    metas = list(ix.accounts)
    old = metas[place]
    signs, writes = old.is_signer if signs is None else signs, old.is_writable if writes is None else writes
    metas[place] = AccountMeta(key or old.pubkey, signs, writes)
    return with_accounts(ix, metas)


def with_accounts(ix: Instruction, metas: Iterable[AccountMeta]) -> Instruction:
    return Instruction(ix.program_id, bytes(ix.data), list(metas))


def with_data(ix: Instruction, data: bytes) -> Instruction:
    return Instruction(ix.program_id, data, list(ix.accounts))


def mixtures(one: Instruction, other: Instruction) -> Iterator[Instruction]:
    """`one` with every choice of accounts from `other`, but not all of them."""
    places = [i for i, (a, b) in enumerate(zip(one.accounts, other.accounts)) if a.pubkey != b.pubkey]
    for n in range(1, len(places)):
        for taken in combinations(places, n):
            yield with_accounts(one, [other.accounts[i] if i in taken else m for i, m in enumerate(one.accounts)])


# the program of the attacker

HEAP, INPUT = 3 << 32, 4 << 32  # where a program finds its heap and its input


def _hash(name: str) -> int:
    """Murmur3 of the name of a syscall. That is how sBPF v3 calls it."""
    word, data, h = 0xFFFFFFFF, name.encode(), 0

    def mixed(k: int) -> int:
        k = k * 0xCC9E2D51 & word
        return (k << 15 | k >> 17) * 0x1B873593 & word

    whole = len(data) // 4 * 4
    for i in range(0, whole, 4):
        h ^= mixed(int.from_bytes(data[i:i + 4], "little"))
        h = (h << 13 | h >> 19) * 5 + 0xE6546B64 & word
    h ^= mixed(int.from_bytes(data[whole:], "little")) ^ len(data)
    h = (h ^ h >> 16) * 0x85EBCA6B & word
    h = (h ^ h >> 13) * 0xC2B2AE35 & word
    return h ^ h >> 16


def _op(code: int, dst: int = 0, src: int = 0, off: int = 0, imm: int = 0) -> bytes:
    return pack("<BBhI", code, dst | src << 4, off, imm & 0xFFFFFFFF)


def puppet_elf() -> bytes:
    """A program that copies the data of its first account to the heap and makes the calls that are prepared there: a count,
    then for each call the five arguments of sol_invoke_signed_c. `Lab` prepares them."""
    code = b"".join((
        _op(0x79, 3, 1, off=88),                    # r3 = [r1 + 88], the length of the script
        _op(0xBF, 2, 1), _op(0x07, 2, imm=96),      # r2 = r1 + 96, the script
        _op(0x18, 1), _op(0x00, imm=HEAP >> 32),    # r1 = heap
        _op(0xBF, 8, 1),                            # r8 = r1
        _op(0x85, imm=_hash("sol_memcpy_")),
        _op(0x79, 9, 8),                            # r9 = [r8], the calls to make
        _op(0x15, 9, off=10),                       # none left: go to the end
        *(_op(0x79, i, 8, off=8 * i) for i in range(1, 6)),
        _op(0x85, imm=_hash("sol_invoke_signed_c")),
        _op(0x55, 0, off=4),                        # an error: return it
        _op(0x07, 8, imm=40), _op(0x07, 9, imm=-1), _op(0x05, off=-11),
        _op(0xB7, 0),                               # r0 = 0
        _op(0x95)))                                 # exit
    head = pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 3, 247, 1, 1 << 32, 64, 0, 3, 64, 56, 1, 64, 0, 0)
    return head + pack("<IIQQQQQQ", 1, 1, 120, 1 << 32, 1 << 32, len(code), len(code), 8) + code


# the bank


class OwnDex(NamedTuple):
    """A dex of the attacker in the real Core. He signs for it, so there he may do what only the pad may do in ours."""

    core: Core
    market: Pubkey
    maker: Pubkey
    taker: Pubkey


class Lab:
    produced: set[int | str] = set()  # all errors that `refused` has seen

    def __init__(self, w: World):
        self.w, self.vm = w, w.vm
        self.payer = w.new_key()  # pays every fee, and stands in no instruction
        self.payer_id = self.payer.pubkey()
        self.vm.airdrop(self.payer_id, 1_000 * SOL)
        self.vm.with_sigverify(False)
        w.transaction = self.numbered
        self.keys = {k.pubkey(): k for k in (w.admin, *(u.key for u in w.users))}
        self.owners = [SYSTEM_PROGRAM, TOKEN_PROGRAM, TOKEN_2022, w.core_id, w.pad_id, STRANGER]
        self.script = w.new_key().pubkey()
        self.before: Bank = {}

    def key(self) -> Keypair:
        """A new wallet with money."""
        key = self.w.new_key()
        self.vm.airdrop(key.pubkey(), 100 * SOL)
        self.keys[key.pubkey()] = key
        return key

    # all accounts

    def bank(self) -> Bank:
        """Every account that a transaction could change, but the payer of the fees."""
        return {key: (a.owner, a.lamports, bytes(a.data))
                for owner in self.owners for key, a in self.vm.get_program_accounts(owner) if key != self.payer_id}

    def changes(self, before: Bank) -> Changes:
        now = self.bank()
        return {k: (before.get(k), now.get(k)) for k in before.keys() | now.keys() if before.get(k) != now.get(k)}

    def restore(self, before: Bank) -> None:
        for key, (old, _) in self.changes(before).items():
            self.put(key, old)

    def undo(self) -> None:
        self.restore(self.before)

    # one account

    def put(self, key: Pubkey, state: State | None) -> None:
        owner, lamports, data = state or (SYSTEM_PROGRAM, 0, b"")
        self.vm.set_account(key, Account(lamports, data, owner))

    def state(self, key: Pubkey) -> State:
        account = self.vm.get_account(key)
        return account.owner, account.lamports, bytes(account.data)

    def twin(self, key: Pubkey, owner: Pubkey | None = None) -> Pubkey:
        """The same bytes at a new address, there with this owner."""
        address, (its_owner, lamports, data) = self.key().pubkey(), self.state(key)
        self.put(address, (owner or its_owner, lamports, data))
        return address

    def near(self, key: Pubkey) -> list[Pubkey]:
        """Four addresses that differ from this one in a single bit, each in another word, with the same account. Nobody finds
        such a key, but a comparison that forgets a word would take one of them. They can sign."""
        raw, there = bytes(key), self.vm.get_account(key)
        keys = [Pubkey.from_bytes(raw[:i] + bytes([raw[i] ^ 1]) + raw[i + 1:]) for i in (7, 15, 23, 31)]
        for near in keys:
            self.put(near, there and self.state(key))
            self.keys[near] = self.payer
        return keys

    def poke(self, key: Pubkey, at: int, raw: bytes) -> None:
        """Writes bytes into an account."""
        owner, lamports, data = self.state(key)
        self.put(key, (owner, lamports, data[:at] + raw + data[at + len(raw):]))

    def edit(self, key: Pubkey, record: type, **values: int | Pubkey) -> None:
        """Writes fields of a record into an account."""
        for name, value in values.items():
            raw = value.to_bytes(8, "little") if isinstance(value, int) else bytes(value)
            self.poke(key, record.__dataclass_fields__[name].metadata["offset"], raw)

    def set_tokens(self, key: Pubkey, amount: int) -> None:
        self.poke(key, 64, amount.to_bytes(8, "little"))

    # transactions

    def numbered(self, steps: Sequence[Instruction], signers: Sequence[Keypair]) -> Transaction:
        """Has a number in place of the signatures, because to sign takes longer than all the rest. Programs see no difference,
        and `send` looks for the key of everybody who is marked as a signer."""
        message = Message.new_with_blockhash(list(steps), signers[0].pubkey(), self.vm.latest_blockhash())
        number = Signature(self.w.sent.to_bytes(64, "little"))
        return Transaction.populate(message, [number] * message.header.num_required_signatures)

    def send(self, *steps: Instruction) -> Reply:
        """One transaction. Everybody who is marked as a signer has signed it."""
        signers = {m.pubkey: self.keys[m.pubkey] for ix in steps for m in ix.accounts if m.is_signer}
        return self.w.try_send(steps, [self.payer, *signers.values()])

    def refused(self, steps: Instruction | Sequence[Instruction], error: int | str) -> Reply:
        """One transaction that must fail with this error. The whole bank must be as before."""
        before = self.bank()
        reply = self.send(*([steps] if isinstance(steps, Instruction) else steps))
        assert reply.error == error, f"expected {error!r}, got {reply.error!r} at {reply.failed_at}\n" + "\n".join(reply.logs)
        assert not self.changes(before), "a refused transaction has changed something"
        self.produced.add(error)
        return reply

    def accepted(self, steps: Instruction | Sequence[Instruction]) -> Changes:
        self.before = self.bank()
        reply = self.send(*([steps] if isinstance(steps, Instruction) else steps))
        assert reply.error is None, f"refused with {reply.error!r} at {reply.failed_at}\n" + "\n".join(reply.logs)
        return self.changes(self.before)

    def each(self, many: Iterable[Instruction]) -> Iterator[tuple[Instruction, Reply, Changes]]:
        """Every instruction alone, always from the same bank. A refused one must change nothing."""
        start = self.bank()
        for ix in many:
            reply, changes = self.send(ix), self.changes(start)
            assert reply.error is None or not changes, "a refused transaction has changed something"
            yield ix, reply, changes
            self.restore(start)

    # the program of the attacker

    def relay(self, calls: Sequence[Instruction], signs: Sequence[Sequence[bytes]] = ()) -> Instruction:
        """The attacker's program makes these calls, one after the other. `signs`: seeds of its own addresses that sign them."""
        own = {Pubkey.create_program_address(seeds, STRANGER) for seeds in signs}
        metas = [AccountMeta(m.pubkey, m.is_signer and m.pubkey not in own, m.is_writable) for ix in calls for m in ix.accounts]
        metas += [_r(ix.program_id) for ix in calls]
        metas.sort(key=lambda m: m.pubkey == INSTRUCTIONS_SYSVAR)  # its size depends on the whole transaction
        return self.play(STRANGER, [_r(self.script), *metas], b"", calls, signs)

    def play(self, program: Pubkey, metas: Sequence[AccountMeta], data: bytes, calls: Sequence[Instruction],
             signs: Sequence[Sequence[bytes]] = ()) -> Instruction:
        """An instruction for the puppet at the address `program`. Its first account must be `self.script`. Nothing before this
        instruction may change the size of an account. The calls may name accounts that are not among `metas`."""
        self.vm.add_program(program, puppet_elf())
        for _ in range(2):  # the size of the script moves everything behind it
            self.put(self.script, (STRANGER, 10**9, self._script(metas, len(data), calls, signs)))
        return Instruction(program, data, list(metas))

    def _script(self, metas: Sequence[AccountMeta], length: int, calls: Sequence[Instruction],
                signs: Sequence[Sequence[bytes]]) -> bytes:
        size = {m.pubkey: len(self.w.data(m.pubkey) or b"") for m in metas}
        size[INSTRUCTIONS_SYSVAR] = 42 + 33 * len(metas) + length  # if the transaction has no other instruction
        flags = {k: [any(m.is_signer for m in metas if m.pubkey == k), any(m.is_writable for m in metas if m.pubkey == k)]
                 for k in size}
        at, place = INPUT + 8, {}  # where the runtime puts each account; the second time it is only a mark
        for m in metas:
            if m.pubkey in place:
                at += 8
            else:
                place[m.pubkey] = at
                at += size[m.pubkey] + 10_343 & ~7
        blob = bytearray(8 + 40 * len(calls))

        def put(raw: bytes) -> int:
            blob.extend(bytes(-len(blob) % 8) + raw)
            return HEAP + len(blob) - len(raw)

        def key_at(key: Pubkey) -> int:
            return place[key] + 8 if key in place else put(bytes(key))

        infos = put(b"".join(pack("<6Q3B5x", at + 8, at + 72, size[k], at + 88, at + 40, 0, *flags[k], 0)
                             for k, at in place.items()))
        seeds = [(put(b"".join(pack("<QQ", put(s), len(s)) for s in one)), len(one)) for one in signs]
        signers = put(b"".join(pack("<QQ", *one) for one in seeds))
        pack_into("<Q", blob, 0, len(calls))
        for i, ix in enumerate(calls):
            accounts = put(b"".join([pack("<QBB6x", key_at(m.pubkey), m.is_writable, m.is_signer) for m in ix.accounts]))
            head = put(pack("<5Q", key_at(ix.program_id), accounts, len(ix.accounts), put(bytes(ix.data)), len(ix.data)))
            pack_into("<5Q", blob, 8 + 40 * i, head, infos, len(place), signers, len(signs))
        return bytes(blob)

    def own_dex(self, boss: User, context: Pubkey) -> OwnDex:
        """A dex of `boss` with one market, a portfolio of his, and a maker who names `context` as the account of his matcher."""
        dex, market, maker, taker, helper = (self.key().pubkey() for _ in range(5))
        core = Core(self.w.core_id, dex, self.w.usdc_mint)
        for key, size in (dex, Dex.SIZE), (market, Market.SIZE), (maker, Portfolio.SIZE), (taker, Portfolio.SIZE):
            self.put(key, (self.w.core_id, SOL, bytes(size)))  # as System's CreateAccount makes it for anybody
        terms = Terms(3_334, 1_800, 150, 0, 300, boss.id, boss.id)
        self.accepted([core.init_dex(boss.id, True), core.create_market(market, boss.id, terms),
                       core.init_portfolio(taker, boss.id)])
        self.accepted([core.init_portfolio(maker, helper), core.set_matcher(maker, helper, context)])
        self.w.next()
        self.accepted(core.update_oracle(market, boss.id, 30_000))
        return OwnDex(core, market, maker, taker)


# running a test file


def run(tests: dict) -> None:
    """Runs the functions test_* of a file, or those named on the command line. One line for each, and an error code if one
    fails."""
    names = sys.argv[1:] or [name for name in tests if name.startswith("test_")]
    failed = 0
    for name in names:
        start = time.perf_counter()
        try:
            note, word = tests[name]() or "", "ok    "
        except Exception as error:
            note, word, failed = f"{type(error).__name__}: {error}", "FAILED", failed + 1
        print(f"{word} {name} ({time.perf_counter() - start:.1f} s) {note}", flush=True)
    sys.exit(f"{failed} of {len(names)} failed" if failed else 0)


__all__ = ["Lab", "OwnDex", "State", "Bank", "Changes", "STRANGER", "TOKEN_2022", "swap", "with_accounts", "with_data",
           "mixtures", "run"]
