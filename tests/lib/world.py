"""One bank (LiteSVM) with both programs, users and coins. Every transaction is checked against SPEC 5.4.

    w = World()
    ann = w.user(10)                     # a wallet with 10 SOL
    mint = w.launch(ann)
    w.buy(ann, mint, SOL)
    w.next(); w.tend(mint)
    w.deposit(ann, SOL // 2)
    w.long(ann, mint, 1_000)             # 1,000 coins
    w.sol(ann)                           # the lamports in the wallet

The bank behaves like mainnet at the end of 2026 as far as LiteSVM can: its rent, its features.

`w.payer` pays the network fee of every transaction and has no other part in it. So a wallet has more or less lamports only because of what
the instructions did, and `rent(size)` of tokens.py is what a new account takes from it.

With the files of `scripts/raydium.ts` in build/raydium, Raydium's program is in the bank too (`w.has_raydium`).

With PERCOLEAN_NETWORK=mainnet every test runs on the build for mainnet. Nobody but the deployer has the key of its admin, so that bank
does not look at signatures.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
from dataclasses import dataclass, field
from itertools import count
from pathlib import Path
from typing import NamedTuple, Sequence

from solders.account import Account
from solders.instruction import Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.message import Message
from solders.pubkey import Pubkey
from solders.rent import Rent
from solders.signature import Signature
from solders.token.state import Mint, TokenAccount, TokenAccountState
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata, TransactionMetadata
from solders.transaction_status import InstructionErrorCustom

from . import core as c
from . import raydium
from .core import CONTRACT, NOBODY, SYSTEM_PROGRAM, TOKEN_PROGRAM, Core, Market, Order, Portfolio, Side, markets_of
from .pad import SUPPLY, Coin, Config, ConfigTerms, Event, Pad, Places
from .raydium import AMM_CONFIG
from .tokens import LAMPORTS_PER_BYTE, SOL_MINT, ata, close, create_ata, pay, rent, sync, unwrap

ROOT = Path(__file__).resolve().parent.parent.parent
NAME = os.environ.get("PERCOLEAN_NETWORK", "local")
NETWORK = json.loads((ROOT / f"networks/{NAME}.json").read_text(encoding="utf-8"))
CORE_PROGRAM = ROOT / "build/percolean_core.so"
PAD_PROGRAM = ROOT / "build" / ("" if NAME == "local" else NAME) / "percolean_pad.so"
SOL = 10**9
MILLI = 10**6  # a thousandth of a SOL
COIN = 10**6
SU = 10**4  # coin base units in one size unit
PACKET = 1232

PAYER = 64 + 32  # the signature and the key of `w.payer` in a transaction

GATES = (  # active on mainnet, off by default in this LiteSVM
    "7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz",  # virtual_address_space_adjustments
    "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE",  # account_data_direct_mapping
    "ptr9umikaeAS7ZBBp2fsfRhie16F1V2jCKA2y6gXNAK",  # direct_account_pointers_in_program_input
    "B8JJXCy5amZyWG9r7EnUYLwzXSXTxG7GZ1qZ1qggo83g",  # disable_sbpf_v0_v1_v2_deployment
    "s512oDwgx8hjMnaQjXfqqrZroVj4HvC6TkN3iSSWXCh",  # enable_sha512_syscall
)


def local_key(name: str) -> Keypair:
    """A test key of networks/local.json."""
    return Keypair.from_seed(hashlib.sha256(f"percolean local {name}".encode()).digest())


class Stranger:
    """Stands in for a key that only its owner has. What it writes is no signature."""

    def __init__(self, key: Pubkey):
        self.key = key

    def pubkey(self) -> Pubkey:
        return self.key

    def sign_message(self, message: bytes) -> Signature:
        return Signature(hashlib.sha512(message).digest())


def mainnet_like() -> LiteSVM:
    features = LiteSVM.mainnet_feature_set()
    for gate in GATES:
        features.activate(Pubkey.from_string(gate), 0)
    vm = LiteSVM().with_feature_set(features).with_builtins().with_default_programs()
    vm.set_rent(Rent.with_lamports_per_byte(LAMPORTS_PER_BYTE))
    return vm


class Reply(NamedTuple):
    failed_at: int | None  # which instruction was refused
    error: int | str | None  # the number of a Custom error, or the name of another one
    logs: list[str]
    events: list[tuple[int, ...]]  # the lines of sol_log_64: ours start with an Event, Core's with an op
    units: int
    size: int  # bytes of the transaction, if its first signer pays the network fee himself

    def of(self, event: Event) -> list[tuple[int, ...]]:
        return [e[1:] for e in self.events if e[0] == event]


def _name(error: object) -> str:
    """Of an error of an instruction, or of the whole transaction."""
    return re.sub(r"^TransactionError| \{.*", "", str(error).split(".")[-1])


@dataclass
class User:
    key: Keypair
    coins: dict[Pubkey, Pubkey] = field(default_factory=dict)

    @property
    def id(self) -> Pubkey:
        return self.key.pubkey()

    @property
    def wrapped(self) -> Pubkey:
        """His account for wrapped SOL. It is there for the moment of a deposit or a withdrawal."""
        return ata(self.id, SOL_MINT)


class World:
    rent = staticmethod(rent)

    def __init__(self, terms: ConfigTerms = ConfigTerms(), check: bool = True, config: bool = True):
        self.vm = mainnet_like().with_sigverify(NAME == "local")
        self.checking = check
        self._seeds = count(1)
        self.pad_id, self.core_id = (Pubkey.from_string(NETWORK[k]) for k in ("pad", "core"))
        self.vm.add_program(self.core_id, CORE_PROGRAM.read_bytes())
        self.vm.add_program(self.pad_id, PAD_PROGRAM.read_bytes())
        self.admin = local_key("admin") if NAME == "local" else Stranger(Pubkey.from_string(NETWORK["admin"]))
        self.payer, self.treasury = local_key("payer"), local_key("treasury").pubkey()
        for key, sol in (self.payer.pubkey(), 10**6), (self.admin.pubkey(), 100), (self.treasury, 1):
            self.give(key, sol * SOL)
        native = Mint(mint_authority=None, supply=0, decimals=9, is_initialized=True, freeze_authority=None)
        self.vm.set_account(SOL_MINT, Account(SOL, bytes(native), TOKEN_PROGRAM))
        self.has_raydium = raydium.install(self.vm)
        self.pad = Pad(self.pad_id, self.core_id)
        self.core = Core(self.core_id, self.pad.dex, SOL_MINT)
        self.mints: list[Pubkey] = []
        self.users: list[User] = []
        self.sent = 0
        self.terms = terms
        if config:
            self.send([self.pad.init_config(self.admin.pubkey(), self.treasury, AMM_CONFIG, terms)], [self.admin])
            self.next()

    # the bank

    def new_key(self) -> Keypair:
        return Keypair.from_seed(hashlib.sha256(f"test {next(self._seeds)}".encode()).digest())

    def give(self, wallet: Pubkey, lamports: int) -> None:
        """A wallet has so many lamports from now on."""
        self.vm.set_account(wallet, Account(lamports, b"", SYSTEM_PROGRAM))

    def token_account(self, mint: Pubkey, owner: Pubkey, amount: int, address: Pubkey | None = None) -> Pubkey:
        address, native = address or self.new_key().pubkey(), mint == SOL_MINT
        data = bytes(TokenAccount(mint=mint, owner=owner, amount=amount, delegate=None, state=TokenAccountState.Initialized,
                                  is_native=rent(165) if native else None, delegated_amount=0, close_authority=None))
        self.vm.set_account(address, Account(rent(165) + (amount if native else 0), data, TOKEN_PROGRAM))
        return address

    @property
    def slot(self) -> int:
        return self.vm.get_clock().slot

    def next(self, slots: int = 1) -> None:
        """Later. The seconds go on too, because Raydium opens a pool in the second after it was made."""
        clock = self.vm.get_clock()
        clock.slot += slots
        clock.unix_timestamp += max(1, slots // 5)
        self.vm.set_clock(clock)

    def data(self, address: Pubkey) -> bytes | None:
        account = self.vm.get_account(address)
        return bytes(account.data) if account and account.lamports else None

    def tokens(self, address: Pubkey) -> int:
        data = self.data(address)
        return int.from_bytes(data[64:72], "little") if data else 0

    def put_tokens(self, address: Pubkey, amount: int) -> None:
        """Another number in a token account. Wrapped SOL has its lamports too."""
        account = self.vm.get_account(address)
        data = bytes(account.data)
        more = amount - self.tokens(address) if data[:32] == bytes(SOL_MINT) else 0
        self.vm.set_account(address, Account(account.lamports + more, data[:64] + amount.to_bytes(8, "little") + data[72:], account.owner))

    def lamports(self, address: Pubkey) -> int:
        return self.vm.get_balance(address) or 0

    def sol(self, user: User) -> int:
        return self.lamports(user.id)

    def transaction(self, instructions: Sequence[Instruction], signers: Sequence[Keypair | Stranger]) -> Transaction:
        """The first of the signers pays the network fee."""
        message = Message.new_with_blockhash(list(instructions), signers[0].pubkey(), self.vm.latest_blockhash())
        keys = {key.pubkey(): key for key in signers}
        needed = message.account_keys[:message.header.num_required_signatures]
        return Transaction.populate(message, [keys[key].sign_message(bytes(message)) for key in needed])

    def try_send(self, instructions: Sequence[Instruction], signers: Sequence[Keypair | Stranger]) -> Reply:
        transaction = self.transaction(instructions, [self.payer, *signers])
        result = self.vm.send_transaction(transaction)
        self.vm.expire_blockhash()
        self.sent += 1
        failed = isinstance(result, FailedTransactionMetadata)
        meta = result if isinstance(result, TransactionMetadata) else result.meta()
        error = result.err() if failed else None
        inner = getattr(error, "err", error)
        logs = list(meta.logs())
        events = [tuple(int(n, 16) for n in m[1].split(", ")) for line in logs
                  if (m := re.match(r"Program log: (0x[0-9a-f]+(?:, 0x[0-9a-f]+){4})$", line))]
        return Reply(getattr(error, "index", None) if failed else None,
                     None if not failed else inner.code if isinstance(inner, InstructionErrorCustom) else _name(inner),
                     logs, events, meta.compute_units_consumed(), len(bytes(transaction)) - PAYER)

    def send(self, instructions: Sequence[Instruction], signers: Sequence[Keypair | Stranger], fails: int | str | None = None) -> Reply:
        """One transaction. `fails` is the error that it must have; without it, it must succeed."""
        reply = self.try_send(instructions, signers)
        assert reply.error == fails, f"expected {fails!r}, got {reply.error!r} at {reply.failed_at}\n" + "\n".join(reply.logs)
        if self.checking:
            self.check()
        return reply

    # users and coins

    def user(self, sol: int = 1) -> User:
        user = User(self.new_key())
        self.give(user.id, sol * SOL)
        self.users.append(user)
        return user

    def coins_of(self, user: User, mint: Pubkey) -> Pubkey:
        if mint not in user.coins:
            user.coins[mint] = self.token_account(mint, user.id, 0)
        return user.coins[mint]

    def salt(self, creator: Pubkey) -> bytes:
        """One whose mint can be launched: its key must be above the one of wrapped SOL."""
        while True:
            salt = hashlib.sha256(f"salt {next(self._seeds)}".encode()).digest()
            if bytes(self.pad.mint_of(creator, salt))[0] > 6:
                return salt

    def launch(self, creator: User, tier: int = 1, market: bool = True) -> Pubkey:
        salt = self.salt(creator.id)
        mint = self.pad.mint_of(creator.id, salt)
        steps = [self.pad.new_mint(creator.id, salt), self.pad.launch(creator.id, mint, tier)]
        self.mints.append(mint)
        self.send(steps + ([self.pad.open(creator.id, mint)] if market else []), [creator.key])
        return mint

    def places(self, mint: Pubkey) -> Places:
        return self.pad.of(mint)

    def coin(self, mint: Pubkey) -> Coin:
        return Coin.decode(self.data(self.places(mint).coin))

    def config(self) -> Config:
        return Config.decode(self.data(self.pad.config))

    def market(self, mint: Pubkey) -> Market:
        return Market.decode(self.data(self.places(mint).market))

    def maker(self, mint: Pubkey) -> Portfolio:
        return Portfolio.decode(self.data(self.places(mint).maker))

    def portfolio(self, user: User) -> Portfolio:
        return Portfolio.decode(self.data(self.pad.portfolio_of(user.id)))

    # what people do

    def buy(self, user: User, mint: Pubkey, amount: int, least: int = 0, fails=None) -> Reply:
        return self.send([self.pad.buy(user.id, mint, self.coins_of(user, mint), amount, least)], [user.key], fails)

    def sell(self, user: User, mint: Pubkey, amount: int, least: int = 0, fails=None) -> Reply:
        return self.send([self.pad.sell(user.id, mint, self.coins_of(user, mint), amount, least)], [user.key], fails)

    def tend(self, mint: Pubkey, back: int = 0, fails=None) -> Reply:
        return self.send([self.pad.tend(mint, back)], [self.admin], fails)

    def open_portfolio(self, user: User, fails=None) -> Reply:
        return self.send([self.pad.open_portfolio(user.id)], [user.key], fails)

    def wrap(self, user: User, amount: int) -> Reply:
        """His account for wrapped SOL stays from now on."""
        return self.send([create_ata(user.id, user.id, SOL_MINT), pay(user.id, user.wrapped, amount), sync(user.wrapped)], [user.key])

    def deposit_ixs(self, user: User, amount: int) -> list[Instruction]:
        """Core takes wrapped SOL only. The account for it goes again, if it was not there before."""
        steps = [create_ata(user.id, user.id, SOL_MINT), pay(user.id, user.wrapped, amount), sync(user.wrapped),
                 self.core.deposit(self.pad.portfolio_of(user.id), user.id, user.wrapped, amount)]
        return steps if self.data(user.wrapped) else [*steps, close(user.wrapped, user.id, user.id)]

    def deposit(self, user: User, amount: int, fails=None) -> Reply:
        steps = [] if self.data(self.pad.portfolio_of(user.id)) else [self.pad.open_portfolio(user.id)]
        return self.send(steps + self.deposit_ixs(user, amount), [user.key], fails)

    def refresh(self, user: User, fails=None) -> Reply:
        return self.send([self.refresh_ix(user)], [self.admin], fails)

    def refresh_ix(self, user: User) -> Instruction:
        return self.core.refresh(self.pad.portfolio_of(user.id), markets_of(self.portfolio(user)))

    def withdraw_ixs(self, user: User, amount: int) -> list[Instruction]:
        there = self.data(user.wrapped)
        last = unwrap(user.wrapped, user.id, user.id, amount) if there else close(user.wrapped, user.id, user.id)
        return [create_ata(user.id, user.id, SOL_MINT), self.core.withdraw(
            self.pad.portfolio_of(user.id), user.id, user.wrapped, amount, markets_of(self.portfolio(user))), last]

    def withdraw(self, user: User, amount: int, fails=None) -> Reply:
        return self.send([self.refresh_ix(user), *self.withdraw_ixs(user, amount)], [user.key], fails)

    def trade_ix(self, user: User, mint: Pubkey, buys: bool, quantity: int, limit: int | None = None, reduce: bool = False) -> Instruction:
        p, market = self.places(mint), self.places(mint).market
        markets = markets_of(self.portfolio(user), self.maker(mint), also={market: self.market(mint).marketId})
        order = Order(buys, quantity, limit or (10**12 if buys else 1), reduce)
        return self.core.trade_with_matcher(self.pad.portfolio_of(user.id), user.id, p.maker, self.pad_id, p.coin, markets, {market: order})

    def trade(self, user: User, mint: Pubkey, coins: int, reduce: bool = False, limit: int | None = None, tend: bool = True,
              fails=None) -> Reply:
        """`coins` whole coins, above 0 to buy."""
        order = self.trade_ix(user, mint, coins > 0, abs(coins) * COIN // SU, limit, reduce)
        return self.send(([self.pad.tend(mint)] if tend else []) + [order], [user.key], fails)

    def long(self, user: User, mint: Pubkey, coins: int, **options) -> Reply:
        return self.trade(user, mint, coins, **options)

    def short(self, user: User, mint: Pubkey, coins: int, **options) -> Reply:
        return self.trade(user, mint, -coins, **options)

    def position(self, user: User, mint: Pubkey) -> int:
        """Size units, below 0 for a short."""
        return c.signed_contracts(self.portfolio(user).in_market(self.places(mint).market), self.market(mint))

    def equity(self, user: User) -> int:
        p = self.portfolio(user)
        markets = {x.market: Market.decode(self.data(x.market)) for x in p.positions}
        return c.equity(p, markets)

    def close(self, user: User, mint: Pubkey, **options) -> Reply:
        held = self.position(user, mint)
        order = self.trade_ix(user, mint, held < 0, abs(held), reduce=True)
        return self.send([self.pad.tend(mint), order], [user.key], **options)

    # SPEC 5.4

    def check(self) -> None:
        for mint in self.mints:
            p = self.places(mint)
            data = self.data(p.coin)
            if data is None:
                continue
            coin = Coin.decode(data)
            assert self.tokens(p.coin_vault) >= coin.in_vault, "I1"
            assert self.lamports(p.sol_vault) >= self.tokens(p.sol_vault) + rent(165), "every wrapped SOL is there"
            assert coin.others >= 0, "I2"
            assert coin.y >= coin.y_end, "I4"
            assert coin.status != 1 or coin.y > coin.y_end, "I4"
            assert (coin.status == 1) == (coin.ended == 0), "a sale goes on or has ended"
            assert coin.status == 2 or coin.out and not coin.aside, "nothing waits before the end of the sale"
            assert coin.pool == NOBODY or coin.status == 2 and not coin.out and not coin.aside, "nothing waits after the move"
            assert coin.net_long == 0 or coin.net_short == 0, "I6"
            if self.data(p.market) and self.data(p.maker):
                market, maker = self.market(mint), self.maker(mint)
                held = c.signed_contracts(maker.in_market(p.market), market)
                if market.status == 0 and market.oiLong == market.oiShort and not market.side(Side.LONG).is_cut \
                        and not market.side(Side.SHORT).is_cut:
                    net = coin.net_short - coin.net_long
                    assert net == held or self._behind(coin, held), f"I5: {net} {held}"
                if market.status == 0:
                    has, must, place = c.equity(maker, {p.market: market}), coin.must(market.markPrice), maker.in_market(p.market)
                    if place and place.side != Side.FLAT and market.side(place.side).is_cut:  # Core rounds more there
                        must -= market.markPrice // CONTRACT + place.rawBasis // 10**10 + 2
                    assert has >= must, f"I8: the vault has {has} in Core and must have {must}"

    def _behind(self, coin: Coin, held: int) -> bool:
        """Somebody closed or took over a position without the pad: the next tend finds it."""
        return abs(held) < coin.net_long + coin.net_short


__all__ = ["World", "User", "Reply", "SOL", "MILLI", "COIN", "SU", "CONTRACT", "NOBODY", "SUPPLY", "ROOT", "AMM_CONFIG", "local_key",
           "mainnet_like"]
