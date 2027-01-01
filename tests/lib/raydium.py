"""Raydium's program for pools (CPMM) for Python tests. The addresses are in pad.py.

    records       PoolState, AmmConfig                  PoolState.decode(data).reserves(sol, coins)
    instructions  swap(pad, user, mint, True, amount)   collect_fees(pad, payer, mint)
    formulas      quote(config, sol, coins, True, amount)
    the bank      install(vm): the real program and two accounts of mainnet, as far as they are in build/raydium

SOL is the first token of every pool here, and the pool's creator gets his fee in SOL. Rates are in millionths.
"""
from __future__ import annotations

import base64
import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from struct import pack, pack_into
from typing import ClassVar, NamedTuple

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey

from .core import SYSTEM_PROGRAM, TOKEN_PROGRAM, _at, _r, _read, _s, _w, _ws
from .pad import RAYDIUM, RAYDIUM_AUTHORITY, RAYDIUM_FEES, Pad, on_raydium
from .tokens import ATA_PROGRAM, SOL_MINT, ata

FILES = Path(__file__).resolve().parent.parent.parent / "build/raydium"  # written by scripts/raydium.ts
AMM_CONFIG = Pubkey.from_string("9UQpPzgjju8DhHGcdnGDuXck4VGnHzGhRxT2NmEr6aS8")
RATE = 10**6

# records


@dataclass(frozen=True)
class AmmConfig:
    """Raydium's record with the fees of a pool."""

    SIZE: ClassVar[int] = 236

    is_closed: int = _at(9, "u8")
    index: int = _at(10, "u16")
    trade_rate: int = _at(12)
    protocol_rate: int = _at(20)
    fund_rate: int = _at(28)
    new_pool: int = _at(36)  # lamports for a new pool
    creator_rate: int = _at(108)

    @classmethod
    def decode(cls, data: bytes) -> AmmConfig:
        assert len(data) == cls.SIZE and data[:8] == sha256(b"account:AmmConfig").digest()[:8], "not a config of Raydium"
        return cls(**_read(cls, data))


@dataclass(frozen=True)
class PoolState:
    """Fields with `sol` are for the first token, those with `coins` for the second."""

    SIZE: ClassVar[int] = 637

    amm_config: Pubkey = _at(8, "key")
    creator: Pubkey = _at(40, "key")
    sol_vault: Pubkey = _at(72, "key")
    coin_vault: Pubkey = _at(104, "key")
    lp_mint: Pubkey = _at(136, "key")
    sol_mint: Pubkey = _at(168, "key")
    mint: Pubkey = _at(200, "key")
    observations: Pubkey = _at(296, "key")
    status: int = _at(329, "u8")
    lp_supply: int = _at(333)
    protocol_sol: int = _at(341)
    protocol_coins: int = _at(349)
    fund_sol: int = _at(357)
    fund_coins: int = _at(365)
    open_time: int = _at(373)
    creator_fee_on: int = _at(389, "u8")  # 0 what comes in, 1 only the first token, 2 only the second
    has_creator_fee: int = _at(390, "u8")
    creator_sol: int = _at(397)
    creator_coins: int = _at(405)

    @classmethod
    def decode(cls, data: bytes) -> PoolState:
        assert len(data) == cls.SIZE and data[:8] == sha256(b"account:PoolState").digest()[:8], "not a pool"
        return cls(**_read(cls, data))

    def reserves(self, sol: int, coins: int) -> tuple[int, int]:
        """What a trade counts with, if the vaults hold so much."""
        return (sol - self.protocol_sol - self.fund_sol - self.creator_sol,
                coins - self.protocol_coins - self.fund_coins - self.creator_coins)


# instructions


def _ix(name: str, metas: list[AccountMeta], data: bytes = b"") -> Instruction:
    return Instruction(RAYDIUM, sha256(f"global:{name}".encode()).digest()[:8] + data, metas)


def swap(pad: Pad, user: Pubkey, mint: Pubkey, buys: bool, amount: int, least: int = 0, amm_config: Pubkey = AMM_CONFIG) -> Instruction:
    """`amount` lamports for coins, or coins for lamports, between the user's associated accounts."""
    p = pad.pool_of(mint)
    sides = [(SOL_MINT, p.pool_sol), (mint, p.pool_coins)]
    (give, into), (take, out_of) = sides if buys else sides[::-1]
    return _ix("swap_base_input",
               [_s(user), _r(RAYDIUM_AUTHORITY), _r(amm_config), _w(pad.of(mint).pool), _w(ata(user, give)), _w(ata(user, take)),
                _w(into), _w(out_of), _r(TOKEN_PROGRAM), _r(TOKEN_PROGRAM), _r(give), _r(take), _w(p.observations)],
               pack("<QQ", amount, least))


def collect_fees(pad: Pad, payer: Pubkey, mint: Pubkey, amm_config: Pubkey = AMM_CONFIG) -> Instruction:
    """The fees of the pool's creator go to the mover. Anybody may call it, and pays for the mover's accounts that are missing."""
    c, p = pad.of(mint), pad.pool_of(mint)
    share = on_raydium("creator_fee_share", c.mover, amm_config)
    return _ix("collect_creator_fee_permissionless",
               [_ws(payer), _r(c.mover), _r(RAYDIUM_AUTHORITY), _w(c.pool), _w(p.pool_sol), _w(p.pool_coins), _r(SOL_MINT), _r(mint),
                _w(p.mover_sol), _w(p.mover_coins), _r(TOKEN_PROGRAM), _r(TOKEN_PROGRAM), _r(ATA_PROGRAM), _r(SYSTEM_PROGRAM),
                _r(amm_config), _r(share)])


# formulas


class Trade(NamedTuple):
    out: int
    creator: int  # lamports for the creator of the pool


def _up(a: int, b: int) -> int:
    return -(-a // b)


def quote(config: AmmConfig, sol: int, coins: int, buys: bool, amount: int) -> Trade:
    """What `swap` brings with these reserves."""
    if buys:
        both = config.trade_rate + config.creator_rate
        fee = _up(amount * both, RATE)
        net = amount - fee
        return Trade(net * coins // (sol + net), fee * config.creator_rate // both)
    net = amount - _up(amount * config.trade_rate, RATE)
    gross = net * sol // (coins + net)
    creator = _up(gross * config.creator_rate, RATE)
    return Trade(gross - creator, creator)


# the bank


def _from_file(name: str) -> Account:
    account = json.loads((FILES / name).read_text(encoding="utf-8"))["account"]
    return Account(account["lamports"], base64.b64decode(account["data"][0]), Pubkey.from_string(account["owner"]))


def _stand_in() -> Account:
    """A record as long as Raydium's with the numbers of mainnet, for tests that have none of its files."""
    data = bytearray(AmmConfig.SIZE)
    data[:8] = sha256(b"account:AmmConfig").digest()[:8]
    pack_into("<BBHQQQQ", data, 8, 255, 0, 13, 300, 120_000, 40_000, 150_000_000)
    pack_into("<Q", data, 108, 9_700)
    return Account(10**7, bytes(data), RAYDIUM)


def is_here() -> bool:
    return all((FILES / name).exists() for name in ("program.so", "config.json", "fees.json"))


def install(vm: LiteSVM) -> bool:
    """Raydium as on mainnet. Without its files only a record that the pad's config can name."""
    if not is_here():
        vm.set_account(AMM_CONFIG, _stand_in())
        return False
    vm.add_program(RAYDIUM, (FILES / "program.so").read_bytes())
    vm.set_account(AMM_CONFIG, _from_file("config.json"))
    vm.set_account(RAYDIUM_FEES, _from_file("fees.json"))
    return True
