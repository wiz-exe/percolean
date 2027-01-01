"""The instructions of System, Token and the program for associated token accounts that wrap SOL for Core and unwrap it again.

    ata(owner, mint)                         the address of a token account that everybody can compute
    create_ata(payer, owner, mint)           makes it, or does nothing if it is there
    pay(source, to, lamports)                plain SOL
    sync(account)                            counts the lamports that came into an account for wrapped SOL
    unwrap(account, to, owner, lamports)     a part of it leaves as plain SOL
    close(account, to, owner)                all of it, with the rent
    rent(size)                               what an account of this size must hold
"""
from __future__ import annotations

from functools import cache
from struct import pack

from solders.instruction import Instruction
from solders.pubkey import Pubkey

from .core import SYSTEM_PROGRAM, TOKEN_PROGRAM, _r, _s, _w, _ws

SOL_MINT = Pubkey.from_string("So11111111111111111111111111111111111111112")
ATA_PROGRAM = Pubkey.from_string("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL")
LAMPORTS_PER_BYTE = 2575  # as on mainnet since the end of 2026


def rent(size: int) -> int:
    return (128 + size) * LAMPORTS_PER_BYTE


@cache
def ata(owner: Pubkey, mint: Pubkey) -> Pubkey:
    return Pubkey.find_program_address([bytes(owner), bytes(TOKEN_PROGRAM), bytes(mint)], ATA_PROGRAM)[0]


def create_ata(payer: Pubkey, owner: Pubkey, mint: Pubkey) -> Instruction:
    metas = [_ws(payer), _w(ata(owner, mint)), _r(owner), _r(mint), _r(SYSTEM_PROGRAM), _r(TOKEN_PROGRAM)]
    return Instruction(ATA_PROGRAM, b"\1", metas)


def pay(source: Pubkey, to: Pubkey, lamports: int) -> Instruction:
    return Instruction(SYSTEM_PROGRAM, pack("<IQ", 2, lamports), [_ws(source), _w(to)])


def sync(account: Pubkey) -> Instruction:
    return Instruction(TOKEN_PROGRAM, b"\x11", [_w(account)])


def unwrap(account: Pubkey, to: Pubkey, owner: Pubkey, lamports: int) -> Instruction:
    return Instruction(TOKEN_PROGRAM, pack("<BBQ", 45, 1, lamports), [_w(account), _w(to), _s(owner)])


def close(account: Pubkey, to: Pubkey, owner: Pubkey) -> Instruction:
    return Instruction(TOKEN_PROGRAM, b"\x09", [_w(account), _w(to), _s(owner)])


def transfer(source: Pubkey, mint: Pubkey, to: Pubkey, owner: Pubkey, amount: int) -> Instruction:
    """SPL Token's TransferChecked. Coins have 6 decimals and SOL has 9."""
    return Instruction(TOKEN_PROGRAM, pack("<BQB", 12, amount, 9 if mint == SOL_MINT else 6), [_w(source), _r(mint), _w(to), _s(owner)])
