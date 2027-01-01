"""The pad program for Python tests: addresses, records, instructions (SPEC 5 and 6).

    addresses     Pad(program, core).of(mint).coin
    records       Config, Coin              Coin.decode(data).stock
    instructions  Pad(...).buy(user, mint, coins, amount, least)
    terms         ConfigTerms, Tier: what the admin sets

Units: money in lamports (10^-9 SOL), coins in coin base units (10^-6), sizes in size units (1 su = 10^4 coin base units),
prices in lamports for one contract (10^10 coin base units).
"""
from __future__ import annotations

from dataclasses import astuple, dataclass, fields
from enum import IntEnum
from struct import pack, unpack_from
from typing import ClassVar, Mapping, Sequence

from solders.instruction import AccountMeta, Instruction
from solders.pubkey import Pubkey

from .core import INSTRUCTIONS_SYSVAR, NOBODY, SYSTEM_PROGRAM, TOKEN_PROGRAM, Order, _at, _r, _read, _s, _w, _ws, vault_address
from .tokens import ATA_PROGRAM, SOL_MINT, ata

SUPPLY = 10**15
FIRST_MONEY = 10_000_000  # the first money for a market's buffer, and the least that it should have
LEAST_MARGIN = 1_000_000
LEAST_MOVE = 500_000  # `tend` moves no smaller amount
PATIENCE = 2_800_000  # slots from the sell-out until `keep` is possible
PART = 512  # one `keep` adds a 512th to the pool at most
PAUSE = 50  # slots between two of them

RAYDIUM = Pubkey.from_string("CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C")
RAYDIUM_FEES = Pubkey.from_string("DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8")  # gets its price for a pool
POOL_BYTES = 82 + 637 + 4075 + 3 * 165  # the six accounts of a new pool


def on_raydium(tag: str, *keys: Pubkey) -> Pubkey:
    return Pubkey.find_program_address([tag.encode(), *map(bytes, keys)], RAYDIUM)[0]


RAYDIUM_AUTHORITY = on_raydium("vault_and_lp_mint_auth_seed")


class Op(IntEnum):
    INIT_CONFIG = 0
    SET_CONFIG = 1
    QUOTE = 2
    NEW_MINT = 3
    LAUNCH = 4
    OPEN = 5
    BUY = 6
    SELL = 7
    TEND = 8
    OPEN_PORTFOLIO = 9
    CLAIM_CREATOR = 10
    CLAIM_PROTOCOL = 11
    OFFER = 12
    ACCEPT = 13
    MIGRATE = 14
    COLLECT = 15
    KEEP = 16


class Err(IntEnum):
    CALL = 1000
    CONFIG = 1001
    COIN = 1002
    KEY = 1003
    ADMIN = 1004
    CREATOR = 1005
    PENDING = 1006
    NOTHING = 1007
    PARAMS = 1008
    MINT = 1009
    ADDRESS = 1010
    TIER = 1011
    PROGRAM = 1012
    SIGNER = 1013
    MOVED = 1014
    EARLY = 1015
    SMALL = 1020
    SLIPPAGE = 1021
    CASH = 1022
    REQUEST = 1030
    CALLER = 1031
    MARKET = 1032
    PRICE = 1033
    STALE = 1034
    LIMIT = 1035
    FAR = 1036


class Event(IntEnum):
    """The first number of a log line."""

    LAUNCH = 101
    BUY = 102
    SELL = 103
    LAST_BUY = 104
    PERP_BUY = 105
    PERP_SELL = 106
    PERP_BUY_REDUCES = 107
    PERP_SELL_REDUCES = 108
    PRICE = 109
    CLAIM_CREATOR = 110
    CLAIM_PROTOCOL = 111
    EXTRA = 112  # what a sale paid on top of the fee, or the coins that a buyer left to the vault
    MOVE = 113
    COLLECT = 114
    KEEP = 115


# what the admin sets (SPEC 3)


@dataclass(frozen=True)
class Tier:
    im: int
    mm: int
    liq: int
    step: int
    max_long: int
    max_short: int


@dataclass(frozen=True)
class ConfigTerms:
    x0: int = 28_245_288_028
    y0: int = 1_019_400_000 * 10**6
    sale: int = 753_400_000 * 10**6
    lp: int = 49_150_000 * 10**6
    out: int = 147_450_000 * 10**6
    stock: int = 50_000_000 * 10**6
    fee_bps: int = 100
    fee_vault_bps: int = 0
    fee_creator_bps: int = 5_000
    min_fee: int = 10_000
    spread_bps: int = 50
    spread_creator_bps: int = 0
    spread_protocol_bps: int = 0
    tiers: tuple[Tier, Tier, Tier] = (Tier(5_000, 2_500, 400, 200, 300, 300), Tier(3_334, 1_800, 400, 150, 300, 300),
                                      Tier(2_000, 1_200, 400, 100, 300, 300))

    def encode(self) -> bytes:
        numbers = [getattr(self, f.name) for f in fields(self) if f.name != "tiers"]
        return pack("<31Q", *numbers, *(n for tier in self.tiers for n in astuple(tier)))


# records


@dataclass(frozen=True)
class Config:
    MAGIC: ClassVar[int] = int.from_bytes(b"plconf01", "little")
    SIZE: ClassVar[int] = 544

    magic: int = _at(0)
    dex_bump: int = _at(8)
    admin: Pubkey = _at(16, "key")
    pending_admin: Pubkey = _at(48, "key")
    dex: Pubkey = _at(80, "key")
    core_vault: Pubkey = _at(112, "key")
    quote_mint: Pubkey = _at(144, "key")
    treasury: Pubkey = _at(176, "key")
    newest: Pubkey = _at(208, "key")
    launches: int = _at(240)
    x0: int = _at(248)
    y0: int = _at(256)
    sale: int = _at(264)
    lp: int = _at(272)
    out: int = _at(280)
    stock: int = _at(288)
    amm_config: Pubkey = _at(496, "key")

    @classmethod
    def decode(cls, data: bytes) -> Config:
        config = cls(**_read(cls, data))
        if len(data) != cls.SIZE or config.magic != cls.MAGIC:
            raise ValueError("not a config")
        return config

    @staticmethod
    def terms(data: bytes) -> bytes:
        """The 31 numbers of the admin, as they came in."""
        return bytes(data[248:496])


@dataclass(frozen=True)
class Coin:
    MAGIC: ClassVar[int] = int.from_bytes(b"plcoin01", "little")
    SIZE: ClassVar[int] = 752

    header: int = _at(0)
    request: int = _at(8)
    answer_price: int = _at(16)
    answer_quantity: int = _at(24)
    magic: int = _at(144)
    status: int = _at(152)
    mint: Pubkey = _at(160, "key")
    creator: Pubkey = _at(192, "key")
    pending_creator: Pubkey = _at(224, "key")
    coin_vault: Pubkey = _at(256, "key")
    sol_vault: Pubkey = _at(288, "key")
    market: Pubkey = _at(320, "key")
    maker: Pubkey = _at(352, "key")
    older: Pubkey = _at(384, "key")
    x: int = _at(416)
    y: int = _at(424)
    x0: int = _at(432)
    y_end: int = _at(440)
    lp: int = _at(448)
    stock: int = _at(456)
    net_long: int = _at(464)
    net_short: int = _at(472)
    longs: int = _at(480)
    shorts: int = _at(488)
    creator_owed: int = _at(496)
    protocol_owed: int = _at(504)
    market_id: int = _at(512)
    seq: int = _at(520)
    tier: int = _at(528)
    fee_bps: int = _at(536)
    fee_vault_bps: int = _at(544)
    fee_creator_bps: int = _at(552)
    min_fee: int = _at(560)
    spread_bps: int = _at(568)
    spread_creator_bps: int = _at(576)
    spread_protocol_bps: int = _at(584)
    im: int = _at(592)
    mm: int = _at(600)
    liq: int = _at(608)
    step: int = _at(616)
    max_long: int = _at(624)
    max_short: int = _at(632)
    created_slot: int = _at(640)
    number: int = _at(648)
    bump: int = _at(656)
    hand_bump: int = _at(664)
    mark: int = _at(672)  # the last price that Core got
    fund: int = _at(680)  # fees that may still go into the market's buffer
    relief: int = _at(688)  # fees that may pay for closings beyond Core's band
    out: int = _at(696)  # coins for Raydium
    aside: int = _at(704)  # the money that waits with them
    ended: int = _at(712)
    pool: Pubkey = _at(720, "key")

    @classmethod
    def decode(cls, data: bytes) -> Coin:
        coin = cls(**_read(cls, data))
        if len(data) != cls.SIZE or coin.magic != cls.MAGIC:
            raise ValueError("not a coin")
        return coin

    @property
    def in_vault(self) -> int:
        """I1: what the coin vault holds."""
        return self.y - self.y_end + self.lp + self.out + self.stock

    @property
    def others(self) -> int:
        """I2: coins of everybody else."""
        return SUPPLY - self.in_vault

    @property
    def claim(self) -> int:
        """What everybody else would get for all their coins now."""
        return self.x * self.others // (self.y + self.others)

    @property
    def owed(self) -> int:
        return self.creator_owed + self.protocol_owed

    def base(self, mark: int = 0) -> int:
        """The coins that the limits of both sides are shares of, at this price or at the coin's own one."""
        return self.lp or self.y * self.x // max(self.x, self.y * (mark or self.mark) // 10**10)

    def exit(self, x: int = 0, y: int = 0) -> int:
        """The price at which the vault could end all its contracts, now or with another curve."""
        y = (y or self.y) + (self.net_long - self.net_short) * 10**4
        return min(10**12, max(1, (x or self.x) * 10**10 // y)) if y > 0 else 10**12

    def paid(self, amount: int) -> int:
        """SPEC 6.8: what a sale brings."""
        def exposure(x: int, y: int) -> int:
            return -(-self.net_long * max(0, self.mark - self.exit(x, y)) // 10**6)

        gross = self.x * amount // (self.y + amount)
        extra = exposure(self.x - gross, self.y + amount) - max(exposure(self.x, self.y), self.x * 3 // 10**4)
        return gross - max(gross * self.fee_bps // 10**4, self.min_fee) - max(0, extra)

    def bought(self, amount: int) -> tuple[int, int, int]:
        """SPEC 6.6: what a buy for `amount` brings to the curve, the coins that the buyer gets, and those that he leaves to the vault."""
        def exposure(x: int, y: int) -> int:
            return -(-self.net_short * max(0, self.exit(x, y) - self.mark) // 10**6)

        used, out = amount, self.y * amount // (self.x + amount)
        if self.status == 1 and out >= self.y - self.y_end:
            out = self.y - self.y_end
            used = -(-self.x * out // self.y_end)
        x, y = self.x + used, self.y - out
        kept = -(-max(0, exposure(x, y) - max(exposure(self.x, self.y), self.x * 3 // 10**4)) * y // x)
        if y == self.y_end:
            kept = min(kept, out - 1)
        return used, out - kept, kept

    def back(self, gone: int) -> int:
        """SPEC 6.9: the coins that the vault buys back after so many contracts of net shorts ended in Core."""
        money = gone * self.mark // 10**6
        return min(gone * 10**4, self.y * money // (self.x + money), self.y - self.y_end - 1)

    def margin(self, q: int, p: int, rate: int = 0) -> int:
        """SPEC 4: the margin of `q` contracts at the price `p`, for the initial margin if no other rate is given."""
        worth = -(-q * p // 10**6)
        return max(LEAST_MARGIN, -(-worth * ((rate or self.im) + 20) // 10**4)) if q else 0

    def must(self, p: int) -> int:
        """SPEC 4, I8: what the vault must have in Core at the price `p`."""
        return self.margin(max(self.longs, self.shorts), p, self.im if self.longs and self.shorts else self.mm)


# addresses and instructions


@dataclass(frozen=True)
class Places:
    """All accounts of one coin."""

    mint: Pubkey
    coin: Pubkey
    coin_vault: Pubkey
    sol_vault: Pubkey
    hand: Pubkey
    market: Pubkey
    maker: Pubkey
    mover: Pubkey
    pool: Pubkey  # on Raydium


@dataclass(frozen=True)
class PoolPlaces:
    """The accounts of a coin's pool on Raydium, and the three token accounts of the mover."""

    lp_mint: Pubkey
    pool_sol: Pubkey
    pool_coins: Pubkey
    observations: Pubkey
    mover_sol: Pubkey
    mover_coins: Pubkey
    mover_lp: Pubkey


class Pad:
    def __init__(self, program: Pubkey, core: Pubkey):
        self.program, self.core = program, core
        self.config = self.address("conf")
        self.dex = self.address("dexa")
        self.core_vault, _ = vault_address(core, self.dex)
        self._places: dict[Pubkey, Places] = {}

    def address(self, tag: str, *keys: Pubkey | bytes) -> Pubkey:
        return Pubkey.find_program_address([tag.encode(), *map(bytes, keys)], self.program)[0]

    def of(self, mint: Pubkey) -> Places:
        if mint not in self._places:
            tags = "coin", "cvlt", "svlt", "hand", "mrkt", "make", "move", "pool"
            self._places[mint] = Places(mint, *(self.address(tag, mint) for tag in tags))
        return self._places[mint]

    def pool_of(self, mint: Pubkey) -> PoolPlaces:
        c = self.of(mint)
        lp = on_raydium("pool_lp_mint", c.pool)
        vaults = (on_raydium("pool_vault", c.pool, token) for token in (SOL_MINT, mint))
        return PoolPlaces(lp, *vaults, on_raydium("observation", c.pool), *(ata(c.mover, token) for token in (SOL_MINT, mint, lp)))

    def mint_of(self, creator: Pubkey, salt: bytes) -> Pubkey:
        return self.address("mint", creator, salt)

    def portfolio_of(self, user: Pubkey) -> Pubkey:
        return self.address("pfol", user)

    def _ix(self, op: Op, metas: Sequence[AccountMeta], data: bytes = b"") -> Instruction:
        return Instruction(self.program, bytes([op]) + data, list(metas))

    def init_config(self, admin: Pubkey, treasury: Pubkey, amm_config: Pubkey, terms: ConfigTerms = ConfigTerms()) -> Instruction:
        return self._ix(Op.INIT_CONFIG, [_ws(admin), _w(self.config), _w(self.dex), _r(SOL_MINT), _w(self.core_vault), _r(treasury),
                                         _r(self.core), _r(TOKEN_PROGRAM), _r(SYSTEM_PROGRAM), _r(amm_config)], terms.encode())

    def set_config(self, admin: Pubkey, treasury: Pubkey, amm_config: Pubkey, terms: ConfigTerms) -> Instruction:
        return self._ix(Op.SET_CONFIG, [_s(admin), _w(self.config), _r(treasury), _r(amm_config)], terms.encode())

    def new_mint(self, creator: Pubkey, salt: bytes) -> Instruction:
        return self._ix(Op.NEW_MINT, [_ws(creator), _w(self.mint_of(creator, salt)), _r(TOKEN_PROGRAM), _r(SYSTEM_PROGRAM)], salt)

    def launch(self, creator: Pubkey, mint: Pubkey, tier: int = 1) -> Instruction:
        c = self.of(mint)
        return self._ix(Op.LAUNCH, [_ws(creator), _w(self.config), _w(mint), _w(c.coin), _w(c.coin_vault), _w(c.sol_vault),
                                    _r(SOL_MINT), _r(TOKEN_PROGRAM), _r(SYSTEM_PROGRAM)], bytes([tier]))

    def open(self, payer: Pubkey, mint: Pubkey) -> Instruction:
        c = self.of(mint)
        return self._ix(Op.OPEN, [_ws(payer), _w(c.coin), _r(self.config), _w(self.dex), _w(c.market), _w(c.maker), _r(c.hand),
                                  _r(SOL_MINT), _r(self.core), _r(SYSTEM_PROGRAM)])

    def _spot(self, op: Op, user: Pubkey, mint: Pubkey, coins: Pubkey, amount: int, least: int, *others: AccountMeta) -> Instruction:
        c = self.of(mint)
        return self._ix(op, [_ws(user), _w(c.coin), _w(coins), _w(c.sol_vault), _w(c.coin_vault), _r(mint), _r(TOKEN_PROGRAM), *others],
                        pack("<QQ", amount, least))

    def buy(self, user: Pubkey, mint: Pubkey, coins: Pubkey, amount: int, least: int = 0) -> Instruction:
        return self._spot(Op.BUY, user, mint, coins, amount, least, _r(SYSTEM_PROGRAM))

    def sell(self, user: Pubkey, mint: Pubkey, coins: Pubkey, amount: int, least: int = 0) -> Instruction:
        return self._spot(Op.SELL, user, mint, coins, amount, least)

    def tend(self, mint: Pubkey, back: int = 0) -> Instruction:
        c = self.of(mint)
        return self._ix(Op.TEND, [_w(c.coin), _w(c.market), _w(c.maker), _r(c.hand), _w(c.sol_vault), _r(self.dex),
                                  _r(SOL_MINT), _w(self.core_vault), _r(TOKEN_PROGRAM), _r(self.core)], bytes([back]))

    def open_portfolio(self, user: Pubkey) -> Instruction:
        return self._ix(Op.OPEN_PORTFOLIO, [_ws(user), _w(self.portfolio_of(user)), _r(self.dex), _r(self.core), _r(SYSTEM_PROGRAM)])

    def claim_creator(self, creator: Pubkey, mint: Pubkey) -> Instruction:
        c = self.of(mint)
        return self._ix(Op.CLAIM_CREATOR, [_ws(creator), _w(c.coin), _w(c.sol_vault), _r(TOKEN_PROGRAM)])

    def claim_protocol(self, mint: Pubkey, treasury: Pubkey) -> Instruction:
        c = self.of(mint)
        return self._ix(Op.CLAIM_PROTOCOL, [_w(treasury), _w(c.coin), _w(c.sol_vault), _r(TOKEN_PROGRAM), _r(self.config)])

    def offer(self, who: Pubkey, account: Pubkey, successor: Pubkey) -> Instruction:
        return self._ix(Op.OFFER, [_s(who), _w(account)], bytes(successor))

    def accept(self, who: Pubkey, account: Pubkey) -> Instruction:
        return self._ix(Op.ACCEPT, [_s(who), _w(account)])

    def migrate(self, payer: Pubkey, mint: Pubkey, amm_config: Pubkey) -> Instruction:
        """The mover's accounts for SOL and for the coin must be there, and the one for the LP tokens must not."""
        c, p = self.of(mint), self.pool_of(mint)
        return self._ix(Op.MIGRATE, [
            _w(payer), _w(c.coin), _w(c.sol_vault), _w(c.coin_vault), _w(c.mover), _w(c.pool), _w(p.mover_sol), _w(p.mover_coins),
            _w(p.mover_lp), _r(self.config), _r(amm_config), _r(RAYDIUM_AUTHORITY), _r(SOL_MINT), _r(mint), _w(p.lp_mint), _w(p.pool_sol),
            _w(p.pool_coins), _w(RAYDIUM_FEES), _w(p.observations), _r(TOKEN_PROGRAM), _r(ATA_PROGRAM), _r(SYSTEM_PROGRAM), _r(RAYDIUM)])

    def collect(self, mint: Pubkey) -> Instruction:
        c = self.of(mint)
        money = ata(c.mover, SOL_MINT)
        return self._ix(Op.COLLECT, [_w(c.coin), _w(c.sol_vault), _r(c.mover), _w(money), _r(SOL_MINT), _r(TOKEN_PROGRAM)])

    def keep(self, mint: Pubkey) -> Instruction:
        return self._ix(Op.KEEP, [_w(self.of(mint).coin)])


def read_u64(data: bytes, offset: int) -> int:
    return unpack_from("<Q", data, offset)[0]


__all__ = ["SUPPLY", "FIRST_MONEY", "LEAST_MARGIN", "LEAST_MOVE", "PATIENCE", "PART", "PAUSE", "RAYDIUM", "RAYDIUM_FEES",
           "RAYDIUM_AUTHORITY", "POOL_BYTES", "Op", "Err", "Event", "Tier", "ConfigTerms", "Config", "Coin", "Places", "PoolPlaces",
           "Pad", "on_raydium", "read_u64", "NOBODY", "INSTRUCTIONS_SYSVAR", "Order", "Mapping"]
