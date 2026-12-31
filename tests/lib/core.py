"""Percolator Core (percolator-lean 180dce3e, and our three narrower operations) for Python tests: records, instructions, formulas.

Nothing here touches a network, a key or a test bank. The module turns account bytes into numbers, numbers into
instructions, and says in advance what the program will compute.

    constants     limits, statuses, error numbers
    records       Dex, Market, Position, Portfolio     Market.decode(data).markPrice
    instructions  Core(program, dex, mint)             core.refresh(portfolio, markets)
    matcher       what op 23 sends to a matcher, and the answer it wants
    formulas      margins, the cost of an order, liquidation prices, takeovers, funding

Field names are those of Records.lean. The records, errors and operations are listed in docs/CORE.md.

Units: money in base units of the collateral token (USDC: 10^-6 dollars), sizes in size units (10^6 are one contract),
prices in base units of collateral for one contract, rates in basis points. All integers, little endian.
"""
from __future__ import annotations

from dataclasses import dataclass, field, fields, replace
from enum import IntEnum
from fractions import Fraction
from struct import pack, unpack_from
from typing import ClassVar, Iterable, Mapping, NamedTuple, Sequence

from solders.instruction import AccountMeta, Instruction
from solders.pubkey import Pubkey

# constants

TOKEN_PROGRAM = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
SYSTEM_PROGRAM = Pubkey.from_string("11111111111111111111111111111111")
INSTRUCTIONS_SYSVAR = Pubkey.from_string("Sysvar1nstructions1111111111111111111111111")
NOBODY = Pubkey.default()  # 32 zero bytes, also the address of the System program: no key, no matcher

CONTRACT = 10**6  # size units in one contract
INDEX_SCALE = 10**4  # units of kLong and kShort in one unit of price
BPS = 10**4
ZERO = 2**62  # how kLong, kShort, premiumEwma and fundingOwed store 0
MAX_PRICE = 10**12
MAX_OI = 10**13  # size units on one side
MAX_NOTIONAL = 10**17  # base units on one side
MAX_STALENESS = 1_512_000  # slots
MAX_STEP_BPS = 1_500  # the program's own limit; the margin rules allow 1,318 at most
MAX_PASSED = 16  # markets in one trade or takeover
MAX_TRADED = 8  # of them with a quantity
SLOTS_PER_8H = 72_000
PREMIUM_BPS = 10**8  # a premium of one basis point in eight hours
EVERYTHING = 2**64 - 1  # op 15: take over all that is needed


class Status(IntEnum):
    ACTIVE = 0
    WIND_DOWN = 1
    RESOLVED = 2


class Side(IntEnum):
    FLAT = 0
    LONG = 1
    SHORT = 2


class Op(IntEnum):
    INIT_DEX = 0
    CREATE_MARKET = 2
    UPDATE_ORACLE = 4
    INIT_PORTFOLIO = 5
    DEPOSIT_COLLATERAL = 6
    WITHDRAW_COLLATERAL = 7
    DEPOSIT_CROSS_MARGIN_BUFFER = 8
    WITHDRAW_CROSS_MARGIN_BUFFER = 9
    REFRESH = 10
    TRADE = 11  # not in our build
    LIQUIDATE = 12
    CLEAR_DEAD_LEG = 13
    START_WIND_DOWN = 14
    TAKEOVER = 15
    RESOLVE_MARKET = 16
    CLAIM_RESOLVED = 17
    CLOSE_PORTFOLIO = 19
    CLAIM_REWARD = 21
    SET_MATCHER = 22
    TRADE_WITH_MATCHER = 23
    DEPOSIT_BANKRUPTCY_BUFFER = 24
    WITHDRAW_BANKRUPTCY_BUFFER = 25
    CLOSE_MARKET = 26
    CLOSE_EMPTIED = 27


class Err(IntEnum):
    """Core's own error numbers. A matcher's and SPL Token's numbers come back through Core unchanged."""

    INVALID_MAGIC = 100
    INVALID_STATUS = 101
    UNAUTHORIZED = 102
    INVALID_PARAMS = 103
    ORACLE_CLAMP = 104
    ORACLE_NOT_STALE = 105
    ORACLE_STALE = 106
    INSUFFICIENT_MARGIN = 107
    INSUFFICIENT_FUNDS = 108
    ALIASED_ACCOUNTS = 109
    MARKET_MISMATCH = 110
    OWNER_MISMATCH = 111
    MINT_MISMATCH = 112
    VAULT_MISMATCH = 113
    OI_LIMIT_EXCEEDED = 114
    POSITION_HEALTHY = 116
    NONZERO_OI = 118
    NONZERO_STATE = 119
    INVALID_TOKEN_PROGRAM = 120
    INVALID_SIDE = 121
    STALE_PORTFOLIO_LEG = 122
    INVALID_INSTRUCTION = 123
    LEG_NOT_FOUND = 125
    ORACLE_SAME_SLOT = 126
    DEX_MISMATCH = 127
    EXEC_PRICE_CLAMP = 130


# records

_FORMATS = {"u8": "<B", "u16": "<H", "u32": "<I", "u64": "<Q"}


def _at(offset: int, kind: str = "u64"):
    """A field of a record: where it starts, and what it is (u8, u16, u32, u64 or key)."""
    return field(metadata={"offset": offset, "kind": kind})


def _read(record: type, data: bytes, base: int = 0) -> dict:
    values = {}
    for f in fields(record):
        if "offset" in f.metadata:
            start, kind = base + f.metadata["offset"], f.metadata["kind"]
            values[f.name] = (Pubkey.from_bytes(data[start:start + 32]) if kind == "key"
                              else unpack_from(_FORMATS[kind], data, start)[0])
    return values


def _check(record: type, data: bytes) -> None:
    if len(data) != record.SIZE or bytes(data[:4]) != record.MAGIC:
        raise ValueError(f"not a {record.__name__}: {len(data)} bytes that start with {bytes(data[:4])!r}")


@dataclass(frozen=True)
class Dex:
    MAGIC: ClassVar[bytes] = b"PDEX"
    SIZE: ClassVar[int] = 80

    vaultBump: int = _at(4, "u8")
    decimals: int = _at(5, "u8")
    allowFreeze: int = _at(6, "u8")
    quoteMint: Pubkey = _at(8, "key")
    vaultPda: Pubkey = _at(40, "key")
    nextMarketId: int = _at(72)  # the first market gets 1

    @classmethod
    def decode(cls, data: bytes) -> Dex:
        _check(cls, data)
        return cls(**_read(cls, data))


class SideOf(NamedTuple):
    """One side of a market. After a liquidation it can have more units than contracts: then it is cut."""

    contracts: int
    units: int
    index: int

    @property
    def is_cut(self) -> bool:
        return self.units > self.contracts


@dataclass(frozen=True)
class Market:
    MAGIC: ClassVar[bytes] = b"MKTP"
    SIZE: ClassVar[int] = 472

    status: int = _at(4, "u8")
    maxFrontBps: int = _at(6, "u16")
    marketId: int = _at(8)
    dex: Pubkey = _at(16, "key")
    oracleAuth: Pubkey = _at(48, "key")  # the price key
    rewardRecipient: Pubkey = _at(80, "key")
    crossMarginBufferAuth: Pubkey = _at(112, "key")
    bankruptcyBufferAuth: Pubkey = _at(144, "key")
    rentTo: Pubkey = _at(176, "key")
    imBps: int = _at(208)
    mmBps: int = _at(216)
    liqFeeBps: int = _at(224)
    tradeFeeBps: int = _at(232)
    maxMoveBps: int = _at(240)
    maxOi: int = _at(248)
    minMm: int = _at(256)  # here minMm comes first; in the data of op 2 maxStaleness does
    maxStaleness: int = _at(264)
    fundingCfg: int = _at(272)
    markPrice: int = _at(280)  # 0: no price yet
    lastOracleSlot: int = _at(288)
    premiumEwma: int = _at(296)  # above ZERO the longs pay
    kLong: int = _at(304)
    kShort: int = _at(312)
    oiLong: int = _at(320)
    oiShort: int = _at(328)
    rawBasisLong: int = _at(336)
    rawBasisShort: int = _at(344)
    activeLegs: int = _at(352)
    realizedPool: int = _at(360)
    crossMarginBuffer: int = _at(368)
    totalPosPnl: int = _at(376)
    crossMarginLent: int = _at(384)
    bankruptcyBuffer: int = _at(392)
    rewardAccrued: int = _at(400)
    resolvedNum: int = _at(408)
    resolvedDen: int = _at(416)
    remLong: int = _at(424)
    remShort: int = _at(432)
    premiumSlot: int = _at(440)
    fundingOwed: int = _at(448)
    windDownSlot: int = _at(456)
    minBankruptcyBufferBps: int = _at(464)

    @classmethod
    def decode(cls, data: bytes) -> Market:
        _check(cls, data)
        return cls(**_read(cls, data))

    @property
    def money(self) -> int:
        """What this market has in the DEX's vault."""
        return self.realizedPool + self.crossMarginBuffer + self.bankruptcyBuffer + self.rewardAccrued

    def side(self, side: int) -> SideOf:
        if side == Side.LONG:
            return SideOf(self.oiLong, self.rawBasisLong, self.kLong)
        if side == Side.SHORT:
            return SideOf(self.oiShort, self.rawBasisShort, self.kShort)
        raise ValueError("a flat position has no side")

    @property
    def is_empty(self) -> bool:
        """Nobody holds a contract or a unit. Then op 4 takes any price."""
        return not (self.oiLong or self.oiShort or self.rawBasisLong or self.rawBasisShort)

    def is_young(self, slot: int) -> bool:
        return self.markPrice != 0 and slot <= self.lastOracleSlot + self.maxStaleness

    def step(self, slot: int) -> int:
        """How far op 4 may move the price at this slot while somebody holds a position."""
        half = slot - self.lastOracleSlot == 1 and self.maxMoveBps > 1
        return self.markPrice * (self.maxMoveBps // 2 if half else self.maxMoveBps) // BPS


@dataclass(frozen=True)
class Position:
    """A taken place of a portfolio. With side FLAT it is closed, and only its unpaid gain waits."""

    SIZE: ClassVar[int] = 96

    place: int  # 0 to 7; op 17 asks for it
    side: int = _at(1, "u8")
    marketId: int = _at(8)
    market: Pubkey = _at(16, "key")
    rawBasis: int = _at(48)  # units, see `contracts`
    entryK: int = _at(56)  # the index at the last settling, not at the opening
    posPnl: int = _at(64)
    cachedMm: int = _at(72)
    cachedIm: int = _at(80)
    lockedMm: int = _at(88)


@dataclass(frozen=True)
class Portfolio:
    MAGIC: ClassVar[bytes] = b"PFLO"
    SIZE: ClassVar[int] = 904
    HEADER: ClassVar[int] = 136
    PLACES: ClassVar[int] = 8

    positions: tuple[Position, ...]  # the taken places only
    bankrupt: int = _at(4, "u32")  # not 0 after op 12 closed something. A deposit clears it
    dex: Pubkey = _at(8, "key")
    owner: Pubkey = _at(40, "key")
    matcherCtx: Pubkey = _at(72, "key")
    capital: int = _at(104)  # free money
    totalLockedMm: int = _at(112)
    totalMm: int = _at(120)
    totalIm: int = _at(128)

    @classmethod
    def decode(cls, data: bytes) -> Portfolio:
        _check(cls, data)
        places = [cls.HEADER + Position.SIZE * j for j in range(cls.PLACES)]
        taken = tuple(Position(place=j, **_read(Position, data, at)) for j, at in enumerate(places) if data[at])
        return cls(positions=taken, **_read(cls, data))

    @property
    def money(self) -> int:
        """What this portfolio has in the DEX's vault. Unpaid gains are not money yet."""
        return self.capital + self.totalLockedMm

    @property
    def withdrawable(self) -> int:
        """The largest amount that op 7 pays out. True right after a refresh."""
        return max(0, min(self.capital, self.money - self.totalIm))

    def in_market(self, market: Pubkey) -> Position | None:
        return next((p for p in self.positions if p.market == market), None)


def markets_of(*portfolios: Portfolio, also: Mapping[Pubkey, int] = {}) -> list[Pubkey]:
    """Every market in which one of these portfolios has a taken place, each once, by ascending marketId. That is the
    list that ops 10 and 12 want for one portfolio, and ops 11, 15 and 23 for two. `also`: {market: marketId} of
    markets that are traded and in which nobody has a place yet."""
    numbers = {p.market: p.marketId for portfolio in portfolios for p in portfolio.positions} | dict(also)
    return sorted(numbers, key=numbers.__getitem__)


# instructions


@dataclass(frozen=True)
class Terms:
    """The rules of a market. Op 2 fixes them for ever. The order is that of the instruction's data."""

    imBps: int
    mmBps: int
    liqFeeBps: int
    tradeFeeBps: int
    maxMoveBps: int
    rewardRecipient: Pubkey
    rentTo: Pubkey
    maxOi: int = MAX_OI
    maxStaleness: int = MAX_STALENESS
    minMm: int = 1
    fundingCfg: int = 0
    maxFrontBps: int = 0
    crossMarginBufferAuth: Pubkey = NOBODY  # NOBODY: the pot cannot be taken out before the market is resolved
    bankruptcyBufferAuth: Pubkey = NOBODY
    minBankruptcyBufferBps: int = 0

    def encode(self) -> bytes:
        numbers = (self.imBps, self.mmBps, self.liqFeeBps, self.tradeFeeBps, self.maxMoveBps, self.maxOi,
                   self.maxStaleness, self.minMm, self.fundingCfg, self.maxFrontBps)
        keys = self.rewardRecipient, self.crossMarginBufferAuth, self.bankruptcyBufferAuth, self.rentTo
        return pack("<10Q", *numbers) + b"".join(map(bytes, keys)) + pack("<Q", self.minBankruptcyBufferBps)

    @property
    def is_sound(self) -> bool:
        """Whether op 2 takes these terms (else 103)."""
        cap = self.fundingCfg >> 32 & 0xFFFF
        return (least_mm_bps(self.maxMoveBps, self.liqFeeBps) <= self.mmBps
                and self.mmBps + self.maxMoveBps <= self.imBps <= BPS
                and 1 <= self.maxMoveBps <= MAX_STEP_BPS and 1 <= self.maxStaleness <= MAX_STALENESS
                and 1 <= self.minMm <= MAX_NOTIONAL and 1 <= self.maxOi <= MAX_OI
                and self.tradeFeeBps <= 1_000 and self.maxFrontBps <= BPS and self.minBankruptcyBufferBps <= BPS
                and (self.fundingCfg == 0 or 1 <= cap <= 1_000)
                and (self.tradeFeeBps == 0 or self.rewardRecipient != NOBODY)
                and (self.crossMarginBufferAuth != NOBODY or self.rewardRecipient != NOBODY)
                and self.rentTo != NOBODY)


class Order(NamedTuple):
    """Op 23: what the taker signs for one market."""

    buys: bool
    quantity: int  # the most; the matcher may fill less
    limit: int  # the worst price. Never 0, also for a seller
    only_reduce: bool = False  # a check, not a cap: refused if the position is smaller than what is filled


def vault_address(program: Pubkey, dex: Pubkey) -> tuple[Pubkey, int]:
    return Pubkey.find_program_address([b"dvlt", bytes(dex)], program)


def _r(key: Pubkey) -> AccountMeta:
    return AccountMeta(key, is_signer=False, is_writable=False)


def _w(key: Pubkey) -> AccountMeta:
    return AccountMeta(key, is_signer=False, is_writable=True)


def _s(key: Pubkey) -> AccountMeta:
    return AccountMeta(key, is_signer=True, is_writable=False)


def _ws(key: Pubkey) -> AccountMeta:
    return AccountMeta(key, is_signer=True, is_writable=True)


class Core:
    """The operations of our build of Core for one DEX.

    The accounts of a DEX, a market and a portfolio are made before by System CreateAccount: `SIZE` bytes, owner Core. The
    new address signs that and op 0, 2 or 5, so both belong in one transaction. Core makes the vault itself.

    `markets` is always the list of `markets_of`. Ops 10 and 12 want exactly that list; ops 11, 15 and 23 take more
    markets too, at most 16, but the order must stay ascending.
    """

    def __init__(self, program: Pubkey, dex: Pubkey, mint: Pubkey):
        self.program, self.dex, self.mint = program, dex, mint
        self.vault, self.vault_bump = vault_address(program, dex)

    def _ix(self, op: Op, metas: Iterable[AccountMeta], data: bytes = b"") -> Instruction:
        return Instruction(self.program, bytes([op]) + data, list(metas))

    # setting up

    def init_dex(self, payer: Pubkey, allow_freeze: bool) -> Instruction:
        """0. `allow_freeze` must be true for a mint with a freeze authority, as USDC has. The payer pays for the vault."""
        return self._ix(Op.INIT_DEX, [_ws(self.dex), _ws(payer), _r(self.mint), _w(self.vault), _r(TOKEN_PROGRAM),
                                      _r(SYSTEM_PROGRAM)], bytes([allow_freeze]))

    def create_market(self, market: Pubkey, price_key: Pubkey, terms: Terms) -> Instruction:
        """2. The first price is possible from the next slot on. In our build the dex signs."""
        return self._ix(Op.CREATE_MARKET, [_ws(self.dex), _ws(market), _r(self.mint), _r(price_key)], terms.encode())

    def init_portfolio(self, portfolio: Pubkey, owner: Pubkey) -> Instruction:
        """5."""
        return self._ix(Op.INIT_PORTFOLIO, [_r(self.dex), _ws(portfolio), _s(owner)])

    def set_matcher(self, portfolio: Pubkey, owner: Pubkey, context: Pubkey = NOBODY) -> Instruction:
        """22. From now on the program that owns `context` may trade for this portfolio, without a signature. In our build the
        dex signs."""
        return self._ix(Op.SET_MATCHER, [_w(portfolio), _s(owner), _r(context), _s(self.dex)])

    # prices

    def update_oracle(self, market: Pubkey, price_key: Pubkey, price: int) -> Instruction:
        """4. At most one price in a slot, and at most `Market.step` away while somebody holds a position."""
        return self._ix(Op.UPDATE_ORACLE, [_w(market), _s(price_key)], pack("<Q", price))

    # money. `signer` may spend from `tokens`, or is the key that is paid to `tokens`

    def _pay(self, op: Op, place: Pubkey, signer: Pubkey, tokens: Pubkey, amount: int,
             markets: Iterable[Pubkey] = ()) -> Instruction:
        return self._ix(op, [_r(self.dex), _w(place), _s(signer), _w(tokens), _r(self.mint), _w(self.vault),
                             _r(TOKEN_PROGRAM), *map(_r, markets)], pack("<Q", amount))

    def deposit(self, portfolio: Pubkey, signer: Pubkey, tokens: Pubkey, amount: int) -> Instruction:
        """6. Anybody may pay into any portfolio. It does not fill a short lock: refresh after it."""
        return self._pay(Op.DEPOSIT_COLLATERAL, portfolio, signer, tokens, amount)

    def withdraw(self, portfolio: Pubkey, owner: Pubkey, tokens: Pubkey, amount: int,
                 markets: Iterable[Pubkey] = ()) -> Instruction:
        """7. `markets`: those of all open positions, in any order. At most `Portfolio.withdrawable`."""
        return self._pay(Op.WITHDRAW_COLLATERAL, portfolio, owner, tokens, amount, markets)

    def deposit_cross_margin_buffer(self, market: Pubkey, signer: Pubkey, tokens: Pubkey, amount: int) -> Instruction:
        """8."""
        return self._pay(Op.DEPOSIT_CROSS_MARGIN_BUFFER, market, signer, tokens, amount)

    def withdraw_cross_margin_buffer(self, market: Pubkey, key: Pubkey, tokens: Pubkey, amount: int) -> Instruction:
        """9."""
        return self._pay(Op.WITHDRAW_CROSS_MARGIN_BUFFER, market, key, tokens, amount)

    def deposit_bankruptcy_buffer(self, market: Pubkey, signer: Pubkey, tokens: Pubkey, amount: int) -> Instruction:
        """24. With an empty buffer the first bankruptcy ends the market."""
        return self._pay(Op.DEPOSIT_BANKRUPTCY_BUFFER, market, signer, tokens, amount)

    def withdraw_bankruptcy_buffer(self, market: Pubkey, key: Pubkey, tokens: Pubkey, amount: int) -> Instruction:
        """25."""
        return self._pay(Op.WITHDRAW_BANKRUPTCY_BUFFER, market, key, tokens, amount)

    def claim_reward(self, market: Pubkey, key: Pubkey, tokens: Pubkey, amount: int = 0) -> Instruction:
        """21. Amount 0 takes all."""
        return self._pay(Op.CLAIM_REWARD, market, key, tokens, amount)

    # trades

    def trade_with_matcher(self, taker: Pubkey, taker_owner: Pubkey, maker: Pubkey, matcher: Pubkey, context: Pubkey,
                           markets: Sequence[Pubkey], orders: Mapping[Pubkey, Order]) -> Instruction:
        """23. Only the taker's owner signs. `matcher` is the program that owns `context`, and `context` is the
        maker's `matcherCtx`. The maker must be refreshed, the taker only in markets that are not traded here."""
        data = b"".join(pack("<BBQQ", o.only_reduce, o.buys, o.quantity, o.limit)
                        for o in _lines(markets, orders, Order(False, 0, 0)))
        return self._ix(Op.TRADE_WITH_MATCHER, [_r(self.dex), _w(taker), _s(taker_owner), _w(maker), _r(matcher),
                                                _w(context), _r(INSTRUCTIONS_SYSVAR), *map(_w, markets)], data)

    # what anybody may do for anybody

    def refresh(self, portfolio: Pubkey, markets: Iterable[Pubkey]) -> Instruction:
        """10. Settles the whole portfolio. Refused with 107 if a position is broke: then `liquidate` works."""
        return self._ix(Op.REFRESH, [_r(self.dex), _w(portfolio), *map(_w, markets)])

    def liquidate(self, portfolio: Pubkey, markets: Iterable[Pubkey]) -> Instruction:
        """12. A refresh that also closes every broke position."""
        return self._ix(Op.LIQUIDATE, [_r(self.dex), _w(portfolio), *map(_w, markets)])

    def takeover(self, loser: Pubkey, taker: Pubkey, taker_owner: Pubkey, markets: Sequence[Pubkey], market: Pubkey,
                 contracts: int = EVERYTHING) -> Instruction:
        """15. Both portfolios have to be refreshed. Never more is taken than makes the lock full again."""
        data = b"".join(pack("<Q", q) for q in _lines(markets, {market: contracts}, 0))
        return self._ix(Op.TAKEOVER, [_r(self.dex), _w(loser), _w(taker), _s(taker_owner), *map(_w, markets)], data)

    # the end of a market, a portfolio

    def clear_dead_leg(self, market: Pubkey, portfolio: Pubkey) -> Instruction:
        """13. Closes one settled position without a counterparty, in wind-down or if it is worth no contract."""
        return self._ix(Op.CLEAR_DEAD_LEG, [_w(market), _w(portfolio)])

    def start_wind_down(self, market: Pubkey) -> Instruction:
        """14. Needs a price older than maxStaleness. For ever."""
        return self._ix(Op.START_WIND_DOWN, [_w(market)])

    def resolve_market(self, market: Pubkey) -> Instruction:
        """16. Needs a wind-down without open positions. Fixes the payout ratio."""
        return self._ix(Op.RESOLVE_MARKET, [_w(market)])

    def claim_resolved(self, market: Pubkey, portfolio: Pubkey, place: int) -> Instruction:
        """17. `place`: `Position.place` of the waiting gain."""
        return self._ix(Op.CLAIM_RESOLVED, [_w(market), _w(portfolio)], bytes([place]))

    def close_market(self, market: Pubkey, rent_to: Pubkey) -> Instruction:
        """26. Needs a resolved market without money."""
        return self._ix(Op.CLOSE_MARKET, [_w(market), _w(rent_to)])

    def close_portfolio(self, portfolio: Pubkey, owner: Pubkey) -> Instruction:
        """19. Needs a portfolio without money and without a taken place."""
        return self._ix(Op.CLOSE_PORTFOLIO, [_w(portfolio), _ws(owner)])

    def close_emptied(self, portfolio: Pubkey, taker: Pubkey) -> Instruction:
        """27. Anybody closes a portfolio that op 12 emptied, and gets its rent."""
        return self._ix(Op.CLOSE_EMPTIED, [_w(portfolio), _w(taker)])


def _lines(markets: Sequence[Pubkey], orders: Mapping, blank) -> list:
    """One line for each passed market, in their order."""
    missing = [str(k) for k in orders if k not in markets]
    if missing:
        raise ValueError(f"traded but not in the list of markets: {missing}")
    return [orders.get(k, blank) for k in markets]


# the matcher protocol of op 23

ANSWER_MAGIC = 1_413_829_197  # "MRET" and the status 0, as one u64
CONTEXT_SIZE = 144  # the least length of a matcher's account. Its own data can start here


class Ask(NamedTuple):
    """One line of what Core asks a matcher."""

    takerBuys: bool
    oldPrice: bool  # the market winds down, or its price is not young
    makerSide: int
    marketId: int
    quantity: int
    mark: int
    bandBps: int  # imBps - mmBps: how far a price may be from the mark
    makerContracts: int


def encode_request(number: int, asks: Sequence[Ask]) -> bytes:
    """The data of Core's call. `number`: the u64 at offset 8 of the matcher's account before the call, plus 1."""
    return pack("<BB6xQ", 2, len(asks), number) + b"".join(pack("<BBB5x5Q", *ask) for ask in asks)


def decode_request(data: bytes) -> tuple[int, list[Ask]]:
    op, count, number = unpack_from("<BB6xQ", data)
    if op != 2 or len(data) != 16 + 48 * count:
        raise ValueError("not a request of Core")
    rows = (unpack_from("<BBB5x5Q", data, 16 + 48 * j) for j in range(count))
    return number, [Ask(bool(buys), bool(old), *rest) for buys, old, *rest in rows]


def encode_answer(number: int, quotes: Sequence[tuple[int, int]]) -> bytes:
    """What a matcher writes at the start of its account. A quote is (price, quantity), one for each ask."""
    return pack("<QQ", ANSWER_MAGIC, number) + b"".join(pack("<QQ", *quote) for quote in quotes)


def decode_answer(context: bytes, count: int) -> tuple[int, list[tuple[int, int]]]:
    magic, number = unpack_from("<QQ", context)
    if magic != ANSWER_MAGIC:
        raise ValueError("no answer of a matcher")
    return number, [unpack_from("<QQ", context, 16 + 16 * j) for j in range(count)]


# formulas


def _up(a: int, b: int) -> int:
    """a / b, rounded up."""
    return -(-a // b)


def least_mm_bps(step_bps: int, liq_fee_bps: int) -> int:
    """The least mmBps for a largest price step and a takeover fee: five steps and then the fee."""
    five = 5 * step_bps + _up(12 * step_bps**2, BPS)
    return five + liq_fee_bps + _up(liq_fee_bps * five, BPS)


# positions


def value(contracts: int, mark: int) -> int:
    """What size units are worth, rounded up."""
    return _up(contracts * mark, CONTRACT)


def margin(contracts: int, m: Market, bps: int, is_cut: bool = False) -> int:
    """The margin of an open position of this size at the market's price."""
    cushion = _up(contracts, 2 * CONTRACT) if is_cut else 0
    return max(_up(value(contracts, m.markPrice) * bps, BPS) + cushion, m.minMm)


def contracts(p: Position, m: Market) -> int:
    """What can be closed of a position. One unit is one contract until a liquidation cuts the side."""
    if p.side == Side.FLAT:
        return 0
    side = m.side(p.side)
    return p.rawBasis * side.contracts // side.units if side.is_cut else p.rawBasis


def signed_contracts(p: Position | None, m: Market) -> int:
    """The same, above 0 for a long and below 0 for a short."""
    if p is None or p.side == Side.FLAT:
        return 0
    return contracts(p, m) if p.side == Side.LONG else -contracts(p, m)


def margin_of(p: Position, m: Market, bps: int) -> int:
    """What cachedMm (bps = mmBps) or cachedIm (imBps) is after a refresh."""
    if p.side == Side.FLAT:
        return 0
    side = m.side(p.side)
    size = _up(p.rawBasis * side.contracts, side.units) if side.is_cut else p.rawBasis
    return margin(size, m, bps, side.is_cut)


def result(p: Position, m: Market) -> int:
    """What price and funding did to a position since it was settled last. Rounded against the trader."""
    if p.side == Side.FLAT:
        return 0
    return p.rawBasis * (m.side(p.side).index - p.entryK) // (CONTRACT * INDEX_SCALE)


def equity(portfolio: Portfolio, markets: Mapping[Pubkey, Market]) -> int:
    """Money and all gains and losses at the prices now, also those that are not booked or not paid."""
    return portfolio.money + sum(p.posPnl + result(p, markets[p.market]) for p in portfolio.positions)


def takeover_price(m: Market, held: int, money: int, mm_others: int = 0) -> Fraction:
    """The "liquidation price": beyond it anybody may take over. `held` is signed, `money` the equity now,
    `mm_others` the maintenance margins in other markets, whose prices stand still. Not positive: never."""
    return ((held * m.markPrice + (mm_others - money) * CONTRACT)
            / (held - Fraction(abs(held) * m.mmBps, BPS)))


def broke_price(m: Market, held: int, money: int) -> Fraction:
    """Beyond it the only position of a portfolio has lost more than there is, and op 12 closes it."""
    return m.markPrice - Fraction(money * CONTRACT, held)


# orders


class OrderCost(NamedTuple):
    opens: int  # contracts that are opened or taken over. Only they cost a fee and need margin
    fee: int  # to rewardAccrued. The other side pays its own
    difference: int  # to the other trader, for the distance of the price from the mark. Below 0: received

    @property
    def total(self) -> int:
        return self.fee + self.difference


def order_cost(m: Market, held: int, quantity: int, price: int = 0) -> OrderCost:
    """What a trade takes from one side at once. `held` and `quantity` are signed: above 0 long, or bought.
    Price 0 is the mark."""
    price = price or m.markPrice
    size, against = abs(quantity), max(0, -held if quantity > 0 else held)
    opens = size - min(size, against)
    difference = _up(size * abs(price - m.markPrice), CONTRACT)
    worse = price > m.markPrice if quantity > 0 else price < m.markPrice
    return OrderCost(opens, _up(value(opens, m.markPrice) * m.tradeFeeBps, BPS), difference if worse else -difference)


# takeovers


class Takeable(NamedTuple):
    smallest: int
    needed: int


def takeable(p: Position, m: Market) -> Takeable:
    """The smallest piece of a short position that op 15 takes, and the piece that fills its lock."""
    rounding = 6 + (2 * (m.markPrice // CONTRACT) if m.side(p.side).is_cut else 0)

    def part(money: int, bps: int) -> int:
        return _up(_up(money * BPS, bps) * CONTRACT, m.markPrice)

    held, net = contracts(p, m), m.mmBps - m.liqFeeBps
    smallest = max(1, part(m.minMm, m.mmBps), part(rounding, net))
    enough = max(smallest, part(rounding + p.cachedMm - p.lockedMm, net))
    return Takeable(smallest, held if held - enough <= smallest else enough)


def takeover_fee(p: Position, m: Market, taken: int, units_gone: int | None = None) -> int:
    """What the taker gets out of the loser's lock. On a side that is not cut the units are the contracts."""
    units_gone = taken if units_gone is None else units_gone
    return min(taken * m.markPrice // CONTRACT * m.liqFeeBps // BPS, p.lockedMm * units_gone // p.rawBasis)


# funding. A premium is in parts of 10^12 for eight hours, "owed" in premiums times slots. Above 0 longs pay

_OWED_PER_INDEX = 10**12 * SLOTS_PER_8H // INDEX_SCALE
_LONGEST_WAIT = 10 * SLOTS_PER_8H


def funding_cfg(cap_bps: int, fade_slots: int) -> int:
    """The field fundingCfg: the cap for eight hours, and in how many slots the premium fades (0: never)."""
    return 0 if cap_bps == 0 else fade_slots << 48 | cap_bps << 32


def largest_premium(m: Market) -> int:
    return min(m.maxMoveBps, m.fundingCfg >> 32 & 0xFFFF) * PREMIUM_BPS


def _fade(m: Market) -> int:
    slots = m.fundingCfg >> 48
    return largest_premium(m) // slots if slots else 0


def premium_at(m: Market, slot: int) -> int:
    """The premium now. Divided by `PREMIUM_BPS` it is the funding rate in basis points for eight hours."""
    stored = m.premiumEwma - ZERO
    size = max(0, abs(stored) - _fade(m) * (slot - m.premiumSlot))
    return size if stored >= 0 else -size


def funding_owed_at(m: Market, slot: int) -> int:
    """What the premium of every slot since the last price or fill adds to what is owed already."""
    first = max(m.lastOracleSlot, m.premiumSlot) - m.premiumSlot
    last = min(slot, m.lastOracleSlot + _LONGEST_WAIT) - m.premiumSlot
    size, fade = abs(m.premiumEwma - ZERO), _fade(m)
    if fade:
        last = min(last, _up(size, fade))  # after that nothing is left of it
    slots = max(0, last - first)
    grown = slots * size - fade * (first + first + slots - 1) * slots // 2
    return m.fundingOwed - ZERO + (grown if m.premiumEwma >= ZERO else -grown)


def after_price(m: Market, price: int, slot: int) -> Market:
    """The whole market record after op 4 gave this price at this slot."""
    owed = 0 if m.is_empty else funding_owed_at(m, slot)
    sign = (owed > 0) - (owed < 0)
    room = max(0, m.step(slot) - abs(price - m.markPrice)) * INDEX_SCALE
    charge = min(abs(owed) * m.markPrice // _OWED_PER_INDEX, room)
    paid = _up(charge * _OWED_PER_INDEX, m.markPrice) if charge else 0
    left = min(abs(owed) - paid, largest_premium(m) * _LONGEST_WAIT)
    gain = (price - m.markPrice) * INDEX_SCALE - sign * charge  # of a long contract

    def moved(side: SideOf, rest: int, step: int) -> tuple[int, int]:
        """The index of a side and what is left over. On a cut side one unit gets its share of the step."""
        units = max(1, side.units)
        shared = side.contracts if side.is_cut else units
        return divmod(units * side.index + min(rest, units - 1) + step * shared, units)

    (k_long, rem_long) = moved(m.side(Side.LONG), m.remLong, gain)
    (k_short, rem_short) = moved(m.side(Side.SHORT), m.remShort, -gain)
    return replace(m, markPrice=price, lastOracleSlot=slot, fundingOwed=ZERO + sign * left, kLong=k_long,
                   kShort=k_short, remLong=rem_long, remShort=rem_short)


def premium_after_fill(m: Market, slot: int, price: int, passed_on: int, open_after: int) -> int:
    """The premium (signed) after a fill. `passed_on`: the contracts that were opened or handed over, not those that
    both sides closed. `open_after`: the larger side after the fill. Price 0 is the mark."""
    now = premium_at(m, slot)
    if m.tradeFeeBps == 0 or passed_on == 0:
        return m.premiumEwma - ZERO
    far = 0 if price == 0 else min(abs(price - m.markPrice) * 10**6 // m.markPrice, largest_premium(m) // 10**6)
    own = (far if price >= m.markPrice else -far) * 10**6
    pull = (own - now) * min(passed_on * 10**6 // open_after, 250_000)
    return now + (pull // 10**6 if pull >= 0 else -(-pull // 10**6))
