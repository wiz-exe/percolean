"""Every error number of SPEC 10 on purpose, with the condition of SPEC on both sides of its border. After each refusal the
whole bank is as before.

    .venv/Scripts/python.exe tests/test_refusals.py [name of a test ...]
"""
import sys
from dataclasses import astuple, replace
from pathlib import Path
from struct import pack

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.instruction import Instruction  # noqa: E402
from solders.pubkey import Pubkey  # noqa: E402
from solders.rent import Rent  # noqa: E402
from solders.token.state import Mint  # noqa: E402

from lib.core import INSTRUCTIONS_SYSVAR, NOBODY, TOKEN_PROGRAM, _r, _s, _w  # noqa: E402
from lib.core import Ask, Order, Portfolio, Side, encode_request  # noqa: E402
from lib.keeper import collect  # noqa: E402
from lib.pad import SUPPLY, Coin, Config, ConfigTerms, Err, Event, Op, Tier  # noqa: E402
from lib.world import COIN, SOL, USD, World  # noqa: E402
from lib.wrong import STRANGER, TOKEN_2022, Lab, run, swap, with_data  # noqa: E402

MOST = 2**64 - 1


class Bench:
    """A coin of ann with a market, whose price has arrived at the curve. Eve has coins, and money in Core."""

    def __init__(self, tier: int = 1):
        self.w = w = World()
        self.ann, self.bob, self.eve = w.user(20_000), w.user(20_000), w.user(20_000)
        self.mint = w.launch(self.ann, tier)
        self.at = w.places(self.mint)
        w.buy(self.ann, self.mint, 2_000 * USD)
        w.buy(self.eve, self.mint, 100 * USD)
        self.follow()
        w.deposit(self.eve, 1_000 * USD)
        self.lab = Lab(w)

    def follow(self) -> None:
        """The price for Core goes to the curve's."""
        while True:
            self.w.next(2)
            self.w.tend(self.mint)
            if self.w.market(self.mint).markPrice == self.price:
                return

    @property
    def price(self) -> int:
        coin = self.w.coin(self.mint)
        return min(10**12, max(1, coin.x * 10**10 // coin.y))

    @property
    def coin(self) -> Coin:
        return self.w.coin(self.mint)

    def order(self, buys: bool, quantity: int, reduce: bool = False) -> Instruction:
        """Op 23 for eve."""
        return self.w.trade_ix(self.eve, self.mint, buys, quantity, reduce=reduce)

    def buy(self, amount: int, least: int = 0) -> Instruction:
        return self.w.pad.buy(self.eve.id, self.mint, self.eve.usdc, self.eve.coins[self.mint], amount, least)

    def sell(self, amount: int, least: int = 0) -> Instruction:
        return self.w.pad.sell(self.eve.id, self.mint, self.eve.usdc, self.eve.coins[self.mint], amount, least)


def spoiled(lab: Lab, key: Pubkey, magic: int):
    """Makes one thing wrong in the account at `key`, one after the other: the owner, the length, the magic."""
    owner, lamports, data = lab.state(key)
    other_magic = data[:magic] + bytes([data[magic] ^ 1]) + data[magic + 1:]
    for state in ((STRANGER, lamports, data), (owner, lamports, data + b"\0"), (owner, lamports, data[:-1]),
                  (owner, lamports, b""), (owner, lamports, other_magic)):
        lab.put(key, state)
        yield len(state[2])
    lab.put(key, (owner, lamports, data))


# 1000 to 1003: the call and its accounts


def all_instructions() -> list[tuple[Lab, Instruction]]:
    """One good instruction of each op but `quote`, and the bank in which it is good. There a new mint of ann waits for its
    launch, and eve is named for the coin."""
    b, fresh = Bench(), World(config=False)
    w, pad, ann, mint = b.w, b.w.pad, b.ann.id, b.w.pad.mint_of(b.ann.id, bytes(32))
    b.lab.accepted([pad.new_mint(ann, bytes(32)), pad.offer(ann, b.at.coin, b.eve.id)])
    others = [pad.set_config(w.admin.pubkey(), w.treasury, w.terms), pad.new_mint(ann, b"\1" * 32), pad.launch(ann, mint),
              pad.open(b.eve.id, b.mint), b.buy(USD), b.sell(10**12), pad.tend(b.mint), pad.open_portfolio(ann),
              pad.claim_creator(ann, b.mint, b.ann.usdc), pad.claim_protocol(b.mint, w.treasury),
              pad.offer(ann, b.at.coin, b.bob.id), pad.accept(b.eve.id, b.at.coin)]
    return [(Lab(fresh), fresh.pad.init_config(fresh.admin.pubkey(), fresh.treasury)), *((b.lab, ix) for ix in others)]


def test_1000_call():
    """No data, an unknown op with the accounts and the data of a good instruction, and a `back` of `tend` that is not 0 or 1.
    Lengths and numbers of accounts: test_accounts.py."""
    for lab, ix in all_instructions():
        lab.refused(with_data(ix, b""), Err.CALL)
        for op in range(14, 256):
            lab.refused(with_data(ix, bytes([op]) + bytes(ix.data)[1:]), Err.CALL)
    b = Bench()
    tend = b.w.pad.tend(b.mint)
    for back in range(256):
        ix = with_data(tend, bytes([Op.TEND, back]))
        b.lab.accepted(ix) if back < 2 else b.lab.refused(ix, Err.CALL)


def test_1001_config():
    b = Bench()
    w, lab, pad, admin, config = b.w, b.lab, b.w.pad, b.w.admin.pubkey(), b.w.pad.config
    salt = bytes(32)
    lab.accepted(pad.new_mint(b.ann.id, salt))
    readers = {1: pad.set_config(admin, w.treasury, w.terms), 2: pad.launch(b.ann.id, pad.mint_of(b.ann.id, salt)),
               3: pad.open(b.eve.id, b.mint), 4: pad.claim_protocol(b.mint, w.treasury), 5: pad.offer(admin, config, b.eve.id)}
    for ix in readers.values():
        lab.accepted(ix)
        lab.undo()
    for size in spoiled(lab, config, 0):
        for ix in readers.values():
            # offer and accept tell a config from a coin by its 512 bytes
            lab.refused(ix, Err.COIN if ix is readers[5] and size != 512 else Err.CONFIG)
    blank = w.new_key().pubkey()  # what anybody can make with System's CreateAccount
    lab.put(blank, (w.pad_id, 10**9, bytes(512)))
    for ix, place in (readers[1], 1), (readers[2], 1), (readers[3], 2), (readers[4], 0), (readers[5], 1):
        lab.refused(swap(ix, place, blank), Err.CONFIG)
        if ix.accounts[place].is_writable:
            lab.refused(swap(ix, place, writes=False), Err.CONFIG)


def test_1002_coin():
    b = Bench()
    w, lab, pad = b.w, b.lab, b.w.pad
    lab.accepted(pad.offer(b.ann.id, b.at.coin, b.eve.id))
    readers = [(pad.open(b.eve.id, b.mint), 1), (b.buy(USD), 1), (b.sell(10**12), 1), (pad.tend(b.mint), 0),
               (pad.claim_creator(b.ann.id, b.mint, b.ann.usdc), 1), (pad.claim_protocol(b.mint, w.treasury), 1),
               (pad.offer(b.ann.id, b.at.coin, b.bob.id), 1), (pad.accept(b.eve.id, b.at.coin), 1)]
    for ix, _ in readers:
        lab.accepted(ix)
        lab.undo()
    quote = Instruction(w.pad_id, request(b, True, 1_000), [_w(b.at.coin), _r(b.at.maker), _r(INSTRUCTIONS_SYSVAR)])
    lab.refused(quote, Err.CALLER)  # nobody may call it, but the coin is checked first
    readers.append((quote, 0))
    for _ in spoiled(lab, b.at.coin, 144):
        for ix, _ in readers:
            lab.refused(ix, Err.COIN)
    blank = w.new_key().pubkey()
    lab.put(blank, (w.pad_id, 10**9, bytes(704)))
    for ix, place in readers:
        lab.refused(swap(ix, place, blank), Err.COIN)
        lab.refused(swap(ix, place, writes=False), Err.COIN)


def test_1003_key():
    """A key that is not the stored one, and the quote mint and the treasury that a config may have."""
    b = Bench()
    w, lab, pad, at, admin = b.w, b.lab, b.w.pad, b.at, b.w.admin.pubkey()
    lab.accepted(pad.new_mint(b.ann.id, bytes(32)))
    other = w.new_key().pubkey()
    for ix, places in ((pad.launch(b.ann.id, pad.mint_of(b.ann.id, bytes(32))), [6]), (pad.open(b.eve.id, b.mint), [3]),
                       (b.buy(USD), [4, 5]), (b.sell(10**12), [4, 5]), (pad.tend(b.mint), [1, 2, 4]),
                       (pad.claim_creator(b.ann.id, b.mint, b.ann.usdc), [2]), (pad.claim_protocol(b.mint, w.treasury), [2, 3])):
        for place in places:
            right = ix.accounts[place].pubkey
            for key in other, lab.twin(right), *lab.near(right):
                lab.refused(swap(ix, place, key), Err.KEY)

    good = w.token_account(w.usdc_mint, other, 0)
    _, lamports, data = lab.state(good)
    set_config, fresh = pad.set_config(admin, good, w.terms), World(config=False)
    lab.accepted(set_config)
    init, first = fresh.pad.init_config(fresh.admin.pubkey(), fresh.treasury), Lab(fresh)
    of_token = {
        "another mint": data[:31] + bytes([data[31] ^ 1]) + data[32:], "not initialised": data[:108] + b"\0" + data[109:],
        "frozen": data[:108] + b"\2" + data[109:], "too long": data + b"\0", "too short": data[:-1], "closed": b"",
        "a mint": lab.state(w.usdc_mint)[2]}
    for owner, raw in *((TOKEN_PROGRAM, raw) for raw in of_token.values()), (TOKEN_2022, data), (STRANGER, data):
        lab.put(good, (owner, lamports, raw))
        lab.refused(set_config, Err.KEY)
        first.put(fresh.treasury, (owner, lamports, raw if raw != data else first.state(fresh.treasury)[2]))
        first.refused(init, Err.KEY)

    fresh.token_account(fresh.usdc_mint, fresh.admin.pubkey(), 0, fresh.treasury)
    _, lamports, data = first.state(fresh.usdc_mint)
    five, seven, not_initialised = data[:44] + b"\5" + data[45:], data[:44] + b"\7" + data[45:], data[:45] + b"\0" + data[46:]
    for owner, raw in ((TOKEN_PROGRAM, five), (TOKEN_PROGRAM, seven), (TOKEN_PROGRAM, not_initialised),
                       (TOKEN_PROGRAM, data + b"\0"), (TOKEN_PROGRAM, b""), (TOKEN_2022, data), (STRANGER, data)):
        first.put(fresh.usdc_mint, (owner, lamports, raw))
        first.refused(init, Err.KEY)
    first.put(fresh.usdc_mint, (TOKEN_PROGRAM, lamports, data))
    first.accepted(init)


# 1004 to 1007: roles and claims


def test_1004_init():
    """Only the admin key of the build makes the config."""
    w = World(config=False)
    eve, lab = w.user(0), Lab(w)
    for who in eve.id, *lab.near(w.admin.pubkey()):
        lab.refused(w.pad.init_config(who, w.treasury), Err.ADMIN)
    lab.accepted(w.pad.init_config(w.admin.pubkey(), w.treasury))


def test_1004_1006_admin():
    """The role of the config: who may set, offer and accept, in front of a change, during it and after it."""
    b = Bench()
    w, lab, pad = b.w, b.lab, b.w.pad
    old, new, other, config = w.admin.pubkey(), b.bob.id, b.eve.id, w.pad.config

    def may_set(key: Pubkey) -> None:
        for who in old, new, other, b.ann.id, *lab.near(key):
            for ix in pad.set_config(who, w.treasury, w.terms), pad.offer(who, config, NOBODY):
                lab.accepted(ix) if who == key else lab.refused(ix, Err.ADMIN)

    def nobody_accepts(*keys: Pubkey) -> None:
        for who in keys:
            lab.refused(pad.accept(who, config), Err.PENDING)

    may_set(old)
    nobody_accepts(old, new, other)
    lab.accepted(pad.offer(old, config, other))
    lab.accepted(pad.offer(old, config, new))  # the second offer replaces the first
    nobody_accepts(old, other, *lab.near(new))
    assert w.config().admin == old and w.config().pending_admin == new
    for ix in pad.set_config(new, w.treasury, w.terms), pad.offer(new, config, other):  # not yet
        lab.refused(ix, Err.ADMIN)
    changes = lab.accepted(pad.accept(new, config))
    before, after = changes.pop(config)
    assert not changes and after[2] == before[2][:16] + bytes(new) + bytes(32) + before[2][80:]
    nobody_accepts(old, new, other)
    may_set(new)
    lab.accepted(pad.offer(new, config, old))
    lab.accepted(pad.offer(new, config, NOBODY))  # taken back
    nobody_accepts(old, new, other)
    lab.refused(pad.offer(new, b.at.coin, new), Err.CREATOR)  # the admin has no role in a coin


def test_1005_1006_creator():
    """The role of a coin."""
    b = Bench()
    w, lab, pad = b.w, b.lab, b.w.pad
    old, new, other, coin = b.ann, b.bob, b.eve, b.at.coin

    def may_claim(user) -> None:
        for who in old, new, other:
            for ix in pad.claim_creator(who.id, b.mint, who.usdc), pad.offer(who.id, coin, NOBODY):
                if who is user:
                    lab.accepted(ix)
                    lab.undo()
                else:
                    lab.refused(ix, Err.CREATOR)
        for who in lab.near(user.id):
            lab.refused(pad.claim_creator(who, b.mint, user.usdc), Err.CREATOR)

    may_claim(old)
    for who in old, new, other:
        lab.refused(pad.accept(who.id, coin), Err.PENDING)
    lab.accepted(pad.offer(old.id, coin, new.id))
    may_claim(old)
    for who in old, other:
        lab.refused(pad.accept(who.id, coin), Err.PENDING)
    changes = lab.accepted(pad.accept(new.id, coin))
    before, after = changes.pop(coin)
    assert not changes and after[2] == before[2][:192] + bytes(new.id) + bytes(32) + before[2][256:]
    lab.refused(pad.accept(new.id, coin), Err.PENDING)
    may_claim(new)
    lab.refused(pad.offer(old.id, w.pad.config, old.id), Err.ADMIN)  # a creator has no role in the config
    lab.refused(pad.offer(w.admin.pubkey(), coin, old.id), Err.CREATOR)


def test_1007_claims():
    """a = min(owed, vault -. 3/4 of the claim), and it must be above 0."""
    b = Bench()
    w, lab, pad, at = b.w, b.lab, b.w.pad, b.at
    kept = b.coin.claim * 3 // 4
    assert kept > 10**9
    for field, ix, to in (("creator_owed", pad.claim_creator(b.ann.id, b.mint, b.ann.usdc), b.ann.usdc),
                          ("protocol_owed", pad.claim_protocol(b.mint, w.treasury), w.treasury)):
        for owed in 0, 1, 2, 5 * USD:
            for vault in 0, *(kept + more for more in (-1, 0, 1, 2, 5 * USD - 1, 5 * USD, 5 * USD + 1, 10**9)):
                lab.edit(at.coin, Coin, **{field: owed})
                lab.set_tokens(at.usdc_vault, vault)
                a = min(owed, max(0, vault - kept))
                if a == 0:
                    lab.refused(ix, Err.NOTHING)
                    continue
                had, before = w.tokens(to), b.coin
                assert lab.accepted(ix).keys() == {at.coin, at.usdc_vault, to}
                assert w.tokens(to) == had + a and w.tokens(at.usdc_vault) == vault - a >= kept
                assert b.coin == replace(before, **{field: owed - a})
        lab.refused(ix, Err.NOTHING)  # all of it is paid


# 1008: the terms of a config


def broken(t: ConfigTerms) -> set[str]:
    """The rules of SPEC 6.2 that these terms break."""
    rules = {
        "sum": t.sale + t.lp + t.stock == SUPPLY, "sale": t.sale > 0, "lp": t.lp > 0, "stock": t.stock > 0,
        "least price": t.y0 > 0 and t.x0 * 10**10 // t.y0 >= 10**4,
        "sale below y0": t.sale < t.y0, "largest y0": t.y0 <= 10**16, "least x0": 10**6 <= t.x0, "largest x0": t.x0 <= 10**15,
        "least fee": 10 <= t.fee_bps, "largest fee": t.fee_bps <= 500, "spread": t.spread_bps <= 200,
        "shares of the fee": t.fee_vault_bps + t.fee_creator_bps <= 10**4,
        "least min_fee": 1 <= t.min_fee, "largest min_fee": t.min_fee <= 100_000,
        "shares of the spread": t.spread_creator_bps + t.spread_protocol_bps <= 10**4}
    if t.sale < t.y0:
        raised = t.x0 * t.sale // (t.y0 - t.sale)
        fits = raised * (t.y0 - t.sale) // (t.x0 + raised) if raised else 0
        rules |= {"least pool": 10**6 <= fits, "largest pool": fits <= t.lp}
    for i, (im, mm, liq, step, max_long, max_short) in enumerate(map(astuple, t.tiers)):
        five = 5 * step - (-12 * step * step // 10**4)
        rules |= {f"{i} least step": 1 <= step, f"{i} largest step": step <= 1_000, f"{i} mm below im": mm + step <= im,
                  f"{i} im": im <= 10**4, f"{i} five steps": five + liq - (-liq * five // 10**4) <= mm,
                  f"{i} one step": 64 * (step - (-(10**4 + step) * (im + 20) // 10**4)) <= 75 * im,
                  f"{i} least max_long": 1 <= max_long, f"{i} largest max_long": max_long <= 500,
                  f"{i} least max_short": 1 <= max_short, f"{i} largest max_short": max_short <= 500}
    return {rule for rule, holds in rules.items() if not holds}


def borders():
    """(rule, terms at its limit, terms one beyond it). Nothing else is wrong with the second."""
    t = ConfigTerms()
    yield "sum", t, replace(t, stock=t.stock + 1)
    yield "sum", t, replace(t, stock=t.stock - 1)
    yield "stock", replace(t, stock=1, lp=SUPPLY - t.sale - 1), replace(t, stock=0, lp=SUPPLY - t.sale)
    half = replace(t, x0=2 * 10**10, y0=10**16, sale=45 * 10**13, lp=50 * 10**13, stock=5 * 10**13)
    yield "largest y0", half, replace(half, y0=10**16 + 1)
    yield "sale below y0", replace(t, y0=t.sale + 10**6 + 1), replace(t, y0=t.sale)
    yield "least pool", replace(t, y0=t.sale + 10**6 + 1), replace(t, y0=t.sale + 10**6)
    raised = t.x0 * t.sale // (t.y0 - t.sale)
    fits = raised * (t.y0 - t.sale) // (t.x0 + raised)
    rest = SUPPLY - t.sale
    yield "largest pool", replace(t, lp=fits, stock=rest - fits), replace(t, lp=fits - 1, stock=rest - fits + 1)
    small = replace(t, x0=10**6, y0=9 * 10**11, sale=4 * 10**11, lp=SUPPLY - t.stock - 4 * 10**11)
    yield "least x0", small, replace(small, x0=10**6 - 1)
    cheap = replace(t, x0=-(-t.y0 // 10**6))
    yield "least price", cheap, replace(cheap, x0=cheap.x0 - 1)
    for rule, name, limit, beyond in (
            ("largest x0", "x0", 10**15, 10**15 + 1), ("least fee", "fee_bps", 10, 9),
            ("largest fee", "fee_bps", 500, 501), ("least min_fee", "min_fee", 1, 0),
            ("largest min_fee", "min_fee", 100_000, 100_001), ("spread", "spread_bps", 200, 201),
            ("shares of the fee", "fee_vault_bps", 7_000, 7_001), ("shares of the fee", "fee_creator_bps", 6_000, 6_001),
            ("shares of the spread", "spread_creator_bps", 8_000, 8_001),
            ("shares of the spread", "spread_protocol_bps", 8_000, 8_001)):
        yield rule, replace(t, **{name: limit}), replace(t, **{name: beyond})
    for rule, one, other in (("shares of the fee", "fee_vault_bps", "fee_creator_bps"),
                             ("shares of the spread", "spread_creator_bps", "spread_protocol_bps")):
        for all_of_it, nothing in (one, other), (other, one):
            yield rule, replace(t, **{all_of_it: 10_000, nothing: 0}), replace(t, **{all_of_it: 10_001, nothing: 0})

    def tier(i: int, *numbers: int) -> ConfigTerms:
        return replace(t, tiers=t.tiers[:i] + (Tier(*numbers),) + t.tiers[i + 1:])

    for i, (im, mm, liq, step, long, short) in enumerate(map(astuple, t.tiers)):
        most = long, short
        yield f"{i} least step", tier(i, im, mm, liq, 1, *most), tier(i, im, mm, liq, 0, *most)
        yield f"{i} one step", tier(i, 10_000, 9_000, 0, 848, *most), tier(i, 10_000, 9_000, 0, 849, *most)
        least = {400: 3_195, 300: 2_264, 200: 1_455}[step]
        yield f"{i} one step", tier(i, least, mm, liq, step, *most), tier(i, least - 1, mm, liq, step, *most)
        yield f"{i} mm below im", tier(i, 5_000 + step, 5_000, liq, step, *most), tier(i, 4_999 + step, 5_000, liq, step, *most)
        yield f"{i} im", tier(i, 10_000, mm, liq, step, *most), tier(i, 10_001, mm, liq, step, *most)
        five = 5 * step - (-12 * step * step // 10**4)
        least = five + liq - (-liq * five // 10**4)
        yield f"{i} five steps", tier(i, im, least, liq, step, *most), tier(i, im, least - 1, liq, step, *most)
        margins = im, mm, liq, step
        yield f"{i} least max_long", tier(i, *margins, 1, short), tier(i, *margins, 0, short)
        yield f"{i} largest max_long", tier(i, *margins, 500, short), tier(i, *margins, 501, short)
        yield f"{i} least max_short", tier(i, *margins, long, 1), tier(i, *margins, long, 0)
        yield f"{i} largest max_short", tier(i, *margins, long, 500), tier(i, *margins, long, 501)


def test_1008_terms():
    """Every rule at its limit and one beyond, in both instructions. With terms at a limit, launch, open, buy and tend work. The
    largest step of 1,000 has no border of its own, because an `im` of 10^4 carries only 848."""
    w, fresh = World(), World(config=False)
    lab, first, ann = Lab(w), Lab(fresh), w.user(10_000)
    count = 0
    for rule, good, bad in borders():
        assert broken(good) == set() and broken(bad) == {rule}, (rule, broken(good), broken(bad))
        lab.refused(w.pad.set_config(w.admin.pubkey(), w.treasury, bad), Err.PARAMS)
        first.refused(fresh.pad.init_config(fresh.admin.pubkey(), fresh.treasury, bad), Err.PARAMS)
        first.accepted(fresh.pad.init_config(fresh.admin.pubkey(), fresh.treasury, good))
        first.undo()
        lab.accepted(w.pad.set_config(w.admin.pubkey(), w.treasury, good))
        assert Config.terms(w.data(w.pad.config)) == good.encode()
        mint = w.launch(ann, int(rule[0]) if rule[0].isdigit() else 1)
        w.buy(ann, mint, USD)
        w.next()
        w.tend(mint)
        count += 1
    return f"{count} borders"


def test_1008_extremes():
    """Each of the 30 numbers alone as 0, one, 2^63 and 2^64 - 1: accepted only if no rule is broken. Then sums that wrap."""
    w = World()
    lab, good, taken = Lab(w), ConfigTerms().encode(), 0
    for i in range(30):
        for n in 0, 1, 2**63, MOST:
            raw = good[:8 * i] + n.to_bytes(8, "little") + good[8 * i + 8:]
            numbers = [int.from_bytes(raw[j:j + 8], "little") for j in range(0, 240, 8)]
            terms = ConfigTerms(*numbers[:12], tiers=tuple(Tier(*numbers[j:j + 6]) for j in (12, 18, 24)))
            ix = with_data(w.pad.set_config(w.admin.pubkey(), w.treasury, terms), bytes([Op.SET_CONFIG]) + raw)
            if broken(terms):
                lab.refused(ix, Err.PARAMS)
            else:
                lab.accepted(ix)
                taken += 1
    def set_config(t: ConfigTerms) -> Instruction:
        return w.pad.set_config(w.admin.pubkey(), w.treasury, t)

    # `sale + lp + stock` is 10^15 in 64 bits, but not without them
    t = ConfigTerms()
    for name, other in ("lp", "stock"), ("stock", "lp"):
        wrapped = replace(t, **{name: 2**64 - t.sale, other: SUPPLY})
        assert (wrapped.sale + wrapped.lp + wrapped.stock) % 2**64 == SUPPLY
        lab.refused(set_config(wrapped), Err.PARAMS)
    # SPEC 2: a result that does not fit in 64 bits fails the instruction, here `x0 + raise`, and `raise` alone
    t = replace(t, y0=t.sale + 10**6 + 1)
    largest = next(x0 for x0 in range(2**64 * (10**6 + 1) // t.sale, 0, -1) if x0 + x0 * t.sale // (10**6 + 1) < 2**64)
    lab.accepted(set_config(replace(t, x0=largest)))
    for x0 in largest + 1, 10**15:
        lab.refused(set_config(replace(t, x0=x0)), "ArithmeticOverflow")
    return f"{taken} of 120 accepted"


# 1009 to 1013: launching


def test_1009_mint():
    b = Bench()
    w, lab, pad, ann = b.w, b.lab, b.w.pad, b.ann.id
    good = dict(mint_authority=ann, supply=0, decimals=6, is_initialized=True, freeze_authority=None)

    def launch(owner: Pubkey = TOKEN_PROGRAM, cut: int = 82, creator: Pubkey = ann, given_up: int | None = None,
               **other) -> Instruction:
        """`given_up`: where the flag of an authority is that has been given up. Token leaves the old key behind it."""
        mint, data = w.new_key().pubkey(), bytearray(bytes(Mint(**good | other)) + bytes(100))
        if given_up is not None:
            data[given_up] = 0
        lab.put(mint, (owner, 10**9, bytes(data[:cut])))
        return pad.launch(creator, mint)

    lab.accepted(launch())
    lab.accepted(launch(freeze_authority=ann, given_up=46))
    for wrong in (dict(decimals=5), dict(decimals=7), dict(supply=1), dict(supply=SUPPLY), dict(supply=MOST),
                  dict(is_initialized=False), dict(mint_authority=None), dict(mint_authority=b.eve.id), dict(creator=b.eve.id),
                  dict(given_up=0), *(dict(creator=who) for who in lab.near(ann)),
                  dict(freeze_authority=ann), dict(freeze_authority=b.eve.id), dict(freeze_authority=NOBODY), dict(cut=81),
                  dict(cut=83), dict(cut=0), dict(owner=TOKEN_2022), dict(owner=TOKEN_2022, cut=182), dict(owner=STRANGER),
                  dict(owner=w.pad_id)):
        lab.refused(launch(**wrong), Err.MINT)
    lab.refused(pad.launch(ann, b.mint), Err.MINT)  # launched already
    lab.refused(pad.launch(ann, w.usdc_mint), Err.CALL)  # the quote mint would be there twice
    # made by the pad for ann, launched by eve
    lab.accepted(pad.new_mint(ann, bytes(32)))
    mint = pad.mint_of(ann, bytes(32))
    lab.refused(pad.launch(b.eve.id, mint), Err.MINT)
    lab.refused([pad.launch(ann, mint), pad.launch(ann, mint)], Err.MINT)
    lab.accepted(pad.launch(ann, mint))
    lab.refused(pad.launch(ann, mint), Err.MINT)


def test_1010_address():
    b = Bench()
    w, lab, pad = b.w, b.lab, b.w.pad
    ann, eve, salt = b.ann.id, b.eve.id, bytes(32)
    empty = w.new_key().pubkey()
    new_mint = pad.new_mint(ann, salt)
    for key in empty, *lab.near(new_mint.accounts[1].pubkey):
        lab.refused(swap(new_mint, 1, key), Err.ADDRESS)
    lab.refused(with_data(new_mint, bytes([Op.NEW_MINT]) + bytes(31) + b"\1"), Err.ADDRESS)
    lab.refused(swap(new_mint, 0, eve), Err.ADDRESS)
    lab.accepted(new_mint)
    lab.refused(new_mint, Err.ADDRESS)  # it exists

    mint = pad.mint_of(ann, salt)
    launch = pad.launch(ann, mint)
    for place in 3, 4, 5:
        for key in empty, launch.accounts[3 + (place - 2) % 3].pubkey, w.places(b.mint).coin, w.places(b.mint).usdc_vault:
            metas = [m.pubkey for m in launch.accounts]
            lab.refused(swap(launch, place, key), Err.CALL if key in metas else Err.ADDRESS)
    lab.accepted(launch)

    fresh = pad.open(eve, mint)
    for place in 4, 5, 6:
        lab.refused(swap(fresh, place, empty), Err.ADDRESS)
    lab.accepted(fresh)
    assert not lab.accepted(fresh)  # nothing is missing, nothing happens

    portfolio = pad.open_portfolio(ann)
    lab.refused(swap(portfolio, 1, empty), Err.ADDRESS)
    lab.refused(swap(portfolio, 1, pad.portfolio_of(b.bob.id)), Err.ADDRESS)
    lab.refused(swap(portfolio, 2, empty), Err.ADDRESS)
    lab.refused(swap(portfolio, 0, eve), Err.ADDRESS)
    lab.accepted(portfolio)
    lab.refused(portfolio, Err.ADDRESS)

    lab.refused(pad.init_config(w.admin.pubkey(), w.treasury), Err.ADDRESS)  # once
    late = World(config=False)
    first, init = Lab(late), late.pad.init_config(late.admin.pubkey(), late.treasury)
    for place in 1, 2:
        first.refused(swap(init, place, empty), Err.ADDRESS)
    first.refused([init, init], Err.ADDRESS)


def test_rent():
    """SPEC 5.1: a new account gets `(128 + size) * lamports_per_byte * threshold`. The threshold is 1 or 2, and the pad takes
    no more than 10^9 lamports for a byte."""
    b = Bench()
    vm, portfolio = b.lab.vm, b.w.pad.open_portfolio(b.ann.id)
    vm.airdrop(b.ann.id, 2_000 * SOL)
    for per_byte, threshold, right in ((3_480, 2.0, True), (6_960, 1.0, True), (696, 1.0, True), (10**9, 1.0, True),
                                       (10**9 + 1, 1.0, False), (3_480, 1.5, False), (3_480, 0.0, False)):
        vm.set_rent(Rent(per_byte, threshold, 0))
        if right:
            b.lab.accepted(portfolio)
            assert b.lab.state(portfolio.accounts[1].pubkey)[1] == int((128 + 904) * per_byte * threshold)
            b.lab.undo()
        else:
            b.lab.refused(portfolio, "UnsupportedSysvar")


def test_1011_tier():
    b = Bench()
    w, lab, pad = b.w, b.lab, b.w.pad
    lab.accepted(pad.new_mint(b.ann.id, bytes(32)))
    mint = pad.mint_of(b.ann.id, bytes(32))
    for tier in 3, 4, 128, 255:
        lab.refused(pad.launch(b.ann.id, mint, tier), Err.TIER)
    for tier in 0, 1, 2:
        lab.accepted(pad.launch(b.ann.id, mint, tier))
        coin = w.coin(mint)
        assert astuple(w.terms.tiers[tier]) == (coin.im, coin.mm, coin.liq, coin.step, coin.max_long, coin.max_short)
        lab.undo()


def test_1012_program():
    """Another program, or an account that is none, in the place of a program."""
    count = 0
    for lab, ix in all_instructions():
        lab.accepted(ix)
        lab.undo()
        for place in [i for i, m in enumerate(ix.accounts) if m.pubkey in (lab.w.core_id, TOKEN_PROGRAM, NOBODY)]:
            if ix.data[0] == Op.TEND and place == 8:
                continue  # Token is only for Core here, which refuses another one: test_accounts.py
            for key in STRANGER, TOKEN_2022, lab.w.pad_id, lab.payer.pubkey(), *lab.near(ix.accounts[place].pubkey):
                lab.refused(swap(ix, place, key), Err.PROGRAM)
                count += 1
    return f"{count} wrong programs"


def test_1013_signer():
    count = 0
    for lab, ix in all_instructions():
        for place, meta in enumerate(ix.accounts):
            if meta.is_signer:
                lab.refused(swap(ix, place, signs=False), Err.SIGNER)
                count += 1
    assert count == 11  # all but tend and claim_protocol
    b = Bench()
    b.lab.refused(swap(b.w.pad.offer(b.w.admin.pubkey(), b.w.pad.config, b.eve.id), 0, signs=False), Err.SIGNER)


# 1020 to 1022: spot trades


def fee_on(coin: Coin, amount: int) -> int:
    return max(amount * coin.fee_bps // 10**4, coin.min_fee)


def test_1020_1021_buy():
    b = Bench()
    lab, w = b.lab, b.w
    lab.refused(b.buy(0), Err.SMALL)
    for amount in 1, 2, 10_000, 1_000_000, 1_000_001, 123_456_789:
        coin = b.coin
        out = coin.y * amount // (coin.x + amount)
        had, paid = w.tokens(b.eve.coins[b.mint]), w.tokens(b.eve.usdc)
        for least in out + 1, MOST:
            lab.refused(b.buy(amount, least), Err.SLIPPAGE)
        lab.accepted(b.buy(amount, out))
        assert w.tokens(b.eve.coins[b.mint]) == had + out and w.tokens(b.eve.usdc) == paid - amount - fee_on(coin, amount)
    # a pool whose coins cost more than two units of money each: the smallest buys bring nothing
    start = lab.bank()
    lab.edit(b.at.coin, Coin, status=2, x=2 * 10**12, y=10**12, x0=0, y_end=0, lp=0)
    for amount in 1, 2:
        lab.refused(b.buy(amount), Err.SMALL)
    lab.accepted(b.buy(3, 1))
    lab.restore(start)
    # the last buy of the sale: `least` is compared with the coins that are left
    coin = b.coin
    left = coin.y - coin.y_end
    lab.refused(b.buy(12_000 * USD, left + 1), Err.SLIPPAGE)
    lab.accepted(b.buy(12_000 * USD, left))
    assert b.coin.status == 2


def test_1020_1021_sell():
    b = Bench()
    lab, w, coin = b.lab, b.w, b.coin
    lab.refused(b.sell(0), Err.SMALL)

    def gross(amount: int) -> int:
        return coin.x * amount // (coin.y + amount)

    least = next(n for n in range(coin.min_fee * coin.y // coin.x, 2**63) if gross(n) == coin.min_fee + 1)
    assert gross(least - 1) == coin.min_fee
    lab.refused(b.sell(least - 1), Err.SMALL)
    lab.refused(b.sell(least, 2), Err.SLIPPAGE)
    had = w.tokens(b.eve.usdc)
    lab.accepted(b.sell(least, 1))
    assert w.tokens(b.eve.usdc) == had + 1
    lab.undo()
    for amount in least, 10**12, w.tokens(b.eve.coins[b.mint]):
        paid = gross(amount) - fee_on(coin, gross(amount))
        for limit in paid + 1, MOST:
            lab.refused(b.sell(amount, limit), Err.SLIPPAGE)
        lab.accepted(b.sell(amount, paid))
        lab.undo()


def test_1020_1021_extra():
    """A sale that crashes the price while users are net long pays what the longs may cost the vault, but for 10 bps of x."""
    b = Bench()
    lab, w = b.lab, b.w
    w.deposit(b.bob, 1_000 * USD)
    lab.accepted([w.pad.tend(b.mint), w.trade_ix(b.bob, b.mint, True, MOST)])
    b.follow()
    coin, free = b.coin, b.coin.x * 10 // 10**4
    assert coin.net_long > 0 and coin.mark == w.market(b.mint).markPrice

    def cost(amount: int) -> tuple[int, int, int]:
        """gross, fee, extra"""
        gross = coin.x * amount // (coin.y + amount)
        after = (coin.x - gross) * 10**10 // (coin.y + amount)
        return gross, fee_on(coin, gross), max(0, -(-coin.net_long * max(0, coin.mark - after) // 10**6) - free)

    have = w.tokens(b.ann.coins[b.mint])
    lab.accepted(w.pad.tend(b.mint, 1))  # the money for the largest sale
    sizes = [n for n in (have * k // 40 for k in range(1, 41)) if cost(n)[2]][:12]
    assert sizes and cost(have // 40)[2] == 0
    for amount in have // 40, *sizes:
        gross, fee, extra = cost(amount)
        paid = gross - fee - extra
        sale = [w.pad.sell(b.ann.id, b.mint, b.ann.usdc, b.ann.coins[b.mint], amount, least) for least in (paid + 1, paid)]
        lab.refused(sale[0], Err.SLIPPAGE)
        had = w.tokens(b.ann.usdc)
        lab.before = lab.bank()
        reply = lab.send(sale[1])
        assert reply.error is None and w.tokens(b.ann.usdc) == had + paid
        assert [e[1] for e in reply.events if e[0] == Event.EXTRA] == [extra] * (extra > 0)
        assert (b.coin.creator_owed + b.coin.protocol_owed) - (coin.creator_owed + coin.protocol_owed) <= fee
        lab.undo()
    # the same sale in parts, with `tend` between them until the mark has followed, costs nothing extra
    for _ in range(8):
        gross, fee, extra = cost(have // 40)
        assert extra == 0
        lab.accepted(w.pad.sell(b.ann.id, b.mint, b.ann.usdc, b.ann.coins[b.mint], have // 40, gross - fee))
        lab.accepted(w.refresh_ix(b.bob))
        b.follow()
        lab.accepted(w.pad.tend(b.mint, 1))
        coin, free = b.coin, b.coin.x * 10 // 10**4

    # 1020 also if the fee and the extra are more than the coins bring: the mark is far above the curve
    b = Bench()
    lab, w = b.lab, b.w
    w.deposit(b.bob, 1_000 * USD)
    lab.accepted([w.pad.tend(b.mint), w.trade_ix(b.bob, b.mint, True, MOST)])
    coin, amount = b.coin, 10**13
    gross = coin.x * amount // (coin.y + amount)
    after = (coin.x - gross) * 10**10 // (coin.y + amount)
    before, free = coin.x * 10**10 // coin.y, coin.x * 10 // 10**4

    def extra_at(mark: int) -> int:
        def exposure(price: int) -> int:
            return -(-coin.net_long * max(0, mark - price) // 10**6)
        return max(0, exposure(after) - max(exposure(before), free))

    many = coin.net_long * 1_000  # a coin account that knows a thousand times the longs
    lab.edit(b.at.coin, Coin, net_long=many)
    coin = b.coin
    low, high = after, before * 2
    assert gross - fee_on(coin, gross) - extra_at(high) <= 0 < gross - fee_on(coin, gross) - extra_at(low)
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (middle, high) if gross - fee_on(coin, gross) > extra_at(middle) else (low, middle)
    for mark in high, high + 1, high * 2:
        lab.edit(b.at.coin, Coin, mark=mark)
        assert gross <= fee_on(coin, gross) + extra_at(mark)
        lab.refused(b.sell(amount), Err.SMALL)
    lab.edit(b.at.coin, Coin, mark=low)
    lab.accepted(b.sell(amount, gross - fee_on(coin, gross) - extra_at(low)))


def test_1022_cash():
    """The vault has exactly the price of the sale, or one unit less. Then the same in a real story: money is in Core, and
    `tend` with back = 1 brings it back."""
    b = Bench()
    w, lab, coin, amount = b.w, b.lab, b.coin, 10**13
    gross = coin.x * amount // (coin.y + amount)
    paid, vault = gross - fee_on(coin, gross), w.tokens(b.at.usdc_vault)
    for there in 0, 1, paid - 1:
        lab.set_tokens(b.at.usdc_vault, there)
        lab.refused(b.sell(amount), Err.CASH)
    lab.set_tokens(b.at.usdc_vault, paid)
    lab.accepted(b.sell(amount))
    assert w.tokens(b.at.usdc_vault) == 0
    lab.undo()
    lab.set_tokens(b.at.usdc_vault, vault)

    w = World()
    ann = w.user(5_000)
    mint, lab = w.launch(ann), Lab(w)
    w.buy(ann, mint, 2_000 * USD)
    w.next()
    w.tend(mint)
    everything = w.tokens(ann.coins[mint])
    out = w.maker(mint).money + w.market(mint).money
    w.sell(ann, mint, everything, fails=Err.CASH)
    w.tend(mint, back=1)
    w.sell(ann, mint, everything)
    return f"{out / USD:.2f} dollars were in Core"


def test_1022_last_sale():
    """SPEC 8: 1022 in a total exit lasts until `tend` brings the money back. Here one user buys, and the market's buffer is filled. Then
    the same after a long has come and gone."""
    stuck = []
    for amount in 5, 10, 20, 50, 74, 75, 100:
        w = World()
        bob = w.user(1_000)
        mint = w.launch(bob)
        w.buy(bob, mint, amount * USD)
        w.next()
        w.tend(mint)
        assert w.market(mint).bankruptcyBuffer > 0
        w.tend(mint, back=1)
        if amount > 5:  # after 5 dollars the vault cannot take a position yet
            w.deposit(bob, 100 * USD)
            w.send([w.pad.tend(mint), w.trade_ix(bob, mint, True, MOST)], [bob.key])
            assert w.position(bob, mint) > 0
            w.next()
            w.tend(mint)
            w.close(bob, mint)
            w.tend(mint, back=1)
        coin, have = w.coin(mint), w.tokens(bob.coins[mint])
        gross = coin.x * have // (coin.y + have)
        paid = gross - fee_on(coin, gross)
        missing = paid - w.tokens(w.places(mint).usdc_vault)
        w.sell(bob, mint, have, fails=Err.CASH if missing > 0 else None)
        if missing > 0:
            stuck.append(f"{missing / USD:.2f} of {paid / USD:.2f} dollars")
    assert not stuck, "missing for the last sale: " + ", ".join(stuck)


def test_huge_amounts():
    """Sums that do not fit into 64 bits fail, and the largest that fit do no harm."""
    b = Bench()
    lab, coin = b.lab, b.coin
    lab.refused(b.buy(MOST), "ArithmeticOverflow")
    lab.refused(b.buy(MOST - coin.x + 1), "ArithmeticOverflow")
    lab.accepted(b.buy(MOST - coin.x))  # takes the coins that are left, and only what they cost
    assert b.coin.status == 2
    lab.refused(b.buy(MOST - b.coin.x), "ArithmeticOverflow")  # the amount and its fee
    lab.refused(b.buy(2**63), 1)  # Token: not enough money
    lab.undo()
    lab.refused(b.sell(MOST), "ArithmeticOverflow")
    lab.refused(b.sell(MOST - b.coin.y + 1), "ArithmeticOverflow")
    lab.refused(b.sell(MOST - b.coin.y), Err.CASH)
    lab.refused(b.sell(b.w.tokens(b.eve.coins[b.mint]) + 1), 1)  # Token: not enough coins
    for buys in True, False:
        lab.accepted([b.w.pad.tend(b.mint), b.order(buys, MOST)])  # only what the limit allows
        assert b.w.position(b.eve, b.mint) in (b.coin.longs, -b.coin.shorts)
        lab.undo()


# 1030 to 1035: the matcher


def request(b: Bench, buys: bool, quantity: int, count: int | None = None, **other) -> bytes:
    """What Core sends to the matcher for this order. `other`: fields of the line that a lying Core would change."""
    coin, market = b.coin, b.w.market(b.mint)
    side = Side.SHORT if coin.net_long else Side.LONG if coin.net_short else Side.FLAT
    ask = Ask(buys, False, side, coin.market_id, quantity, market.markPrice, coin.im - coin.mm, coin.net_long + coin.net_short)
    data = encode_request(coin.request + 1, [ask._replace(**other)])
    return data if count is None else data[:1] + bytes([count]) + data[2:]


class LyingCore:
    """The program at Core's address is the attacker's. It gets an instruction with the shape of op 23 and calls `quote`
    with any request. No attacker can do that on a real chain. Here it shows what each check of `quote` is worth alone."""

    def __init__(self, b: Bench):
        self.b, self.start = b, b.lab.bank()

    def ix(self, data: bytes, orders: bytes, markets: int = 1, op: int = 23, maker: Pubkey | None = None,
           coin: Pubkey | None = None, sysvar: Pubkey = INSTRUCTIONS_SYSVAR, given: Pubkey | None = None,
           program: Pubkey | None = None) -> Instruction:
        """`maker` and `coin` stand in the outer instruction at places 3 and 5, `given` is the maker that `quote` gets, and
        `program` is another address than Core's for the same program."""
        b, at = self.b, self.b.at
        named, context = maker or at.maker, coin or at.coin
        quote = Instruction(b.w.pad_id, data, [_w(at.coin), _r(given or at.maker), _r(sysvar)])
        metas = [_r(b.lab.script), _w(b.w.pad.portfolio_of(b.eve.id)), _s(b.eve.id), _w(named), _r(b.w.pad_id), _w(context),
                 _r(INSTRUCTIONS_SYSVAR), *[_w(at.market)] * markets]
        extra = {m.pubkey: m for m in quote.accounts if m.pubkey not in [n.pubkey for n in metas]}
        if extra:  # they take the place of the taker, which `quote` does not look at
            metas[1] = list(extra.values())[0]
        return b.lab.play(program or b.w.core_id, metas, bytes([op]) + orders, [quote])


def one_order(buys: bool, quantity: int, reduce: int = 0) -> bytes:
    return pack("<BBQQ", reduce, buys, quantity, 10**12 if buys else 1)


def test_1030_1035_lying_core():
    b = Bench()
    lab, at, w = b.lab, b.at, b.w
    lab.accepted([w.pad.tend(b.mint), b.order(True, 100_000)])  # so that the vault has a position
    answers = {}
    for buys, reduce in (True, 0), (False, 0), (False, 1):  # first what the real Core gets
        lab.accepted(b.order(buys, 50_000, bool(reduce)))
        answers[buys, reduce] = w.data(at.coin)
        lab.undo()
    core, good = LyingCore(b), request(b, True, 50_000)
    row = one_order(True, 50_000)
    for (buys, reduce), answer in answers.items():
        assert lab.accepted(core.ix(request(b, buys, 50_000), one_order(buys, 50_000, reduce))).keys() == {at.coin}
        assert w.data(at.coin) == answer, "the real Core gets another answer"
        lab.undo()

    # 1030. The real Core sends one line or another length, and a wrong length is 1000 (SPEC 6)
    for count in 0, 2, 255:
        lab.refused(core.ix(request(b, True, 50_000, count=count), row), Err.REQUEST)
    for data in good[:-1], good + b"\0", good[:16], good + good[16:]:
        lab.refused(core.ix(data, row), Err.CALL)

    # 1031: the running instruction is no op 23 for this coin with its maker and 1 to 16 markets
    other = w.new_key().pubkey()
    empty = one_order(True, 0)
    for markets in 1, 2, 16:
        lab.accepted(core.ix(good, empty * (markets - 1) + row, markets))
        lab.undo()
    for orders, wrong in ((row * 17, dict(markets=17)), (b"", dict(markets=0)), (row, dict(markets=2)), (row * 2, {}),
                          (row + b"\0", {}), (row[:-1], {}), (row, dict(op=22)), (row, dict(op=11)), (empty, {}),
                          (empty * 16, dict(markets=16)), (row, dict(sysvar=other)),
                          *((row, dict(program=key)) for key in (STRANGER, *lab.near(w.core_id))),
                          *((row, dict(maker=key)) for key in (other, *lab.near(at.maker))),
                          *((row, dict(coin=key)) for key in (other, *lab.near(at.coin)))):
        lab.refused(core.ix(good, orders, **wrong), Err.CALLER)

    # 1032: the maker is not the coin's, or not Core's, or it is about another market
    for market_id in 0, b.coin.market_id - 1, b.coin.market_id + 1, MOST:
        lab.refused(core.ix(request(b, True, 50_000, marketId=market_id), row), Err.MARKET)
    twin = lab.twin(at.maker)
    lab.refused(core.ix(good, row, maker=twin, given=twin), Err.MARKET)
    state = lab.state(at.maker)
    lab.put(at.maker, (STRANGER, *state[1:]))
    lab.refused(core.ix(good, row), Err.MARKET)
    lab.put(at.maker, state)

    # 1033 and 1034
    lab.refused(core.ix(request(b, True, 50_000, oldPrice=True), row), Err.PRICE)
    held = b.coin.net_long
    assert held == 100_000
    for lie in (dict(makerContracts=held - 1), dict(makerContracts=held + 1), dict(makerContracts=0), dict(makerSide=Side.LONG),
                dict(makerSide=Side.FLAT), dict(makerSide=Side.FLAT, makerContracts=0)):
        lab.refused(core.ix(request(b, True, 50_000, **lie), row), Err.STALE)

    # 1035: no quantity, or a price that would be 0
    lab.refused(core.ix(request(b, True, 0), row), Err.LIMIT)
    sale = one_order(False, 50_000)
    lab.refused(core.ix(request(b, False, 50_000, mark=1), sale), Err.LIMIT)  # floor(1 * 0.995) = 0
    lab.accepted(core.ix(request(b, False, 50_000, mark=2), sale))


def test_1031_caller():
    """`quote` moves the curve. Nobody but Core's op 23, called by the transaction itself, gets one."""
    b = Bench()
    w, lab, at = b.w, b.lab, b.at
    quote = Instruction(w.pad_id, request(b, True, 1_000), [_w(at.coin), _r(at.maker), _r(INSTRUCTIONS_SYSVAR)])
    trade = b.order(True, 1_000)
    lab.accepted(trade)
    lab.undo()
    lab.refused(quote, Err.CALLER)
    lab.refused([trade, quote], Err.CALLER)  # the op 23 beside it does not help
    lab.refused([quote, trade], Err.CALLER)
    lab.refused(lab.relay([quote]), Err.CALLER)
    lab.refused(lab.relay([trade]), Err.CALLER)  # the real op 23, but called by another program
    lab.refused(swap(quote, 2, lab.twin(at.coin)), Err.CALLER)
    lab.refused(swap(quote, 2, w.new_key().pubkey()), Err.CALLER)
    # two orders or none in one op 23: the request has another length
    ann = w.launch(b.ann)
    w.next()
    w.tend(ann)
    markets, order = [at.market, w.places(ann).market], Order(True, 1_000, 10**12)
    both = w.core.trade_with_matcher(w.pad.portfolio_of(b.eve.id), b.eve.id, at.maker, w.pad_id, at.coin, markets,
                                     dict.fromkeys(markets, order))
    lab.refused(both, Err.CALL)
    lab.refused(b.order(True, 0), Err.CALL)


def test_1032_market():
    """A dex of the attacker, where he makes a maker whose matcher account is our coin. Then our coin with the market of
    another one."""
    b = Bench()
    w, lab, at, order = b.w, b.lab, b.at, Order(True, 1_000, 10**12)
    own = lab.own_dex(b.eve, at.coin)
    lab.refused(own.core.trade_with_matcher(own.taker, b.eve.id, own.maker, w.pad_id, at.coin, [own.market],
                                            {own.market: order}), Err.MARKET)

    other = w.launch(b.ann)
    w.next()
    w.tend(other)
    w.tend(b.mint)
    markets = [at.market, w.places(other).market]
    lab.refused(w.core.trade_with_matcher(w.pad.portfolio_of(b.eve.id), b.eve.id, at.maker, w.pad_id, at.coin, markets,
                                          {markets[1]: order}), Err.MARKET)


def test_1033_price():
    """No price yet, a price of 1,512,000 slots, one slot more, and a market that ends."""
    b = Bench()
    w, lab = b.w, b.lab
    mint = w.launch(b.ann)
    w.buy(b.ann, mint, 1_000 * USD)
    w.next()
    fresh = w.trade_ix(b.eve, mint, True, 1_000)
    lab.refused(fresh, Err.PRICE)
    lab.accepted([w.pad.tend(mint), fresh])
    lab.undo()
    w.tend(b.mint)
    w.next(1_512_000)
    lab.accepted(b.order(True, 1_000))
    lab.undo()
    w.next()
    lab.refused(b.order(True, 1_000), Err.PRICE)
    lab.accepted([w.pad.tend(b.mint), b.order(True, 1_000)])
    lab.undo()
    lab.accepted(w.core.start_wind_down(b.at.market))
    lab.refused([w.pad.tend(b.mint), b.order(True, 1_000)], Err.PRICE)


def ruin(b: Bench, coins: int) -> None:
    """Bob goes long with three times his money, the price falls until he is broke, and Core closes his position (op 12)."""
    w = b.w
    w.deposit(b.bob, coins * COIN * b.price // 10**10 * 45 // 100)
    w.long(b.bob, b.mint, coins)
    w.sell(b.ann, b.mint, w.tokens(b.ann.coins[b.mint]) * 9 // 10)
    while w.equity(b.bob) >= 0:
        w.next(2)
        collect(w, b.mint)  # the price does not fall while the vault's gains are not paid
        w.tend(b.mint)
    b.lab.refused(w.refresh_ix(b.bob), 107)
    b.lab.accepted(w.core.liquidate(w.pad.portfolio_of(b.bob.id), [b.at.market]))
    assert w.portfolio(b.bob).positions == ()


def test_1034_stale():
    """The vault's position is not the one that the coin account knows: by one unit, and after Core has closed a broke long."""
    b = Bench()
    w, lab = b.w, b.lab
    lab.accepted([w.pad.tend(b.mint), b.order(True, 1_000)])
    for wrong in -1, 1:
        lab.edit(b.at.coin, Coin, net_long=1_000 + wrong)
        lab.refused(b.order(True, 1_000), Err.STALE)
    lab.edit(b.at.coin, Coin, net_long=1_000)
    lab.accepted(b.order(True, 1_000))

    b = Bench()
    w, lab = b.w, b.lab
    w.long(b.eve, b.mint, 2_000_000)
    ruin(b, 3_000_000)
    assert b.coin.net_long == 500_000_000
    lab.refused(b.order(True, 1_000), "InvalidAccountData")  # Core wants the vault's portfolio settled, and anybody may do that
    lab.accepted(w.core.refresh(b.at.maker, [b.at.market]))
    lab.refused(b.order(True, 1_000), Err.STALE)
    lab.accepted([w.pad.tend(b.mint), b.order(True, 1_000)])
    assert b.coin.net_long == 200_001_000


def test_1034_dead_leg():
    """The only long was broke. The vault has sold its coins and has no contract any more, only a place with units: `tend` clears
    it (Core op 13), and the next trade works."""
    b = Bench()
    w, lab = b.w, b.lab
    ruin(b, 5_000_000)
    lab.accepted(w.pad.tend(b.mint))
    leg = w.maker(b.mint).in_market(b.at.market)
    assert b.coin.net_long == b.coin.longs == w.market(b.mint).oiLong == 0
    after_tend = lab.send(w.pad.tend(b.mint), b.order(True, 1_000)).error
    assert after_tend is None, f"{after_tend} behind a tend: the vault has side {leg.side}, {leg.rawBasis:,} units, no contract"


def test_1035_limit():
    """The limit of a side, one unit of room, and that an order that only reduces has no limit."""
    b = Bench()
    w, lab = b.w, b.lab
    notes = []

    def limit(buys: bool) -> int:
        """SPEC 7: the most contracts of all users on this side."""
        c, money = b.coin, w.maker(b.mint).money
        means = min(money * 10**4 // (c.im + 20), 10**13) * 10**6 // w.market(b.mint).markPrice if money >= 100_000 else 0
        if means < (c.shorts if buys else c.longs):
            means = 0
        base = c.y - c.y_end + c.lp
        if buys:
            return min(base * c.max_long // 10**8, means)
        return min(base * c.max_short // 10**8, means, max(0, c.stock - c.longs * 10**4) // 20_000 + c.shorts // 2)

    for buys, field in (True, "longs"), (False, "shorts"):
        lab.accepted(w.pad.tend(b.mint))
        orders = 0
        # one order is not always enough: a short puts coins on the curve, which leaves a little room for more
        while (q := limit(buys) - getattr(b.coin, field)) > 0:
            lab.accepted(b.order(buys, MOST))
            assert b.coin.answer_quantity == q
            orders += 1
        for quantity in 1, MOST:
            lab.refused(b.order(buys, quantity), Err.LIMIT)
        full = lab.bank()
        for room in 0, 1, 2:
            lab.edit(b.at.coin, Coin, **{field: limit(buys) - room})
            if room == 0:
                lab.refused(b.order(buys, MOST), Err.LIMIT)
            else:
                lab.accepted(b.order(buys, MOST))
                assert b.coin.answer_quantity == room
        lab.restore(full)
        filled = abs(w.position(b.eve, b.mint))
        lab.accepted(b.order(not buys, filled - 1, reduce=True))  # out in one step, whatever the limits say
        lab.accepted(b.order(not buys, 1, reduce=True))
        lab.refused(b.order(not buys, 1, reduce=True), "InvalidArgument")  # Core: nothing is left to reduce
        notes.append(f"{filled / 100:,.0f} in {orders}")
        w.next()
        w.tend(b.mint)
    # the curve gives all its coins but one
    for left, q in (9_999, 0), (10_000, 1), (19_999, 1), (20_000, 2):
        lab.edit(b.at.coin, Coin, y_end=b.coin.y - 1 - left)
        if q == 0:
            lab.refused(b.order(True, MOST), Err.LIMIT)
        else:
            lab.accepted(b.order(True, MOST))
            assert b.coin.answer_quantity == q
            lab.undo()
    return "the most coins long and short, in orders: " + ", ".join(notes)


def test_1035_other_side():
    """While only longs are open the vault may have no more than their maintenance margin. Then nobody can open a short, however small, and
    nobody can open another long. Whoever has a long can close it."""
    b = Bench()
    w, lab, maker = b.w, b.lab, b.at.maker
    lab.accepted([w.pad.tend(b.mint), b.order(True, 10_000_000)])
    lab.accepted(w.pad.tend(b.mint))
    coin, mark = b.coin, w.market(b.mint).markPrice
    worth = (10_000_000 * mark + 999_999) // 10**6
    whole, least = (max(100_000, (worth * (rate + 20) + 9_999) // 10**4) for rate in (coin.im, coin.mm))
    assert w.maker(b.mint).money > whole and coin.must(mark) == least
    for money, room in (whole + 1, True), (whole - 1, False), (least, False):
        lab.edit(maker, Portfolio, capital=money - w.maker(b.mint).totalLockedMm)
        assert w.maker(b.mint).money == money
        if room:
            lab.accepted(b.order(False, 1))
            lab.undo()
        else:
            for buys in True, False:
                lab.refused(b.order(buys, 10_000), Err.LIMIT)
        lab.accepted(b.order(False, 10_000_000, reduce=True))
        lab.undo()


def test_reduce_flag():
    """Core takes every flag but 0 for "only reduce". SPEC 7: then `shorts` or `longs` falls, and the log line is 107 or 108."""
    wrong = []
    for buys, event in (True, Event.PERP_BUY_REDUCES), (False, Event.PERP_SELL_REDUCES):
        b = Bench()
        b.w.trade(b.eve, b.mint, -1_000 if buys else 1_000)
        good = b.order(buys, 40_000, reduce=True)
        b.lab.accepted(good)
        expected = b.coin
        b.lab.undo()
        for flag in 1, 2, 3, 255:
            b.lab.before = b.lab.bank()
            reply = b.lab.send(with_data(good, bytes([23, flag]) + bytes(good.data)[2:]))
            ours = [e for e in reply.events if e[0] > 100]
            if reply.error is not None or b.coin != expected or ours[0][0] != event:
                wrong.append(f"flag {flag}: log {ours[0]}, longs {b.coin.longs}, shorts {b.coin.shorts}, "
                             f"expected log {event.value}, longs {expected.longs}, shorts {expected.shorts}")
            b.lab.undo()
    assert not wrong, "\n  ".join(wrong)


def test_every_number():
    """The last one: all numbers of SPEC 10 have been seen. It needs the whole file."""
    missing = set(Err) - Lab.produced
    assert not missing, missing
    return f"{len(Err)} numbers"


if __name__ == "__main__":
    run(globals())
