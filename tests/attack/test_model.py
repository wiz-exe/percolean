"""model.py against the real programs: random histories, all numbers of both compared after every instruction.

    .venv/Scripts/python.exe tests/attack/test_model.py [histories of each tier] [first seed]
"""
import math
import random
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from chain import Chain, state_of  # noqa: E402
from model import ACTIVE, FLAT, LONG, MIN_MM, PATIENCE, PAUSE, RESOLVED, SHORT, SOL, WIND_DOWN, Bank, Refused  # noqa: E402

WALLETS = "a1", "a2", "b1", "b2"
STEPS = 250
ALL = 2**64 - 1


def spread(r: random.Random, low: float, high: float) -> int:
    """A number between both, every order of magnitude as likely as the others."""
    return int(math.exp(r.uniform(math.log(low), math.log(max(low, high)))))


def tends(r: random.Random, most: int) -> list[tuple]:
    return [step for _ in range(r.randint(1, most)) for step in (("wait", r.choices((1, 2, 3, 40), (2, 3, 3, 0.2))[0]), ("tend", 0))]


def scene(r: random.Random, b: Bank, wild: bool) -> list[tuple]:
    """The next few instructions. The state of the model decides what makes sense, and now and then something senseless is sent."""
    wallet, who = r.choice(WALLETS), r.choice("ab")
    f = b.folios[wallet]
    placed = [n for n, g in b.folios.items() if g.units]
    if b.market == WIND_DOWN and r.random() < 0.5:
        return [step for n in placed for step in ((r.choice(("refresh", "liquidate")), n), ("clear", n))] or [("wait", 1), ("resolve",)]
    if b.market == RESOLVED and r.random() < 0.6:
        return [("claim_resolved", n) for n, g in b.folios.items() if g.unpaid] + [("tend", 0), ("reopen",)]
    kind = r.choices(("tend", "buy", "sell", "pump", "dump", "withdraw", "open", "close", "bury", "takeover", "claim", "odd", "doom",
                      "raydium"), (20, 10, 8, 5, 5, 6, 20, 6, 12, 8, 3, 6, 8 if wild else 2, 8 if b.status == 2 else 0))[0]
    if kind == "tend":
        return tends(r, 4)
    if kind == "buy":
        return [("buy", who, spread(r, 10**4, b.x * 0.3))]
    if kind == "sell":
        have = b.coins[who]
        return [("sell", who, have if r.random() < 0.15 else spread(r, 1, have + 2))]
    if kind == "pump":
        return [("buy", who, spread(r, b.x // 20, b.x * (2 if wild else 1)))] + tends(r, 40 if wild else 12)
    if kind == "dump":
        return [("sell", who, b.coins[who] // r.randint(1, 3))] + tends(r, 40 if wild else 12)
    if kind == "withdraw":
        most = max(1, min(f.capital, f.money - f.im))
        return [("refresh", wallet), ("withdraw", wallet, most if r.random() < 0.6 else spread(r, 1, 2 * most))]
    if kind == "doom":
        # a full position, and a price that goes far against it
        buys = b.price < b.mark * 1.1 and r.random() < 0.6 and b.coins[who] > 0
        q = b.base * (b.max_long if buys else b.max_short) // 10**8
        margin = int(q * max(b.mark, b.price) // 10**6 * b.im_bps // 10**4 * 1.02) + 2 * MIN_MM
        move = ("sell", who, b.coins[who]) if buys else ("buy", who, int(b.x * r.uniform(0.3, 2)))
        doomed = [("tend", 0), ("deposit", wallet, margin), ("order", wallet, buys, q, False), move]
        if r.random() < 0.5:
            keeper = r.choice([n for n in WALLETS if n != wallet])
            tries = [("refresh", wallet), ("takeover", wallet, keeper, ALL if r.random() < 0.7 else spread(r, 10**5, 10**9))]
            return doomed + [("deposit", keeper, 3 * SOL)] + [step for _ in range(25) for step in (("wait", 2), ("tend", 0), *tries)]
        return doomed + tends(r, 60) + [("liquidate", wallet)] + [("clear", n) for n in placed if r.random() < 0.3] + [("tend", 0)]
    if kind == "open":
        buys = r.random() < 0.55
        limit = b.base * (b.max_long if buys else b.max_short) // 10**8
        q = limit if r.random() < 0.5 else spread(r, 100, 2 * limit)
        margin = int(min(q, limit) * max(b.mark, b.price) // 10**6 * b.im_bps // 10**4 * r.choice((1.02, 1.1, 1.5))) + 2 * MIN_MM
        return [("tend", 0), ("deposit", wallet, margin), ("order", wallet, buys, q, False)]
    if f.units and kind == "close":
        held = max(1, b.contracts(f))
        return [("tend", 0), ("order", wallet, f.side == SHORT, held if r.random() < 0.6 else spread(r, 1, held + 2), r.random() < 0.8)]
    if placed and kind == "bury":
        name = r.choice(placed)
        return [("tend", 0), (r.choice(("refresh", "liquidate", "liquidate")), name)] + [("clear", name)] * (r.random() < 0.3)
    losers = [n for n in placed if n != wallet]
    if losers and kind == "takeover":
        loser = r.choice(losers)
        return [("tend", 0), ("refresh", loser), ("refresh", wallet), ("deposit", wallet, spread(r, SOL // 100, 3 * SOL)),
                ("takeover", loser, wallet, ALL if r.random() < 0.7 else spread(r, 1, 10**9))]
    if kind == "raydium":
        if b.aside and r.random() < 0.4:
            if r.random() < 0.8:
                return [("tend", 1), ("migrate",), ("wait", 1)]  # Raydium opens a pool one second later
            parts = [("wait", max(0, b.ended + PATIENCE - b.slot - r.randint(0, 1))), ("keep",)]
            for _ in range(r.randint(0, 3)):
                parts += [r.choice((("tend", 0), ("sell", who, b.coins[who] // 9 + 1))), ("wait", PAUSE - r.randint(0, 1)), ("keep",)]
            return [*parts, ("tend", 0)]
        if not b.ray or r.random() < 0.1:
            return [r.choice((("migrate",), ("keep",)))]
        if r.random() < 0.2:
            return [("collect",)]
        buys = r.random() < 0.5 or b.coins[who] < 10**6
        return [("swap", who, buys, spread(r, 10**4, 10**10) if buys else spread(r, 10**6, b.coins[who]))]
    if kind == "claim":
        return [("claim_creator", who) if r.random() < 0.5 else ("claim_protocol",)]
    return [r.choice((("resolve",), ("tend", 1), ("clear", r.choice([*b.folios])), ("deposit", wallet, spread(r, 1, 3 * SOL)),
                      ("order", wallet, r.random() < 0.5, spread(r, 1, 10**9), r.random() < 0.3), ("refresh", wallet)))]


def history(tier: int, seed: int, seen: Counter) -> int:
    r = random.Random(seed)
    chain = Chain(tier)
    b = Bank(tier, slot=chain.w.slot)
    for w in WALLETS:
        chain.wallet(w), b.folio(w)
    for who in "ab":
        chain.person(who)
        b.sol[who] = b.coins[who] = 0
    wild = r.random() < 0.6
    plan = [("buy", "a", spread(r, SOL // 100, 150 * SOL)), ("wait", 2)] if r.random() < 0.8 else []
    for i in range(STEPS):
        while not plan:
            plan = scene(r, b, wild)
        step = plan.pop(0)
        before, answers = b.copy(), []
        for x in b, chain:
            try:
                getattr(x, step[0])(*step[1:])
                answers.append(None)
            except Refused as refused:
                answers.append(refused.error)
        if answers[0] is not None:
            b = before
        assert answers[0] == answers[1], f"tier {tier} seed {seed} step {i} {step}: model {answers[0]}, program {answers[1]}"
        mine, real = state_of(b), chain.state()
        if mine != real:
            for key in real:
                if mine.get(key) != real[key]:
                    print(key, "\n  model  ", mine.get(key), "\n  program", real[key])
            raise AssertionError(f"tier {tier} seed {seed} step {i} {step}: the states differ")
        note(seen, step, answers[0], before, b)
    return STEPS


def note(seen: Counter, step: tuple, error, before: Bank, b: Bank) -> None:
    """What the histories have reached."""
    seen[step[0] if error is None else f"{step[0]} refused with {error}"] += 1
    if error is not None:
        return
    seen["a place died"] += step[0] == "liquidate" and before.folios[step[1]].units > 0 and not b.folios[step[1]].units
    for side in (LONG, SHORT):
        seen["steps with a cut side"] += b.raw[side] > b.oi[side]
        seen["steps with units and no contract"] += b.raw[side] > 0 and b.oi[side] == 0
    seen["steps in the pool"] += b.status == 2
    seen["the sale ends"] += b.status > before.status
    seen["steps while coins wait for Raydium"] += b.aside > 0
    seen["steps on Raydium"] += b.ray is not None
    seen["buys that leave coins"] += step[0] == "buy" and b.stock > before.stock
    seen["steps with coins bought back"] += step[0] == "tend" and b.x > before.x and before.net_short > b.net_short
    seen["wind-down starts"] += b.market == WIND_DOWN and before.market == ACTIVE
    seen["wind-downs with net shorts"] += b.market == WIND_DOWN and before.market == ACTIVE and before.net_short > 0
    seen["steps with an unpaid gain"] += any(f.unpaid for f in b.folios.values())
    seen["steps with net longs"] += b.net_long > 0
    seen["steps with net shorts"] += b.net_short > 0
    seen["flat places that wait"] += any(f.taken and f.side == FLAT for f in b.folios.values())


def test_model(histories: int, first: int) -> None:
    seen: Counter = Counter()
    for tier in range(3):
        steps = sum(history(tier, first + n, seen) for n in range(histories))
        print(f"tier {tier}: {histories} histories, {steps} instructions, all equal", flush=True)
    print(", ".join(f"{k}: {v}" for k, v in sorted(seen.items())))


if __name__ == "__main__":
    test_model(int(sys.argv[1]) if len(sys.argv) > 1 else 12, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
