"""The attacks that the search found, step by step on the built programs in a fresh bank. attacks.json holds them as lists of moves, the
model turns the moves into instructions, and at the end the programs must show the same numbers as the model.

    .venv/Scripts/python.exe tests/attack/test_attacks.py [part of a test's name]

`old` are the best ones against the rules that the pad had before, `alone` the best that one person has found against the present rule,
`nobody` the same without a keeper, and in `others` he plays against people who hold the limits.
"""
from __future__ import annotations

import json
import random
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from chain import Chain, replay, state_of  # noqa: E402
from model import USD, Refused  # noqa: E402
from search import Player, Start, play, prepare  # noqa: E402

ATTACKS = json.loads((Path(__file__).parent / "attacks.json").read_text(encoding="utf-8"))


def on_chain(p: Player, tier: int, name: str) -> Chain:
    """Sends everything that the player did to the real programs. They must end where the model did."""
    chain = replay(p.steps, tier)
    got, want = chain.state(), state_of(p.b)
    for state in got, want:  # the model begins at slot 0, the bank does not
        status, mark, _, *numbers, _, num, den = state["market"]
        state["market"] = status, mark, *numbers, num, den
    for who in want:
        has = got.get(who, (0, False) + (0,) * 7)
        assert has == want[who], f"{name}: {who} has {has}, the model says {want[who]}"
    return chain


def run(a: dict) -> tuple[int, Player, Player]:
    """The attacker's profit on the real programs, counted from the launch. Afterwards everybody closes. The second player is the same coin
    without an attack, in which everybody closes too."""
    ready = prepare(Start(**a["start"]))
    profit, p = play(ready, a["attack"], a["creator"])
    calm = Player(ready.b.copy(), ready.steps)
    for player in calm, p:
        player.settle()
    on_chain(p, a["start"]["tier"], a["name"])
    return profit, p, calm


def each(kind: str):
    found = [a for a in ATTACKS if a["name"].startswith(kind)]
    assert found, kind
    for a in found:
        yield a, *run(a)


def line(a: dict, profit: int, p: Player) -> str:
    return f"{a['name']}: {profit / USD:,.2f} dollars with {-p.low / USD:,.0f}"


def test_old_attacks() -> str:
    """Every one brought between 1% and 30% of the money used before the vault got its present rules."""
    lines = []
    for a, profit, p, _ in each("old"):
        lines.append(line(a, profit, p))
        assert profit < a.get("plain", 0) * USD, lines[-1]
    return "; ".join(lines)


def test_alone() -> str:
    """The best that is known against the present rule brings less than a thousandth of the curve's money."""
    lines = []
    for a, profit, p, calm in each("alone"):
        lines.append(line(a, profit, p))
        assert profit * 1_000 < calm.b.x, lines[-1]
    return "; ".join(lines)


def test_nobody_closes_broke_positions() -> str:
    """Without a keeper he can take what the market's buffer has, and not much more."""
    lines = []
    for a, profit, p, calm in each("nobody"):
        lines.append(f"{line(a, profit, p)}, the vault loses {(calm.reserve - p.reserve) / USD:,.2f}")
        assert profit * 500 < calm.b.x and (calm.reserve - p.reserve) * 100 < calm.b.x, lines[-1]
    return "; ".join(lines)


def test_against_others() -> str:
    """He can push other people out of their positions. He wins less than they lose, and the holders of the coin pay nothing for it."""
    lines = []
    for a, profit, p, calm in each("others"):
        lost = calm.wealth("p") - p.wealth("p")
        lines.append(f"{line(a, profit, p)}, the others lose {lost / USD:,.2f}, the vault wins {(p.reserve - calm.reserve) / USD:,.2f}")
        assert profit < lost and (calm.reserve - p.reserve) * 1_000 < calm.b.x, lines[-1]
    return "; ".join(lines)


def test_the_holders_afterwards() -> str:
    """After the attack that costs the vault most every other holder can sell all of his coins, `tend` with back = 1 in front."""
    worst, text = 0, ""
    for a, _, p, calm in each("nobody"):
        if calm.reserve - p.reserve > worst:
            worst, last = calm.reserve - p.reserve, (a, p, calm)
    a, p, calm = last
    b, coins = p.b, p.b.coins["o"]
    had = b.usdc.get("o", 0)
    for _ in range(100):
        p.do("wait", 2)
        p.can("tend", 1)
        if not p.can("sell", "o", min(coins // 100 + 1, b.coins["o"])):
            break
        if not b.coins["o"]:
            break
    on_chain(p, a["start"]["tier"], a["name"])
    text = f"after {a['name']} the others get {(b.usdc['o'] - had) / USD:,.0f} dollars for {100 - 100 * b.coins['o'] // coins}% of their coins"
    assert b.coins["o"] == 0, text
    return text


def test_rounding() -> str:
    """Hundreds of trades with a handful of base units, in every order: what is rounded goes to the vault."""
    r, start = random.Random(1), Start(1, 1.5)
    ready = prepare(start)
    p = Player(ready.b.copy(), ready.steps)
    p.do("deposit", "a1", 20 * USD)
    p.do("deposit", "a2", 20 * USD)
    for _ in range(250):
        p.can("buy", "a", r.choice((1, 2, 99, 101, 10**4 - 1, r.randrange(1, 10**6))))
        held = p.b.coins.get("a", 0)
        if held:
            p.can("sell", "a", r.choice((held, max(1, held // 2), min(held, 10**6))))
        wallet, buys = r.choice((("a1", True), ("a2", False)))
        p.can("order", wallet, buys, r.choice((1, 2, 3, 33, 34, r.randrange(1, 10**5))), False)
        p.close(wallet)
        if r.random() < 0.3:
            p.do("wait", r.choice((1, 2)))
            p.can("tend", r.choice((0, 0, 1)))
            p.can("refresh", "a1")
            p.can("refresh", "a2")
    profit = p.cash_out()
    chain = on_chain(p, start.tier, "rounding")
    assert profit < 0, profit
    return f"{chain.sent} instructions cost the trader {-profit / USD:.2f} dollars"


if __name__ == "__main__":
    failed = 0
    for name, test in [*globals().items()]:
        if name.startswith("test_") and (len(sys.argv) < 2 or sys.argv[1] in name):
            try:
                print("ok  ", name, "-", test(), flush=True)
            except (AssertionError, Refused) as wrong:
                failed += 1
                print("FAIL", name, "-", wrong, flush=True)
    sys.exit(1 if failed else 0)
