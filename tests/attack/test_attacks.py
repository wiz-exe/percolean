"""The attacks that the search found, step by step on the built programs in a fresh bank. attacks.json holds them as lists of moves, the
model turns the moves into instructions, and at the end the programs must show the same numbers as the model.

    .venv/Scripts/python.exe tests/attack/test_attacks.py [part of a test's name]

`old` paid under rules that were tried first and were too weak. The rest is the best that one person can do against the rules of the pad.
`alone` is somebody with new positions only: they pay nothing while a keeper is at work, and a little if it is late or missing. `pair` has a
long and a short from the first minutes, `early` has one of them, `holder` has a bag of coins, and in `others` he plays against people who
hold the limits.
"""
from __future__ import annotations

import json
import random
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from chain import Chain, replay, state_of  # noqa: E402
from model import SOL, Refused  # noqa: E402
from search import Player, Start, play, prepare  # noqa: E402

ATTACKS = json.loads((Path(__file__).parent / "attacks.json").read_text(encoding="utf-8"))


def on_chain(p: Player, tier: int, name: str) -> Chain:
    """Sends everything that the player did to the real programs. They must end where the model did."""
    chain = replay(p.steps, tier)
    got, want = chain.state(), state_of(p.b)
    for state in got, want:  # the slots of the model are not those of the bank
        status, mark, _, *numbers, _, num, den = state["market"]
        state["market"] = status, mark, *numbers, num, den
        *state["coin"], _ = state["coin"]
    for who in want:
        has = got.get(who, (0, False) + (0,) * 7)
        assert has == want[who], f"{name}: {who} has {has}, the model says {want[who]}"
    return chain


def run(a: dict) -> tuple[int, Player, Player]:
    """The attacker's profit on the real programs, counted from the launch. Afterwards everybody closes. The second player is the same coin
    without an attack, in which everybody closes too."""
    start = Start(**a["start"])
    ready = prepare(start)
    profit, p = play(ready, a["attack"], a["creator"])
    calm = Player(ready.b.copy(), ready.steps)
    for player in calm, p:
        player.settle()
    on_chain(p, start.tier, a["name"])
    return profit, p, calm


def honest(a: dict) -> tuple[int, Player]:
    """What he would have without the attack: he sells his coins and closes his positions in the best way that is known."""
    return play(prepare(Start(**a["start"])), a["honest"], a["creator"])


def each(kind: str):
    found = [a for a in ATTACKS if a["name"].startswith(kind)]
    assert found, kind
    for a in found:
        yield a, *run(a)


def line(a: dict, profit: int, p: Player) -> str:
    return f"{a['name']}: {profit / SOL:,.4f} SOL with {-p.low / SOL:,.2f}"


def test_old_attacks() -> str:
    """Every one paid while the rules were too weak. Against those of the pad it costs money."""
    lines = []
    for a, profit, p, _ in each("old"):
        lines.append(line(a, profit, p))
        assert profit < (honest(a)[0] if "honest" in a else 0), lines[-1]
    return "; ".join(lines)


def test_alone() -> str:
    """Where the keeper is late or missing, somebody who is alone gets less than a thousandth of the curve's money."""
    lines = []
    for a, profit, p, calm in each("alone"):
        lines.append(line(a, profit, p))
        assert profit * 1_000 < calm.b.x, lines[-1]
    return "; ".join(lines)


def test_pairs_from_the_first_minutes() -> str:
    """A long and a short that are as old as the coin cost their owner money."""
    lines = []
    for a, profit, p, _ in each("pair"):
        lines.append(line(a, profit, p))
        assert profit < 0, lines[-1]
    return "; ".join(lines)


def test_positions_from_the_first_minutes() -> str:
    """The owner of an old long or short gets less than a thousandth of the curve's money more than by closing it."""
    lines = []
    for a, profit, p, calm in each("early"):
        more = profit - honest(a)[0]
        lines.append(f"{line(a, profit, p)}, {more / SOL:,.4f} more than by closing")
        assert more * 1_000 < calm.b.x, lines[-1]
    return "; ".join(lines)


def test_holders() -> str:
    """Longs and shorts bring somebody with a bag of coins less than two thousandths of the curve's money."""
    lines = []
    for a, profit, p, calm in each("holder"):
        more = profit - honest(a)[0]
        lines.append(f"{line(a, profit, p)}, {more / SOL:,.4f} more than by selling")
        assert more * 500 < calm.b.x, lines[-1]
    return "; ".join(lines)


def test_against_others() -> str:
    """He can push other people out of their positions. He wins less than they lose, and the holders of the coin lose less than a thousandth
    of the curve's money."""
    lines = []
    for a, profit, p, calm in each("others"):
        lost = calm.wealth("p") - p.wealth("p")
        more = p.reserve - prepare(Start(**a["start"])).reserve
        lines.append(f"{line(a, profit, p)}, the others lose {lost / SOL:,.4f}, the vault wins {more / SOL:,.4f}")
        assert profit < lost and -more * 1_000 < calm.b.x, lines[-1]
    return "; ".join(lines)


def test_what_the_vault_keeps() -> str:
    """Behind every attack the vault has what it had before, or what it has when the same person sells and closes, but for two thousandths
    of the curve's money. After the one that costs it most every other holder can sell all of his coins, `tend` with back = 1 in front."""
    worst, last = 1, None
    for a in ATTACKS:
        start = Start(**a["start"])
        ready = prepare(start)
        _, p = play(ready, a["attack"], a["creator"])
        p.settle()
        less = ready.reserve
        if "honest" in a:
            _, other = honest(a)
            other.settle()
            less = min(less, other.reserve)
        more = (p.reserve - less) / ready.b.x
        assert more > -0.002, (a["name"], more)
        if more < worst:
            worst, last = more, (a, p, start)
    a, p, start = last
    b, coins = p.b, p.b.coins["o"]
    had = b.sol.get("o", 0)
    for _ in range(100):
        p.do("wait", 2)
        p.can("tend", 1)
        if not p.can("sell", "o", min(coins // 100 + 1, b.coins["o"])) or not b.coins["o"]:
            break
    on_chain(p, start.tier, a["name"])
    got, sold = (b.sol["o"] - had) / SOL, 100 - 100 * b.coins["o"] // coins
    text = (f"{len(ATTACKS)} attacks, at worst {worst:.3%} of x. After that one, {a['name']}, the others get {got:,.2f} SOL for {sold}% of "
            "their coins")
    assert b.coins["o"] == 0, text
    return text


def test_rounding() -> str:
    """Hundreds of trades with a handful of base units, in every order: what is rounded goes to the vault."""
    r, start = random.Random(1), Start(1, 1.5)
    ready = prepare(start)
    p = Player(ready.b.copy(), ready.steps)
    p.do("deposit", "a1", SOL // 5)
    p.do("deposit", "a2", SOL // 5)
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
    return f"{chain.sent} instructions cost the trader {-profit / SOL:.4f} SOL"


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
