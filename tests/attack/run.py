"""Runs the search over many states and writes one JSON line per result. What is already in the file is not computed again.

    .venv/Scripts/python.exe tests/attack/run.py best   out.jsonl      the best attack in every state
    .venv/Scripts/python.exe tests/attack/run.py limits out.jsonl      the largest limits at which the best attack found still loses
    .venv/Scripts/python.exe tests/attack/run.py holder out.jsonl      what somebody with a bag gains by perps, against his best sale
    .venv/Scripts/python.exe tests/attack/run.py early  out.jsonl      what somebody with an old long or short gains, against closing it
    ... --long=140 --short=200         other limits than those of SPEC 3. In `limits` the one that is given stays fixed
    ... --top=100                      how far he may push the price, 14 times without this
    ... --rounds=600 --processes=3     trials of one search, searches at the same time
    ... --again                        for `best`: every state once more, starting with what was found in the other ones
"""
from __future__ import annotations

import json
import random
import sys
from dataclasses import asdict, replace
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from search import KINDS, USD, Player, Start, improve, play, prepare, shapes, with_limits  # noqa: E402

TOP = 14  # he may push the price to 14 times what it was, which costs 2.7 times the curve's x
RATIOS = 1.05, 1.5, 3, 8, 14, 14.75, 30, 100  # the first price * 14.7 is the end of the curve


def states(tier: int) -> list[Start]:
    found = [Start(tier, ratio) for ratio in RATIOS] + [Start(tier, ratio, pair=1.5) for ratio in (4, 14.75, 60, 150)]
    for ratio in 3, 30:
        found += [Start(tier, ratio, others=others) for others in ("long", "short", "long short")]
        found += [Start(tier, ratio, others="long short", fat=3), Start(tier, ratio, behind=1.3), Start(tier, ratio, behind=0.8),
                  Start(tier, ratio, volume=20), Start(tier, ratio, keeper=False), Start(tier, ratio, others="long short", keeper=False)]
    return found


def report(ready: Player, attack: list, creator: bool) -> dict:
    """`others` and `vault` are what they have more than in the same coin without an attack. `left`: what the vault has then, above what
    the coins of everybody could be sold for."""
    profit, p = play(ready, attack, creator)
    calm = Player(ready.b.copy(), ready.steps)
    for player in calm, p:
        player.settle()
    others = p.wealth("p") - calm.wealth("p")
    return {"profit": round(profit / USD, 2), "used": round(-p.low / USD), "x": round(ready.b.x / USD), "others": round(others / USD, 2),
            "vault": round((p.reserve - calm.reserve) / USD, 2), "left": round(p.reserve / USD, 2), "attack": attack,
            "instructions": len(p.steps)}


def best(job: dict) -> dict:
    ready = prepare(Start(**job["start"]), with_limits(job["long"], job["short"]))
    first = shapes(job["top"], ready.b) + job.pop("known", [])
    _, attack = improve(ready, first, job["rounds"], random.Random(job["seed"]), job["creator"], job["top"])
    return report(ready, attack, job["creator"])


def limits(job: dict) -> dict:
    """Goes down from 5% in steps of a fifth until three limits in a row do not pay after one that did, or the first eight do not pay.
    Then it halves the gap below the smallest one that pays. Where an attack that paid at a larger limit still pays, no new one is
    searched."""
    r, paying, rows = random.Random(job["seed"]), [], []

    def pays(cap: int) -> bool:
        ready = prepare(Start(**job["start"]), with_limits(job["long"] or cap, job["short"] or cap))
        profit, attack = improve(ready, paying[-8:] or [[]], 0, r, job["creator"], job["top"])
        if profit <= 0:
            profit, attack = improve(ready, paying[-8:] + shapes(job["top"], ready.b), job["rounds"], r, job["creator"], job["top"])
        rows.append({"cap": cap, **report(ready, attack, job["creator"])})
        if profit > 0:
            paying.append(attack)
        return profit > 0

    cap, tried, enough = 500, [], False
    while cap >= 8 and not enough:
        tried.append((cap, pays(cap)))
        last = tried[-3 if paying else -8:]
        enough = len(last) == (3 if paying else 8) and not any(ok for _, ok in last)
        cap = cap * 4 // 5
    high = min((c for c, ok in tried if ok), default=None)
    low = max((c for c, _ in tried if high is None or c < high), default=0)
    while high and high - low > max(1, high // 50):
        middle = (high + low) // 2
        high, low = (middle, low) if pays(middle) else (high, middle)
    return {"safe": low, "pays": high, "rows": rows}


def holder(job: dict) -> dict:
    """Somebody with a bag of coins: his best end without perps, and what he gains with shorts alone, with every move, and with every
    move if he has held a long and a short since the price was 1.5 times the first one."""
    r, start = random.Random(job["seed"]), Start(**job["start"])
    alone, early = (prepare(s, with_limits(job["long"], job["short"])) for s in (start, replace(start, pair=1.5)))
    first, ends = shapes(4, alone.b), {}
    for name, ready, moves in (("without", alone, ("go", "claim")), ("short", alone, ("go", "short", "cut", "claim")),
                               ("all", alone, tuple(KINDS)), ("early", early, tuple(KINDS))):
        _, attack = improve(ready, first, job["rounds"], r, job["creator"], 4, moves)
        ends[name] = report(ready, attack, job["creator"])
        first.append(attack)
    return {**ends, "gain": {name: round(ends[name]["profit"] - ends["without"]["profit"], 2) for name in ("short", "all", "early")}}


def early(job: dict) -> dict:
    """Somebody who has held a long or a short since the price was 1.5 times the first one: his best end if he only closes it, at once or
    in parts with time between them, and what he gains with every move."""
    r, start, ends = random.Random(job["seed"]), Start(**job["start"]), {}
    ready, which = prepare(start, with_limits(job["long"], job["short"])), start.holds == "short"
    first = [[], [("rest", 200)], [("cut", 0.3, which), ("rest", 100), ("cut", 0.5, which), ("rest", 100)]]
    for name, moves in ("close", ("cut", "rest")), ("all", tuple(KINDS)):
        _, attack = improve(ready, first, job["rounds"], r, job["creator"], job["top"], moves)
        ends[name] = report(ready, attack, job["creator"])
        first = [attack, *first, *shapes(job["top"], ready.b)]
    return {**ends, "gain": round(ends["all"]["profit"] - ends["close"]["profit"], 2)}


def jobs(what: str, rounds: int, long: int, short: int, top: int) -> list[dict]:
    common = {"what": what, "rounds": rounds, "seed": 1, "long": long, "short": short, "top": top}
    people = False, True
    if what == "best":
        return [{**common, "creator": c, "start": asdict(s)} for tier in range(3) for s in states(tier) for c in people]
    if what == "limits":
        cases = [Start(ratio=ratio) for ratio in (1.5, 3, 14, 14.75)] + [Start(ratio=ratio, pair=1.5) for ratio in (14.75, 60)]
        return [{**common, "creator": c, "start": asdict(replace(s, tier=tier))} for s in cases for tier in range(3) for c in people]
    if what == "early":
        return [{**common, "creator": c, "start": asdict(Start(tier, ratio, pair=1.5, holds=holds))}
                for holds in ("long", "short") for ratio in (4, 14.75, 60, 150) for tier in range(3) for c in people]
    return [{**common, "creator": False, "start": asdict(Start(tier, ratio, bag=bag))}
            for tier in range(3) for ratio in (3, 14.75, 60) for bag in (0.05, 0.3, 1)]


def work(job: dict) -> dict:
    found = globals()[job["what"]](job)
    return {**job, **found}


def option(name: str, default: int = 0) -> int:
    return next((int(a.split("=")[1]) for a in sys.argv if a.startswith(f"--{name}=")), default)


def main() -> None:
    what, out = sys.argv[1], Path(sys.argv[2])
    done = [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines()] if out.exists() else []
    todo = jobs(what, option("rounds", 600), option("long"), option("short"), option("top", TOP))
    if "--again" in sys.argv:
        for j in todo:
            j.update(seed=len(done), known=[d["attack"] for d in done if d["start"]["tier"] == j["start"]["tier"]])
    else:
        todo = [j for j in todo if not any(all(d.get(k) == v for k, v in j.items()) for d in done)]
    print(f"{len(done)} results are there, {len(todo)} to do", flush=True)
    with Pool(option("processes", 3)) as pool, out.open("a", encoding="utf-8") as file:
        for i, found in enumerate(pool.imap_unordered(work, todo), 1):
            file.write(json.dumps(found) + "\n")
            file.flush()
            print(i, {k: found[k] for k in ("creator", "profit", "used", "others", "vault", "left", "safe", "pays", "gain") if k in found},
                  {k: v for k, v in found["start"].items() if v != getattr(Start(), k)}, flush=True)


if __name__ == "__main__":
    main()
