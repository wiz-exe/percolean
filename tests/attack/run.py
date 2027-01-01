"""Runs the search over many states and writes one JSON line per result. What is already in the file is not computed again.

    .venv/Scripts/python.exe tests/attack/run.py best   out.jsonl      the best attack in every state
    .venv/Scripts/python.exe tests/attack/run.py limits out.jsonl      the largest limits at which the best attack found still loses
    .venv/Scripts/python.exe tests/attack/run.py holder out.jsonl      what somebody with a bag gains by perps, against his best sale
    .venv/Scripts/python.exe tests/attack/run.py early  out.jsonl      what somebody with an old long or short gains, against closing it
    .venv/Scripts/python.exe tests/attack/run.py terms  out.jsonl      a short search under 1,000 random terms that the program accepts
    ... --long=140 --short=200         other limits than those of SPEC 3. In `limits` the one that is given stays fixed
    ... --top=100                      how far he may push the price, 14 times without this
    ... --rounds=600 --processes=3     trials of one search, searches at the same time
    ... --again                        for `best`: every state once more, starting with what was found in the other ones
"""
from __future__ import annotations

import json
import math
import random
import sys
from dataclasses import asdict, replace
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from model import BPS, SOL, SUPPLY, ConfigTerms, cl  # noqa: E402
from search import KINDS, Player, Start, improve, play, prepare, shapes, with_limits  # noqa: E402

from lib.model import Refused, check_terms  # noqa: E402
from lib.pad import Tier  # noqa: E402

TOP = 14  # he may push the price to 14 times what it was, which costs 2.7 times the curve's x
RATIOS = 1.05, 1.5, 3, 8, 14, 14.6, 14.75, 30, 100  # the first price * 14.7 is the end of the curve
END = 14.69  # above it the coin is on Raydium, or waits for that
KNOWN = [a["attack"] for a in json.loads((Path(__file__).parent / "attacks.json").read_text(encoding="utf-8"))]


def states(tier: int) -> list[Start]:
    found = [Start(tier, ratio) for ratio in RATIOS] + [Start(tier, ratio, pair=1.5) for ratio in (4, 14.75, 60, 150, 250)]
    found += [Start(tier, ratio, pair=pair, keeper=keeper) for pair, ratio in ((2, 45), (4, 30), (15, 100)) for keeper in (True, False)]
    found += [Start(tier, ratio, late=late) for ratio in (1.5, 3, 14.75, 45) for late in (2, 4, 10, 32)]
    found += [Start(tier, ratio, keeper=False) for ratio in (1.5, 14.75, 45, 150)]
    for ratio in 3, 30:
        found += [Start(tier, ratio, others=others) for others in ("long", "short", "long short")]
        found += [Start(tier, ratio, others="long short", fat=3), Start(tier, ratio, behind=1.3), Start(tier, ratio, behind=0.8),
                  Start(tier, ratio, keeper=False), Start(tier, ratio, others="long short", keeper=False)]
    found += [Start(tier, ratio, volume=60, late=late) for ratio in (3, 14.6) for late in (0, 4, 12)]
    found += [Start(tier, 14.6, pair=pair) for pair in (1.5, 14)] + [Start(tier, 14.75, pair=14)]
    found += [Start(tier, ratio, arb=arb) for ratio in (14.75, 30) for arb in (False, True)]
    return [replace(s, moved=s.ratio > END) for s in found] + [Start(tier, ratio, pair=pair) for ratio in (14.75, 17) for pair in (0, 1.5)]


def report(ready: Player, attack: list, creator: bool) -> dict:
    """`others`: what they have more than in the same coin without an attack. `vault`: what it has more than before, with everybody out.
    `left`: what it has then, above what the coins of everybody could be sold for."""
    profit, p = play(ready, attack, creator)
    calm = Player(ready.b.copy(), ready.steps)
    for player in calm, p:
        player.settle()
    others = p.wealth("p") - calm.wealth("p")
    return {"profit": round(profit / SOL, 5), "bps": round(profit / ready.b.x * BPS, 2), "used": round(-p.low / SOL, 2),
            "x": round(ready.b.x / SOL, 2), "others": round(others / SOL, 4), "vault": round((p.reserve - ready.reserve) / SOL, 4),
            "left": round(p.reserve / SOL, 4), "attack": attack, "instructions": len(p.steps)}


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
    plain, x = ends["without"]["profit"], alone.b.x / SOL
    return {**ends, "gain": {name: round((ends[name]["profit"] - plain) / x * BPS, 2) for name in ("short", "all", "early")}}


def early(job: dict) -> dict:
    """Somebody who has held a long or a short since the price was 1.5 times the first one: his best end if he only closes it, at once or
    in parts with time between them, and what he gains with every move."""
    r, start, ends = random.Random(job["seed"]), Start(**job["start"]), {}
    ready, which = prepare(start, with_limits(job["long"], job["short"])), start.holds == "short"
    first = [[], [("rest", 200)], [("rest", 800)], [("cut", 0.3, which), ("rest", 100), ("cut", 0.5, which), ("rest", 100)]]
    for name, moves in ("close", ("cut", "rest")), ("all", tuple(KINDS)):
        _, attack = improve(ready, first, job["rounds"], r, job["creator"], job["top"], moves)
        ends[name] = report(ready, attack, job["creator"])
        first = [attack, *first, *shapes(job["top"], ready.b)]
    return {**ends, "gain": round((ends["all"]["profit"] - ends["close"]["profit"]) / ends["all"]["x"] * BPS, 2)}


def some_tier(r: random.Random) -> Tier:
    while True:
        im = r.choice((5_000, 3_334, 2_500, 2_000, 2_000, 2_000))
        step = max(1, int(math.exp(r.uniform(0, math.log(im / 20)))))
        five, liq = 5 * step + cl(12 * step, step, BPS), r.choice((0, 5, 400, r.randint(0, 400)))
        least, most = max(five + liq + cl(liq, five, BPS), 12 * step, cl(im, 1, 2)), im * 3 // 5
        if least <= most:
            mm = r.choice((least, most, r.randint(least, most)))
            return Tier(im, mm, liq, step, r.choice((100, 300, 300)), r.choice((100, 300, 300)))


def some_terms(r: random.Random) -> ConfigTerms:
    """Terms that SPEC 6.2 accepts, often at its borders. One in five has the first curve."""
    while True:
        creator, spread_creator = r.choice((0, 3_000, 5_000, 6_500)), r.choice((0, 2_000, BPS))
        vault = r.choice((0, r.randint(0, BPS - creator)))
        terms = ConfigTerms(
            fee_bps=r.choice((50, 80, 100, 100, 140, 200)), fee_creator_bps=creator, fee_vault_bps=vault,
            spread_bps=r.choice((0, 5, 20, 50, 100, 200)), spread_creator_bps=spread_creator,
            spread_protocol_bps=r.randint(0, BPS - spread_creator), tiers=(some_tier(r), some_tier(r), some_tier(r)))
        if r.random() < 0.8:
            sale = SUPPLY * r.randint(5, 85) // 100
            y0 = int(sale * r.uniform(1.02, 2.5))
            x0 = int(math.exp(r.uniform(math.log(10**4), math.log(10**7)))) * y0 // 10**10
            raised = x0 * sale // (y0 - sale)
            pools = raised * (y0 - sale) // (x0 + raised)
            pools = r.choice((pools, 10 * pools // 9, r.randint(pools, 10 * pools // 9)))
            lp = pools * r.choice((10, 25, 25, 50, 90)) // 100  # the rest is for Raydium
            terms = replace(terms, x0=x0, y0=y0, sale=sale, lp=lp, out=pools - lp, stock=SUPPLY - sale - pools)
        try:
            check_terms(terms)
        except Refused:
            continue
        return terms


def terms(job: dict) -> dict:
    """The best attack in a coin with random terms. It starts with the attacks of attacks.json and every third one of `shapes`. The prices
    in `start` are parts of the way from the first price to the end of the sale, and above 1 multiples of the price there."""
    r, start = random.Random(job["seed"]), Start(**job["start"])
    its = some_terms(r)
    end = (its.y0 / (its.y0 - its.sale)) ** 2
    ratio, pair = (end**way if way < 1 else end * way for way in (start.ratio, start.pair))
    ready = prepare(replace(start, ratio=ratio, pair=pair if start.pair else 0), its)
    _, attack = improve(ready, KNOWN + shapes(job["top"], ready.b)[::3], job["rounds"], r, job["creator"], job["top"])
    return {**report(ready, attack, job["creator"]), "terms": asdict(its)}


def jobs(what: str, rounds: int, long: int, short: int, top: int) -> list[dict]:
    common = {"what": what, "rounds": rounds, "seed": 1, "long": long, "short": short, "top": top}
    people = False, True
    if what == "best":
        return [{**common, "creator": c, "start": asdict(s)} for tier in range(3) for s in states(tier) for c in people]
    if what == "limits":
        cases = [Start(ratio=ratio) for ratio in (1.5, 3, 14, 14.75)] + [Start(ratio=ratio, pair=1.5) for ratio in (14.75, 60)]
        return [{**common, "creator": c, "start": asdict(replace(s, tier=tier, moved=s.ratio > END))}
                for s in cases for tier in range(3) for c in people]
    if what == "early":
        return [{**common, "creator": c, "start": asdict(Start(tier, ratio, pair=1.5, holds=holds, moved=ratio > END, arb=ratio > END))}
                for holds in ("long", "short") for ratio in (4, 14.75, 60, 150) for tier in range(3) for c in people]
    if what == "terms":
        on = {"moved": True}
        starts = ({"ratio": 0.1}, {"ratio": 0.3}, {"ratio": 0.5}, {"ratio": 0.98}, {"ratio": 0.9, "pair": 0.1}, {"ratio": 1.004},
                  {"ratio": 1.004, **on, "arb": True}, {"ratio": 4, **on}, {"ratio": 3, "pair": 0.1, **on, "arb": True},
                  {"ratio": 4, "pair": 0.9, **on, "arb": True})
        return [{**common, "seed": seed, "creator": seed % 2 == 0,
                 "start": asdict(Start(seed % 3, **starts[seed // 6 % len(starts)], late=(0, 4)[seed // 48 % 2]))} for seed in range(1_000)]
    bags = [Start(tier, ratio, bag=bag, moved=ratio > END, keeper=keeper, arb=keeper and ratio > END)
            for tier in range(3) for ratio in (3, 14, 14.75, 60) for bag in (0.05, 0.3, 1) for keeper in (True, False)]
    return [{**common, "creator": c, "start": asdict(s)} for s in bags for c in people]


def work(job: dict) -> dict:
    found = globals()[job["what"]](job)
    return {**job, **found}


def option(name: str, default: int = 0) -> int:
    return next((int(a.split("=")[1]) for a in sys.argv if a.startswith(f"--{name}=")), default)


def main() -> None:
    what, out = sys.argv[1], Path(sys.argv[2])
    done = [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines()] if out.exists() else []
    todo = jobs(what, option("rounds", 25 if what == "terms" else 600), option("long"), option("short"), option("top", TOP))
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
            shown = "creator", "profit", "bps", "used", "others", "vault", "left", "safe", "pays", "gain"
            print(i, {k: found[k] for k in shown if k in found},
                  {k: v for k, v in found["start"].items() if v != getattr(Start(), k)}, flush=True)


if __name__ == "__main__":
    main()
