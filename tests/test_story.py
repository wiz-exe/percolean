"""The whole story with both real programs: launch, spot, deposit, long, short, price moves, close, withdraw.

    .venv/Scripts/python.exe tests/test_story.py
"""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from lib.keeper import follow  # noqa: E402
from lib.pad import Err, Event  # noqa: E402
from lib.world import SOL, World  # noqa: E402


def sol(n: int) -> str:
    return f"{n / SOL:,.5f}"


def show(w: World, mint, what: str, reply=None) -> None:
    coin, m, p, vault = w.coin(mint), w.market(mint), w.maker(mint), w.tokens(w.places(mint).sol_vault)
    print(f"{what:34} price {coin.x * 10**10 // coin.y:>9} mark {m.markPrice:>9} x {sol(coin.x):>10} vault {sol(vault):>10} "
          f"maker {sol(p.money):>9} buffer {sol(m.bankruptcyBuffer):>8} longs {coin.longs / 100:>9,.0f} shorts {coin.shorts / 100:>9,.0f}"
          + (f"  {reply.units:,} CU {reply.size} B" if reply else ""))


def story(tier: int) -> None:
    w = World()
    ann, ben, cat = w.user(50), w.user(50), w.user(200)
    mint = w.launch(ann, tier)
    show(w, mint, f"launch, tier {tier}")
    r = w.buy(ann, mint, 2 * SOL)
    show(w, mint, "ann buys for 2 SOL", r)
    w.next()
    r = w.tend(mint)
    show(w, mint, "tend", r)
    r = w.deposit(ben, SOL)
    print("deposit", r.units, "CU")
    r = w.long(ben, mint, 1_000_000)
    show(w, mint, "ben goes long", r)
    print("   filled", [(e[0] / 100, e[1]) for e in r.of(Event.PERP_BUY)], "position", w.position(ben, mint) / 100,
          "equity", sol(w.equity(ben)))
    for i in range(12):
        w.next(3)
        w.buy(cat, mint, SOL)
        r = w.tend(mint)
    show(w, mint, "cat buys 12 times", r)
    w.refresh(ben)
    print("   ben's equity", sol(w.equity(ben)))
    w.deposit(cat, 2 * SOL)
    w.short(cat, mint, 1_000_000, fails=Err.FAR)
    print("   cat's short has to wait for", follow(w, mint), "prices")
    r = w.short(cat, mint, 1_000_000)
    show(w, mint, "cat goes short", r)
    print("   filled", [(e[0] / 100, e[1]) for e in r.of(Event.PERP_SELL)], "position", w.position(cat, mint) / 100)
    r = w.close(ben, mint)
    show(w, mint, "ben closes", r)
    w.next()
    r = w.sell(cat, mint, w.tokens(cat.coins[mint]) // 2)
    show(w, mint, "cat sells half", r)
    for i in range(20):
        w.next(3)
        r = w.tend(mint)
    show(w, mint, "20 tends", r)
    r = w.close(cat, mint)
    show(w, mint, "cat closes", r)
    for u, name in ((ben, "ben"), (cat, "cat")):
        w.refresh(u)
        w.withdraw(u, w.portfolio(u).withdrawable)
        print("  ", name, "has", sol(w.sol(u)), "left in Core", sol(w.portfolio(u).money))
    assert w.coin(mint).longs == 0 and w.coin(mint).shorts == 0


if __name__ == "__main__":
    for tier in (1, 0, 2):
        story(tier)
        print()
