"""`open` must not take a stranger as the owner of the vault's portfolio.

The hand signs for that portfolio in Core. If `open` accepted any signer in its place, the stranger would own the money
that `tend` later sends there.
"""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.instruction import AccountMeta, Instruction  # noqa: E402

from lib.pad import Err  # noqa: E402
from lib.world import World  # noqa: E402


def test_open_with_another_hand():
    w = World()
    ann, eve = w.user(100), w.user(100)
    mint = w.launch(ann, market=False)
    good = w.pad.open(eve.id, mint)
    helper = w.user(0)
    metas = list(good.accounts)
    metas[6] = AccountMeta(helper.id, True, False)
    w.send([Instruction(good.program_id, bytes(good.data), metas)], [eve.key, helper.key], fails=Err.ADDRESS)
    w.send([good], [eve.key])
    assert w.maker(mint).owner == w.places(mint).hand


if __name__ == "__main__":
    test_open_with_another_hand()
    print("ok")
