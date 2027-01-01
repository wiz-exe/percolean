"""Every offset, size, tag, magic, constant and error number is the same in programs/pad/Pad/Layout.lean, tests/lib and SPEC.md, every
field of a record is at the same place in sdk/src/layout.ts, and the keys in Pad/Params.lean are those of networks/local.json.

    .venv/Scripts/python.exe tests/test_layout.py
"""
import json
import re
import sys
from dataclasses import astuple, fields
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solders.pubkey import Pubkey  # noqa: E402

from lib import core, pad  # noqa: E402
from lib.pad import SUPPLY, Coin, Config, ConfigTerms, Err, Op, Pad, Tier  # noqa: E402
from lib.raydium import AMM_CONFIG, AmmConfig, PoolState  # noqa: E402
from lib.tokens import SOL_MINT  # noqa: E402
from lib.world import ROOT  # noqa: E402
from lib.wrong import run  # noqa: E402

SPEC = (ROOT / "SPEC.md").read_text(encoding="utf-8")


def lean(file: str) -> dict[str, dict[str, int]]:
    """The numbers of a Lean file: {namespace: {name: value}}. The names outside of an inner namespace are in ""."""
    found, inside = {"": {}}, []
    for line in (ROOT / "programs/pad/Pad" / file).read_text(encoding="utf-8").splitlines():
        if m := re.match(r"namespace (\S+)", line):
            inside.append(m[1])
        elif re.match(r"end \S+", line):
            inside.pop()
        elif line.startswith("abbrev"):
            m = re.fullmatch(r"abbrev (\w+)\s*: UInt\d+ := (0x[0-9a-f]+|\d+)(?: */-.*-/)?", line)
            assert m, f"not understood: {line}"
            found.setdefault(inside[1] if len(inside) > 1 else "", {})[m[1]] = int(m[2], 0)
    assert not inside
    return found


LAYOUT = lean("Layout.lean")


def table(section: str) -> list[list[str]]:
    """The rows of the first table of a section of SPEC.md, without its head."""
    text = SPEC[re.search(rf"^#+ {re.escape(section)}", SPEC, re.M).end():]
    lines = [line.strip().strip("|") for line in re.search(r"^\|.*?(?=\n\n)", text, re.M | re.S)[0].splitlines()]
    return [[cell.strip() for cell in line.split("|")] for line in lines[2:]]


def spec_fields(section: str) -> tuple[dict[str, tuple[int, str]], int]:
    """{name: (offset, type)} of a record in SPEC 5, and its size. The rows must follow each other without a gap."""
    found, at = {}, 0
    for offset, kind, text in table(section):
        assert int(offset) == at, f"{section}: a gap in front of {offset}"
        if m := re.fullmatch(r"(\d+) bytes", kind):  # reserved, or never used
            at += int(m[1])
            continue
        many, unit = re.fullmatch(r"(?:(\d+) x )?(u64|key)", kind).groups()
        if m := re.match(r"tier (\d)", text):
            names = [f"tier{m[1]}.{f.name}" for f in fields(Tier)]
            assert text in (f"tier {m[1]}", f"tier {m[1]}: " + ", ".join(f.name for f in fields(Tier)))
        else:
            names = text.split(", ") if many else [{"bump of the hand": "hand_bump"}.get(text) or re.match(r"\w+", text)[0]]
        assert len(names) == int(many or 1), text
        for name in names:
            found[name] = at, unit
            at += dict(u64=8, key=32)[unit]
    return found, at


def snake(name: str) -> str:
    return re.sub(r"([A-Z])", r"_\1", name).lower()


def offsets(record: type) -> dict[str, int]:
    return {f.name: f.metadata["offset"] for f in fields(record) if "offset" in f.metadata}


def test_errors():
    from_lean = {name.upper(): number for name, number in LAYOUT["E"].items()}
    assert from_lean == {e.name: e.value for e in Err}
    assert [int(code) for code, _ in table("10. Errors")] == sorted(from_lean.values())
    return f"{len(from_lean)} numbers"


def test_ops():
    in_spec = {int(n): name for n, name, *_ in table("6. Instructions of the pad program")}
    assert in_spec == {op.value: op.name.lower() for op in Op}


def test_config():
    ours, (spec, size) = LAYOUT["Config"], spec_fields("5.2 Config")
    assert ours.pop("size") == Config.SIZE == size == 544
    assert ours.pop("magicValue") == Config.MAGIC == int.from_bytes(b"plconf01", "little")
    assert ours.pop("terms") == ours["x0"] == spec["x0"][0]
    assert ours.pop("fees") == spec["fee_bps"][0]
    assert ours.pop("tiers") == spec["tier0.im"][0]
    assert {snake(name): at for name, at in ours.items()} == offsets(Config)
    for name, at in offsets(Config).items():
        assert spec[name][0] == at, name
    # ConfigTerms.encode has the order of the account
    names = [f.name for f in fields(ConfigTerms) if f.name != "tiers"]
    names += [f"tier{i}.{f.name}" for i in range(3) for f in fields(Tier)]
    assert [spec[n][0] for n in names] == [248 + 8 * i for i in range(31)]
    terms = ConfigTerms(*range(1, 14), tiers=(Tier(*range(14, 20)), Tier(*range(20, 26)), Tier(*range(26, 32))))
    assert terms.encode() == b"".join(n.to_bytes(8, "little") for n in range(1, 32))


def test_coin():
    ours, (spec, size) = LAYOUT["Coin"], spec_fields("5.3 Coin account")
    assert ours.pop("size") == Coin.SIZE == size == 752
    assert ours.pop("magicValue") == Coin.MAGIC == int.from_bytes(b"plcoin01", "little")
    longer = dict(feeVault="fee_vault_bps", feeCreator="fee_creator_bps", spread="spread_bps", spreadCreator="spread_creator_bps",
                  spreadProtocol="spread_protocol_bps")
    named = {longer.get(name, snake(name)): at for name, at in ours.items()}
    assert named == offsets(Coin)
    answer = {name: named.pop(name) for name in ("header", "request", "answer_price", "answer_quantity")}
    assert answer == dict(header=0, request=8, answer_price=16, answer_quantity=24)  # SPEC calls them all "answer"
    assert {name: at for name, (at, _) in spec.items() if at >= 144} == named
    kinds = dict.fromkeys(answer, "u64") | {name: spec[name][1] for name in named}
    assert {f.name: f.metadata["kind"] for f in fields(Coin)} == kinds
    return f"{len(named)} fields"


def test_core_records():
    market = dict(status="status", maxMove="maxMoveBps", mark="markPrice", lastSlot="lastOracleSlot", kLong="kLong",
                  kShort="kShort", oiLong="oiLong", oiShort="oiShort", rawLong="rawBasisLong", rawShort="rawBasisShort",
                  pool="realizedPool", owed="totalPosPnl", buffer="bankruptcyBuffer", reward="rewardAccrued")
    ours, theirs = LAYOUT["Market"], offsets(core.Market)
    assert ours.pop("size") == core.Market.SIZE and ours.pop("magicValue") == int.from_bytes(core.Market.MAGIC, "little")
    assert ours == {name: theirs[field] for name, field in market.items()}

    ours, theirs, place = LAYOUT["Portfolio"], offsets(core.Portfolio), offsets(core.Position)
    assert ours.pop("size") == core.Portfolio.SIZE and ours.pop("magicValue") == int.from_bytes(core.Portfolio.MAGIC, "little")
    head = {name: ours.pop(name) for name in ("capital", "locked", "totalIm")}
    assert head == dict(capital=theirs["capital"], locked=theirs["totalLockedMm"], totalIm=theirs["totalIm"])
    first = core.Portfolio.HEADER
    assert ours == dict(active=first, side=first + place["side"], raw=first + place["rawBasis"], entryK=first + place["entryK"],
                        pnl=first + place["posPnl"])

    assert LAYOUT["Dex"] == dict(size=core.Dex.SIZE, nextMarketId=offsets(core.Dex)["nextMarketId"])
    assert LAYOUT[""]["tokenAmount"] == 64


def test_addresses():
    """The tags of Layout.lean lead to the addresses of tests/lib/pad.py, and SPEC 5.1 has the same tags and sizes."""
    program, core_id, mint, user, salt = (Pubkey.from_bytes(bytes([i]) * 32) for i in range(1, 6))
    pad = Pad(program, core_id)
    tags = {name[3:]: LAYOUT[""][name].to_bytes(4, "little") for name in LAYOUT[""] if name.startswith("tag")}

    def at(name: str, *keys: Pubkey) -> Pubkey:
        return Pubkey.find_program_address([tags[name], *map(bytes, keys)], program)[0]

    coin = pad.of(mint)
    ours = dict(Config=pad.config, Dex=pad.dex, Mint=pad.mint_of(user, bytes(salt)), Coin=coin.coin, CoinVault=coin.coin_vault,
                SolVault=coin.sol_vault, Hand=coin.hand, Market=coin.market, Maker=coin.maker, Portfolio=pad.portfolio_of(user),
                Mover=coin.mover, Pool=coin.pool)
    seeds = dict(Config=(), Dex=(), Mint=(user, salt), Portfolio=(user,))
    assert ours == {name: at(name, *seeds.get(name, (mint,))) for name in tags}

    names = {"config": "Config", "dex": "Dex", "mint": "Mint", "coin": "Coin", "coin vault": "CoinVault",
             "sol vault": "SolVault", "hand": "Hand", "market": "Market", "maker": "Maker", "portfolio of a user": "Portfolio",
             "mover": "Mover", "pool": "Pool"}
    sizes = {"config": Config.SIZE, "dex": core.Dex.SIZE, "core vault": 165, "mint": 82, "coin": Coin.SIZE, "coin vault": 165,
             "sol vault": 165, "market": core.Market.SIZE, "maker": core.Portfolio.SIZE,
             "portfolio of a user": core.Portfolio.SIZE, "pool": 637}
    rows = table("5.1 Addresses")
    assert {row[0] for row in rows} == {"core vault", *names}
    for account, seed, _, _, size in rows:
        if account == "core vault":
            assert seed.startswith('`"dvlt"`')
        else:
            assert seed.startswith(f'`"{tags[names[account]].decode()}"`'), account
        assert size == "" if account in ("hand", "mover") else int(size) == sizes[account], account
    return f"{len(tags)} tags"


def test_constants():
    """SPEC 3, the first configuration, is ConfigTerms(), and x0 follows its formula. The five constants of the program are there too."""
    assert LAYOUT[""]["supply"] == SUPPLY == 10**15
    ours = dict(firstMoney=pad.FIRST_MONEY, leastMargin=pad.LEAST_MARGIN, leastMove=pad.LEAST_MOVE, patience=pad.PATIENCE, pause=pad.PAUSE)
    assert ours == {name: LAYOUT[""][name] for name in ours}
    lines = re.findall(r"^\| ([a-z]+[A-Z]\w+|patience|pause) \| ([\d,]+) \|", SPEC, re.M)
    assert ours == {name: int(n.replace(",", "")) for name, n in lines}
    terms, spec = ConfigTerms(), {}
    for names, values, _ in table("3. Constants of the first configuration"):
        numbers = [eval(v.replace(",", "").replace("^", "**").replace(" ", "")) for v in re.split(r", (?=\d)", values)]
        spec |= zip(names.split(", "), numbers, strict=True)
    assert spec.pop("SUPPLY") == SUPPLY
    assert spec == {f.name: getattr(terms, f.name) for f in fields(terms) if f.name != "tiers"}
    assert terms.x0 == -(-80 * 10**9 * (terms.y0 - terms.sale) // terms.sale)
    tiers = SPEC[SPEC.index("**Tiers.**"):]
    rows = re.findall(r"^\| \d: .*$", tiers, re.M)
    assert [tuple(int(n.replace(",", "")) for n in row.split("|")[2:8]) for row in rows] == [astuple(t) for t in terms.tiers]


def test_sdk():
    """sdk/src/layout.ts knows every field of the records, and reads it where tests/lib does."""
    text = (ROOT / "sdk/src/layout.ts").read_text(encoding="utf-8")
    sizes = {name: int(size) for name, size in re.findall(r"^export const (\w+)_SIZE = (\d+);$", text, re.M)}
    places = {name: tuple(map(int, re.findall(r"\d+", row))) for name, row in re.findall(r"^const (\w+) = (\{.*\});$", text, re.M)}
    tables = {name: {field: (int(at), kind) for field, kind, at in re.findall(r'^  (\w+): \["(\w+)", (\d+)\],$', rows, re.M)}
              for name, rows in re.findall(r"^export const (\w+) = \{\n(.*?\n)\} as const;$", text, re.M | re.S)}

    config, coin, tier = ({snake(field): at for field, at in tables.pop(name).items()} for name in ("CONFIG", "COIN", "TIER"))
    first, size = places["TIERS"]
    tiers = {f"tier{i}.{name}": (first + size * i + at, kind) for i in range(3) for name, (at, kind) in tier.items()}
    assert config | tiers | {"magic": (0, "u64")} == spec_fields("5.2 Config")[0]
    assert coin | {"magic": (144, "u64")} == {f.name: (f.metadata["offset"], f.metadata["kind"]) for f in fields(Coin)}
    assert places["PLACES"] == (core.Portfolio.HEADER, core.Position.SIZE, core.Portfolio.PLACES)
    for name, record in dict(DEX=core.Dex, MARKET=core.Market, PORTFOLIO=core.Portfolio, POSITION=core.Position).items():
        assert tables[name] == {f.name: (f.metadata["offset"], f.metadata["kind"]) for f in fields(record) if f.metadata}, name
    records = dict(CONFIG=Config, COIN=Coin, DEX=core.Dex, MARKET=core.Market, PORTFOLIO=core.Portfolio, POOL=PoolState)
    assert sizes == {"TOKEN_ACCOUNT": 165} | {name: record.SIZE for name, record in records.items()}
    return f"{len(config) + len(tiers) + len(coin) + sum(map(len, tables.values()))} fields"


def test_other_programs():
    """Layout.lean has the mint of wrapped SOL and the program of Raydium as four words each, and what a pool there costs."""
    def key(space: str, name: str) -> Pubkey:
        return Pubkey.from_bytes(b"".join(LAYOUT[space][f"{name}{i}"].to_bytes(8, "little") for i in range(4)))

    raydium = LAYOUT["Raydium"]
    assert (key("Sol", "mint"), key("Raydium", "id")) == (SOL_MINT, pad.RAYDIUM)
    assert (raydium["configSize"], raydium["newPool"]) == (AmmConfig.SIZE, offsets(AmmConfig)["new_pool"])
    assert raydium["bytes"] == pad.POOL_BYTES + 5 * 128  # the rent counts 128 for the first of the six
    assert str(AMM_CONFIG) in SPEC


def test_network():
    words = lean("Params.lean")[""]
    network = json.loads((ROOT / "networks/local.json").read_text(encoding="utf-8"))
    for name in "core", "admin":
        key = b"".join(words[f"{name}{i}"].to_bytes(8, "little") for i in range(4))
        assert str(Pubkey.from_bytes(key)) == network[name], name
        assert network[name] in (ROOT / "programs/pad/Pad/Params.lean").read_text(encoding="utf-8")
    assert len(words) == 8


if __name__ == "__main__":
    run(globals())
