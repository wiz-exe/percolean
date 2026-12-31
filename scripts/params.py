"""Writes programs/pad/Pad/Params.lean from networks/<name>.json: the two keys that are fixed in the build. With a second word it writes
another file.

    python scripts/params.py local
"""
import json, pathlib, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def key(text: str) -> bytes:
    n = 0
    for c in text:
        n = n * 58 + ALPHABET.index(c)
    raw = n.to_bytes(32, "big")
    assert len(text) - len(text.lstrip("1")) == len(raw) - len(raw.lstrip(b"\0")), f"not a key: {text}"
    return raw


def words(raw: bytes) -> list[str]:
    return [f"0x{int.from_bytes(raw[i:i + 8], 'little'):016x}" for i in range(0, 32, 8)]


def main(name: str, path: str) -> None:
    net = json.loads((ROOT / "networks" / f"{name}.json").read_text(encoding="utf-8"))
    out = [f"/-! Written by `scripts/params.py {name}`. Do not edit. -/", "namespace Pad.Params", ""]
    for what, doc in (("core", "The Percolator Core program that this build works with"), ("admin", "The key that may make the config")):
        out.append(f"/-! {doc}: `{net[what]}`. -/")
        out += [f"abbrev {what}{i} : UInt64 := {w}" for i, w in enumerate(words(key(net[what])))]
        out.append("")
    out += ["end Pad.Params", ""]
    pathlib.Path(path).write_text("\n".join(out), encoding="utf-8", newline="\n")
    print(f"Params.lean: core {net['core']}, admin {net['admin']}")


if __name__ == "__main__":
    main(*(sys.argv[1:] + ["local", ROOT / "programs/pad/Pad/Params.lean"][len(sys.argv) - 1:]))
