#!/usr/bin/env bash
# Builds the programs inside WSL (Lake is slow on /mnt/c, so the sources are copied first).
#
#   wsl -e bash scripts/build.sh pad           programs/pad  -> build/percolean_pad.so
#   wsl -e bash scripts/build.sh pad mainnet   the same with the two keys of networks/mainnet.json -> build/mainnet/percolean_pad.so
#   wsl -e bash scripts/build.sh core          programs/core -> build/percolean_core.so
#   wsl -e bash scripts/build.sh proofs        checks every proof about the pad
#   wsl -e bash scripts/build.sh check         only type checks the pad
#
# With --certify the compiler checks that the machine code does what the Lean program says. Its checkers are proven correct in Lean and
# run as native code. That is what takes the time: 3 to 25 minutes for the pad and up to 35 for the core. It needs up to 6 GB of memory.
# If a check fails there is no .so.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
what="${1:-pad}" network="${2:-local}"
here="$(cd "$(dirname "$0")/.." && pwd)"
there="$HOME/percolean/programs"
out="$here/build"
[ "$network" = local ] || out="$out/$network"
case "$what" in core) project=core ;; *) project=pad ;; esac
mkdir -p "$there/$project" "$out"
# only what is ours: .lake holds the packages and what Lake built
rsync -rt --delete --exclude .lake --exclude build --exclude lake-manifest.json "$here/programs/$project/" "$there/$project/"
[ -f "$here/programs/$project/lake-manifest.json" ] && cp "$here/programs/$project/lake-manifest.json" "$there/$project/"
cd "$there/$project"
[ "$network" = local ] || python3 "$here/scripts/params.py" "$network" Pad/Params.lean
svm=.lake/packages/lean-svm/.lake/build/bin/lean-svm
paths=.lake/build/lib/lean
for p in .lake/packages/*/; do paths="$paths:${p}.lake/build/lib/lean"; done
mkdir -p build
case "$what" in
  core)
    lake build PercoleanCore
    LEAN_PATH="$paths" "$svm" build PercoleanCore Percolean.Core.program -o build/percolean_core.so --certify
    cp build/percolean_core.so "$out/" ;;
  pad)
    lake build Pad.Main
    LEAN_PATH="$paths" "$svm" build Pad.Main Pad.program -o build/percolean_pad.so --certify
    cp build/percolean_pad.so "$out/" ;;
  check) lake build Pad.Main ;;
  proofs) lake build Proofs ;;
  *) echo "core, pad, check or proofs" >&2; exit 2 ;;
esac
