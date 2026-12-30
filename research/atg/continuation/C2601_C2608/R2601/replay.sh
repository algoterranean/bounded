#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
ROOT=$PWD/research/atg/continuation; P=$ROOT/C2601_C2608/R2601; CACHE=$(mktemp -d)
trap 'rm -rf "$CACHE"' EXIT
export LEAN_PATH="$CACHE:$ROOT/C2513_C2520/L2517:$ROOT/C2521_C2528/L2525:$PWD/../recovered-cache/unpacked/seven-2417/olean:$(cat .replication/mathlib-restoration/lean-path.txt)"
L=../toolchains/lean-4.26.0-linux/bin/lean
"$L" -o "$CACHE/PAValuation2577.olean" "$ROOT/C2577_C2584/R2577/PAValuation2577.lean"
"$L" -o "$CACHE/ArenaVal2585.olean" "$ROOT/C2585_C2592/R2585/ArenaVal2585.lean"
for m in HalfLocal2601 BitLocal2601 Payload2601 PayloadUnique2601 WireNat2601 WireLit2601 Counted2601 ArenaRows2601; do
 "$L" -o "$CACHE/$m.olean" "$P/$m.lean"
done
python -u "$P/controls.py"
