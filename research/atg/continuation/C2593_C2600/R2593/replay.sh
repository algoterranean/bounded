#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
ROOT=$PWD/research/atg/continuation; P=$ROOT/C2593_C2600/R2593; CACHE=$(mktemp -d)
trap 'rm -rf "$CACHE"' EXIT
export LEAN_PATH="$CACHE:$ROOT/C2513_C2520/L2517:$ROOT/C2521_C2528/L2525:$ROOT/C2529_C2536/L2533:$ROOT/C2569_C2576/L2573:$ROOT/C2537_C2544/L2541:$ROOT/C2545_C2552/L2549:$PWD/../recovered-cache/unpacked/seven-2417/olean:$(cat .replication/mathlib-restoration/lean-path.txt)"
L=../toolchains/lean-4.26.0-linux/bin/lean
"$L" -o "$CACHE/PAValuation2577.olean" "$ROOT/C2577_C2584/R2577/PAValuation2577.lean"
"$L" -o "$CACHE/EFNative2545.olean" "$ROOT/C2545_C2552/R2545/EFNative2545.lean"
for m in ArenaVal2585 ArenaPat2585 ArenaProof2585; do "$L" -o "$CACHE/$m.olean" "$ROOT/C2585_C2592/R2585/$m.lean"; done
for m in Fold2593 Raw2593 Assignment2593 Root2593 Recognizer2593; do "$L" -o "$CACHE/$m.olean" "$P/$m.lean"; done
python -u "$P/controls.py"
