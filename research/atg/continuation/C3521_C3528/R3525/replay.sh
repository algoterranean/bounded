#!/usr/bin/env bash
set -euo pipefail
E=research/atg/continuation/C3521_C3528/R3525
P=research/atg/continuation/C3513_C3520/R3517
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3525-replay.XXXXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/Boundary3517.olean" "$P/Boundary3517.lean"
LEAN_PATH="$T" "$L" -j1 -o "$T/Pair3525.olean" "$E/Pair3525.lean"
python "$E/controls.py"
