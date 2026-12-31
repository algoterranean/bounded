#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3617_C3624/R3621
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3621-replay.XXXX)
trap 'rm -rf "$T"' EXIT
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
export LEAN_PATH="$T:$PWD/research/atg/continuation/C3609_C3616/ROOT3615:$M"
"$L" -j1 -o "$T/VectorPC3621.olean" "$D/VectorPC3621.lean"
"$L" -j1 -o "$T/AlgebraOps3621.olean" "$D/AlgebraOps3621.lean"
python "$D/controls.py"
