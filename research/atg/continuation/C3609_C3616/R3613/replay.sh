#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3609_C3616/R3613
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3613-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/FalseNODiagonal3613.olean" "$D/FalseNODiagonal3613.lean"
python "$D/controls.py"
