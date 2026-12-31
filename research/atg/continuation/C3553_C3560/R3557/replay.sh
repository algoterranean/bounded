#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3553_C3560/R3557
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3557-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/SquareSchedule3557.olean" "$D/SquareSchedule3557.lean"
python "$D/controls.py"
