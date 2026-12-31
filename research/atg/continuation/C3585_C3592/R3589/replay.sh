#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3585_C3592/R3589
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3589-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/ComponentLift3589.olean" "$D/ComponentLift3589.lean"
python "$D/controls.py"
