#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3561_C3568/R3565
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3565-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/ShortService3565.olean" "$D/ShortService3565.lean"
python "$D/controls.py"
