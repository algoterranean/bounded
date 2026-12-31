#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3601_C3608/R3605
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3605-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/AdvicePath3605.olean" "$D/AdvicePath3605.lean"
python "$D/controls.py"
