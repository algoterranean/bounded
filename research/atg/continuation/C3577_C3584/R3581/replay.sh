#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3577_C3584/R3581
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3581-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/Isolation3581.olean" "$D/Isolation3581.lean"
python "$D/controls.py"
