#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3593_C3600/R3597
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3597-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/RobustSchedule3597.olean" "$D/RobustSchedule3597.lean"
python "$D/controls.py"
