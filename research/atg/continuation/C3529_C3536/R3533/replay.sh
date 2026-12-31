#!/usr/bin/env bash
set -euo pipefail
E=research/atg/continuation/C3529_C3536/R3533
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3533-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/ClockScale3533.olean" "$E/ClockScale3533.lean"
python "$E/controls.py"
