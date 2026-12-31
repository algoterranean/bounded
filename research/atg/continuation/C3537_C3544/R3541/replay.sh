#!/usr/bin/env bash
set -euo pipefail
E=research/atg/continuation/C3537_C3544/R3541
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3541-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/Stage3541.olean" "$E/Stage3541.lean"
python "$E/controls.py"
