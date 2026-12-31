#!/usr/bin/env bash
set -euo pipefail
E=research/atg/continuation/C3545_C3552/R3549
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3549-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/Oracle3549.olean" "$E/Oracle3549.lean"
python "$E/controls.py"
