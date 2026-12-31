#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3569_C3576/R3573
L=../toolchains/lean-4.26.0-linux/bin/lean
T=$(mktemp -d /tmp/r3573-replay.XXXX)
trap 'rm -rf "$T"' EXIT
"$L" -j1 -o "$T/LastFresh3573.olean" "$D/LastFresh3573.lean"
python "$D/controls.py"
