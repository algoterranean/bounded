#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3265_C3272/A3270
T=$(mktemp -d /tmp/a3270-replay.XXXXXX)
trap 'rm -rf "$T"' EXIT
L=../toolchains/lean-4.26.0-linux/bin/lean
"$L" -o "$T/NativeERSound2537.olean" research/atg/continuation/C2537_C2544/R2537/NativeERSound2537.lean
LEAN_PATH="$T" "$L" "$D/MapER3270.lean"
python -u "$D/controls.py"
