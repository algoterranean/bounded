#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; ROLE="$PWD"; REPO=$(git rev-parse --show-toplevel)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
L="$REPO/../toolchains/lean-4.26.0-linux/bin/lean"
cd "$REPO"
"$L" -o "$T/NativeERSound2537.olean" "$REPO/research/atg/continuation/C2537_C2544/R2537/NativeERSound2537.lean" >/dev/null
LEAN_PATH="$T" "$L" "$ROLE/Virtual3310.lean"
python -u "$ROLE/controls.py"
