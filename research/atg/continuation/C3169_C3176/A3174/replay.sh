#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3169_C3176/A3174
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
L=../toolchains/lean-4.26.0-linux/bin/lean
export LEAN_PATH="$TMP:$H"
"$L" -o "$TMP/Frontier3174.olean" "$D/Frontier3174.lean"
"$L" "$D/Actual3174.lean"
"$L" -o "$TMP/Reclock3166.olean" research/atg/continuation/C3161_C3168/A3166/Reclock3166.lean
"$L" "$D/Clock3174.lean"
python -u "$D/controls.py"
