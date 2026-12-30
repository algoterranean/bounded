#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3089_C3096/A3094
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
L=../toolchains/lean-4.26.0-linux/bin/lean
export LEAN_PATH="$T:$PWD/../recovered-cache/unpacked/seven-2417/olean"
"$L" -j1 -o "$T/Core3086.olean" research/atg/continuation/C3081_C3088/A3086/Core3086.lean
"$L" -j1 "$D/Fallback3094.lean"
python "$D/controls.py"
