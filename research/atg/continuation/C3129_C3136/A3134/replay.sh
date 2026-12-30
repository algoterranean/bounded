#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3129_C3136/A3134
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
L=../toolchains/lean-4.26.0-linux/bin/lean
export LEAN_PATH="$T:$PWD/../recovered-cache/unpacked/seven-2417/olean"
"$L" -j1 -o "$T/Core3086.olean" research/atg/continuation/C3081_C3088/A3086/Core3086.lean
"$L" -j1 -o "$T/Fallback3094.olean" research/atg/continuation/C3089_C3096/A3094/Fallback3094.lean
"$L" -j1 -o "$T/Product3126.olean" research/atg/continuation/C3121_C3128/A3126/Product3126.lean
"$L" -j1 -o "$T/Stages3134.olean" "$D/Stages3134.lean"
"$L" -j1 "$D/DP3134.lean"
"$L" -j1 "$D/Actual3134.lean"
python "$D/controls.py"
