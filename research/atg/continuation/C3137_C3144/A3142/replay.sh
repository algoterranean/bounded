#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3137_C3144/A3142
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
L=../toolchains/lean-4.26.0-linux/bin/lean
export LEAN_PATH="$T:$PWD/../recovered-cache/unpacked/seven-2417/olean"
"$L" -j1 -o "$T/Core3086.olean" research/atg/continuation/C3081_C3088/A3086/Core3086.lean
"$L" -j1 -o "$T/Fallback3094.olean" research/atg/continuation/C3089_C3096/A3094/Fallback3094.lean
"$L" -j1 -o "$T/Quotient3142.olean" "$D/Quotient3142.lean"
"$L" -j1 "$D/RawSummary3142.lean"
"$L" -j1 "$D/Actual3142.lean"
python "$D/controls.py"
