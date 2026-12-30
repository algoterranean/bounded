#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3113_C3120/A3118
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
L=../toolchains/lean-4.26.0-linux/bin/lean
export LEAN_PATH="$T:$PWD/../recovered-cache/unpacked/seven-2417/olean"
"$L" -j1 -o "$T/Rank3036.olean" research/atg/continuation/C3033_C3040/G3036/Rank3036.lean
"$L" -j1 -o "$T/Core3086.olean" research/atg/continuation/C3081_C3088/A3086/Core3086.lean
"$L" -j1 -o "$T/Fallback3094.olean" research/atg/continuation/C3089_C3096/A3094/Fallback3094.lean
"$L" -j1 -o "$T/Affine3102.olean" research/atg/continuation/C3097_C3104/A3102/Affine3102.lean
"$L" -j1 -o "$T/Closure3110.olean" research/atg/continuation/C3105_C3112/A3110/Closure3110.lean
"$L" -j1 -o "$T/Reach3118.olean" "$D/Reach3118.lean"
"$L" -j1 "$D/AffineMin3118.lean"
"$L" -j1 "$D/Actual3118.lean"
python "$D/controls.py"
