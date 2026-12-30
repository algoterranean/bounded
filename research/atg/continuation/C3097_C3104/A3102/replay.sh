#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3097_C3104/A3102
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
L=../toolchains/lean-4.26.0-linux/bin/lean
export LEAN_PATH="$T"
"$L" -j1 -o "$T/PaperII.olean" research/atg/formalization/PaperII.lean
"$L" -j1 -o "$T/Rank3036.olean" research/atg/continuation/C3033_C3040/G3036/Rank3036.lean
"$L" -j1 -o "$T/Core3086.olean" research/atg/continuation/C3081_C3088/A3086/Core3086.lean
"$L" -j1 -o "$T/Fallback3094.olean" research/atg/continuation/C3089_C3096/A3094/Fallback3094.lean
"$L" -j1 -o "$T/Affine3102.olean" "$D/Affine3102.lean"
"$L" -j1 "$D/Matrix3102.lean"
"$L" -j1 "$D/Source3102.lean"
python "$D/controls.py"
