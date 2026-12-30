#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3017_C3024/A3022
OUT=${OUT:-/tmp/a3022-replay}; mkdir -p "$OUT"
source "$D/env.sh"
P=research/atg/continuation/C2441_C2448/L2445
for mod in IOUSNativeCore2445 IOUSLiteral2445 IOUSActualModel2445; do "$L" -j1 -o "$OUT/$mod.olean" "$P/$mod.lean"; done
P=research/atg/continuation/C2417_C2424/D2418
"$L" -j1 -o "$OUT/PaperIIBinarySourceSharpSlim2418.olean" "$P/PaperIIBinarySourceSharpSlim2418.lean"
P=research/atg/continuation/C2441_C2448/A2446
for mod in NativeBounded2446 IOUSStrictCook2446; do "$L" -j1 -o "$OUT/$mod.olean" "$P/$mod.lean"; done
for mod in "$@"; do "$L" -j1 -o "$OUT/$mod.olean" "$D/$mod.lean"; done
