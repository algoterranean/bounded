#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$HERE/../.." && pwd)
L="${1:?Lean 4.26 binary}"
ARCHIVE="${2:?checked original archive directory}"
CACHE="${3:?official Mathlib package tree}"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:$ARCHIVE:$(find "$CACHE" -path '*/build/lib/lean' | paste -sd:)"
check() {
 cd "$1"
 "$L" -o "$OUT/$2.olean" "$2.lean" | tee "$OUT/$2.log"
 if grep -E 'sorryAx|error:' "$OUT/$2.log"; then exit 1; fi
}
check "$P/C2633_C2640/G2636" Adaptive2636
check "$P/C2641_C2648/G2644" Demand2644
check "$P/C2649_C2656/G2652" Reuse2652
check "$P/C2649_C2656/G2652" Native2652
for m in ErrorMasks2713 VolumeBound2713 Prediction2713 Menu2713 NativePred2713; do check "$HERE" "$m"; done
cd "$HERE"; python controls.py
