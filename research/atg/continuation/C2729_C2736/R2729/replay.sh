#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
L="${1:?Lean 4.26 binary}"
ARCHIVE="${2:?checked original archive directory}"
CACHE="${3:?official Mathlib package tree}"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:$ARCHIVE:$(find "$CACHE" -path '*/build/lib/lean' | paste -sd:)"
cd "$HERE"
for m in WindowLabel2729 FieldDesign2729 WindowDesign2729 PrimeWindow2729; do
 "$L" -o "$OUT/$m.olean" "$m.lean" | tee "$OUT/$m.log"
 if grep -E 'sorryAx|error:' "$OUT/$m.log"; then exit 1; fi
done
python controls.py
