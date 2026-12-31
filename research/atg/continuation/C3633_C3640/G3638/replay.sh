#!/bin/bash
set -euo pipefail
# Exact prerequisite roles / historical archive / pinned Mathlib in LEAN_PATH.
LEAN=$1
OUT=$2
mkdir -p "$OUT"
here=$(cd "$(dirname "$0")";pwd)
export LEAN_PATH="$OUT:$LEAN_PATH"
for m in OverflowModel3638 SelectBase3638 SelectStep3638 AltSelect3638; do
  "$LEAN" -j1 -M2000 -s8192 -o "$OUT/$m.olean" "$here/$m.lean"
done
