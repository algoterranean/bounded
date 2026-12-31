#!/bin/bash
set -euo pipefail
# Exact verified historical/role/Mathlib prerequisites in LEAN_PATH.
LEAN=$1
OUT=$2
mkdir -p "$OUT"
here=$(cd "$(dirname "$0")";pwd)
export LEAN_PATH="$OUT:$LEAN_PATH"
for m in ChoiceGuard3646 NoHit3646 LengthInd3646 LengthArithmetic3646; do
  "$LEAN" -j1 -M2000 -s8192 -o "$OUT/$m.olean" "$here/$m.lean"
done
