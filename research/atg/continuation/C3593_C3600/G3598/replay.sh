#!/bin/bash
set -euo pipefail
# Supply the exact existing role/historical/compiler/Mathlib LEAN_PATH;
# use Lean 4.26.0. Isolated output retains actual prerequisite objects.
LEAN=$1
OUT=$2
mkdir -p "$OUT"
here=$(cd "$(dirname "$0")";pwd)
export LEAN_PATH="$OUT:$LEAN_PATH"
for m in PaidFiber3598 PaidFiberModel3598; do
  "$LEAN" -j1 -M2000 -s8192 -o "$OUT/$m.olean" "$here/$m.lean"
done
python "$here/controls.py"
