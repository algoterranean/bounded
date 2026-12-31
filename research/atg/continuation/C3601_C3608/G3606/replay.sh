#!/bin/bash
set -euo pipefail
# Supply exact previously verified role/historical/compiler/mathlib paths.
LEAN=$1
OUT=$2
mkdir -p "$OUT"
here=$(cd "$(dirname "$0")";pwd)
export LEAN_PATH="$OUT:$LEAN_PATH"
for m in PaidChallenge3606 PaidCheckModel3606 PaidSplit3606 PaidFailure3606 PaidLocalLaws3606; do
  "$LEAN" -j1 -M2000 -s8192 -o "$OUT/$m.olean" "$here/$m.lean"
done
python "$here/controls.py"
