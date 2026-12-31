#!/bin/bash
set -euo pipefail
# LEAN_PATH must contain verified historical/role/mathlib prerequisites.
LEAN=$1
OUT=$2
mkdir -p "$OUT"
here=$(cd "$(dirname "$0")";pwd)
export LEAN_PATH="$OUT:$LEAN_PATH"
for m in BareLogic3630 BareArithmetic3630 ZeroTest3630 TesterGate3630; do
  "$LEAN" -j1 -M2000 -s8192 -o "$OUT/$m.olean" "$here/$m.lean"
done
