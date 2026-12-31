#!/bin/bash
set -euo pipefail
# LEAN_PATH must contain exact verified existing role/historical/Mathlib
# prerequisites; use pinned Lean 4.26.0.
LEAN=$1
OUT=$2
mkdir -p "$OUT"
here=$(cd "$(dirname "$0")";pwd)
export LEAN_PATH="$OUT:$LEAN_PATH"
for m in ComposeSyntax3622 NoGuardProof3622 TimeFootprint3622 DeferredSyntax3622 DeferredProof3622 CheckLawProof3622; do
  "$LEAN" -j1 -M2000 -s8192 -o "$OUT/$m.olean" "$here/$m.lean"
done
