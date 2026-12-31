#!/bin/bash
set -euo pipefail
# LEAN_PATH must contain exact verified prerequisite roles, historical
# archive and pinned Mathlib; Lean 4.26.0.
LEAN=$1
OUT=$2
mkdir -p "$OUT"
here=$(cd "$(dirname "$0")";pwd)
export LEAN_PATH="$OUT:$LEAN_PATH"
for m in BoundarySelect3614 BoundaryPIND3614 ProofTransport3614 SharpSuccessor3614; do
  "$LEAN" -j1 -M2000 -s8192 -o "$OUT/$m.olean" "$here/$m.lean"
done
python "$here/controls.py"
python "$here/successor_controls.py"
