#!/usr/bin/env bash
set -euo pipefail
LEAN="$1"; DEPS="$2"; OUT="$(mktemp -d)"
cd "$(dirname "$0")"
for m in TrimSyntax3478 TrimProjection3478 FixedWitness3478 VariableGraph3478 ActualCap3478; do
  LEAN_PATH="$OUT:$DEPS" "$LEAN" -j1 -o "$OUT/$m.olean" "$m.lean"
done
