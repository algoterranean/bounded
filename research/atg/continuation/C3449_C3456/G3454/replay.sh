#!/usr/bin/env bash
set -euo pipefail
# From role directory: pass explicit LEAN and dependency LEAN_PATH.
LEAN="$1"; DEPS="$2"; OUT="$(mktemp -d)"
cd "$(dirname "$0")"
for m in SharpNormalize3454 Budget3454 PaidCarrier3454 LengthInduct3454 RankInduct3454 RankTransfer3454 RankModel3454; do
  LEAN_PATH="$OUT:$DEPS" "$LEAN" -j1 -o "$OUT/$m.olean" "$m.lean"
done
