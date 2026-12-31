#!/usr/bin/env bash
set -euo pipefail
LEAN="$1"; DEPS="$2"; OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
cd "$(dirname "$0")"
for m in CapSelect3518 ClockOutput3518 ModelTerms3518 ClockLaws3518; do
  LEAN_PATH="$OUT:$DEPS" "$LEAN" -j1 -o "$OUT/$m.olean" "$m.lean"
done
python controls.py
