#!/usr/bin/env bash
set -euo pipefail
LEAN="$1"; DEPS="$2"; OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
cd "$(dirname "$0")"
for m in ClockRect3494 ClockPad3494 UpTo3494 Signed3494 ClockCrop3494 ReceiptMatrix3494 MinimalSyntax3494; do
  LEAN_PATH="$OUT:$DEPS" "$LEAN" -j1 -o "$OUT/$m.olean" "$m.lean"
done
python controls.py
