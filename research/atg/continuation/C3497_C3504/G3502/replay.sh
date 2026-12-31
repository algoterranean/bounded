#!/usr/bin/env bash
set -euo pipefail
LEAN="$1"; DEPS="$2"; OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
cd "$(dirname "$0")"
for m in ClockPrefix3502 Append3502 PrefixTotal3502 CompareCore3502 RowCompare3502 ClockChange3502 BaseSyntax3502; do
  LEAN_PATH="$OUT:$DEPS" "$LEAN" -j1 -o "$OUT/$m.olean" "$m.lean"
done
python controls.py
