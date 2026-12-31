#!/usr/bin/env bash
set -euo pipefail
LEAN="$1"; DEPS="$2"; OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
cd "$(dirname "$0")"
for m in OpenTester3510 Quantifier3510 Comprehension3510 Arithmetic3510 Closure3510; do
  LEAN_PATH="$OUT:$DEPS" "$LEAN" -j1 -o "$OUT/$m.olean" "$m.lean"
done
