#!/usr/bin/env bash
set -euo pipefail
LEAN="$1"; DEPS="$2"; OUT="$(mktemp -d)"
cd "$(dirname "$0")"
for m in Header3462 RankLex3462 Local3462 RankUnique3462 Live3462 History3462 RowInduct3462 Terminal3462 LiteralTerm3462; do
  LEAN_PATH="$OUT:$DEPS" "$LEAN" -j1 -o "$OUT/$m.olean" "$m.lean"
done
