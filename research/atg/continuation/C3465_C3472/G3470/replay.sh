#!/usr/bin/env bash
set -euo pipefail
LEAN="$1"; DEPS="$2"; OUT="$(mktemp -d)"
cd "$(dirname "$0")"
for m in GenericCook3470 ParamCook3470 ValWidth3470 SourceGraph3470 BlockPack3470 GraphCook3470 FinalCook3470; do
  LEAN_PATH="$OUT:$DEPS" "$LEAN" -j1 -o "$OUT/$m.olean" "$m.lean"
done
