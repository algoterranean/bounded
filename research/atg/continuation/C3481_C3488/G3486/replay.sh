#!/usr/bin/env bash
set -euo pipefail
LEAN="$1"; DEPS="$2"; OUT="$(mktemp -d)"
cd "$(dirname "$0")"
for m in FullMagnitude3486 RecordBounds3486 PaidTransport3486 MagnitudeD3486 MagnitudeSyntax3486 ExactInvariance3486; do
  LEAN_PATH="$OUT:$DEPS" "$LEAN" -j1 -o "$OUT/$m.olean" "$m.lean"
done
