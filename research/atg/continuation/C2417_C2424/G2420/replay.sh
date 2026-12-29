#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
LEAN_BIN="${LEAN_BIN:-lean}"
for name in PIND Collection Sharp Normalize Sigma; do
    "$LEAN_BIN" -o "$name.olean" "$name.lean" > "${name,,}.log" 2>&1
done
if grep -q 'sorryAx' *.log; then echo 'unexpected sorryAx'; exit 1; fi
