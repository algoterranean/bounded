#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "${1:?exact original checkout with completed artifacts}"
test "$(git rev-parse HEAD)" = 9dcae6190db06a0a02c00733ce833d3fbb44f746
test -z "$(git status --porcelain)"
L="${2:?Lean 4.37 binary}"
CACHE="${3:?exact direct 1952-object cache extraction directory}"
CORE="${4:?exact R2689 checked object archive directory}"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:$CORE:$(pwd)/.lake/build/lib/lean:$(find "$CACHE" -path '*/build/lib/lean' | paste -sd:):$(find "$(pwd)/.lake/packages" -path '*/build/lib/lean' | paste -sd:)"
"$L" --version
cd "$HERE"
for MODULE in PrefixObject2689 AdaptivePrefix2697 Swap2697 SwapGraph2697 SwapObject2697; do
  "$L" -o "$OUT/$MODULE.olean" "$MODULE.lean" | tee "$OUT/$MODULE.log"
done
python audit_logs.py "$OUT/PrefixObject2689.log" "$OUT/AdaptivePrefix2697.log" "$OUT/Swap2697.log" "$OUT/SwapGraph2697.log" "$OUT/SwapObject2697.log"
python controls.py
