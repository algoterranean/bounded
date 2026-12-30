#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "${1:?exact original checkout with prior completed artifacts}"
test "$(git rev-parse HEAD)" = 9dcae6190db06a0a02c00733ce833d3fbb44f746
test -z "$(git status --porcelain)"
L="${2:?pinned Lean 4.37 binary}"
CACHE="${3:?exact direct 1952-object cache extraction directory}"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:$(pwd)/.lake/build/lib/lean:$(find "$CACHE" -path '*/build/lib/lean' | paste -sd:):$(find "$(pwd)/.lake/packages" -path '*/build/lib/lean' | paste -sd:)"
"$L" --version
cd "$HERE"
for MODULE in PrefixPad2689 PrefixBoard2689 PrefixWitness2689 PrefixGuard2689 PrefixObject2689; do
  "$L" -o "$OUT/$MODULE.olean" "$MODULE.lean" | tee "$OUT/$MODULE.log"
done
python audit_logs.py "$OUT/PrefixPad2689.log" "$OUT/PrefixBoard2689.log" "$OUT/PrefixWitness2689.log" "$OUT/PrefixGuard2689.log" "$OUT/PrefixObject2689.log"
python controls.py
