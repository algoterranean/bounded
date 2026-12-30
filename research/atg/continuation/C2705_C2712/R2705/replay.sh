#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "${1:?exact original checkout with completed artifacts}"
test "$(git rev-parse HEAD)" = 9dcae6190db06a0a02c00733ce833d3fbb44f746
test -z "$(git status --porcelain)"
L="${2:?Lean 4.37 binary}"
CACHE="${3:?exact 1952-object cache extraction directory}"
R89="${4:?exact R2689 checked archive directory}"
R97="${5:?exact R2697 checked archive directory}"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:$R97:$R89:$(pwd)/.lake/build/lib/lean:$(find "$CACHE" -path '*/build/lib/lean' | paste -sd:):$(find "$(pwd)/.lake/packages" -path '*/build/lib/lean' | paste -sd:)"
"$L" --version
cd "$HERE"
for MODULE in FiniteSwap2705 Allocate2705 Uniform2705; do
  "$L" -o "$OUT/$MODULE.olean" "$MODULE.lean" | tee "$OUT/$MODULE.log"
  if grep -E 'sorryAx|error:' "$OUT/$MODULE.log"; then exit 1; fi
done
python controls.py
