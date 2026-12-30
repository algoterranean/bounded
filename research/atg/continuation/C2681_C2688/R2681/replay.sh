#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "${1:?exact original checkout with prior completed artifacts}"
test "$(git rev-parse HEAD)" = 9dcae6190db06a0a02c00733ce833d3fbb44f746
test -z "$(git status --porcelain)"
L="${2:?pinned Lean 4.37 binary}"
CORE="${3:?restored exact R2673 archive olean directory}"
CACHE="${4:?exact direct 1952-object cache extraction directory}"
(cd "$CORE"; sha256sum -c objects.sha256)
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:$CORE:$(pwd)/.lake/build/lib/lean:$(find "$CACHE" -path '*/build/lib/lean' | paste -sd:):$(find "$(pwd)/.lake/packages" -path '*/build/lib/lean' | paste -sd:)"
"$L" --version
cd "$HERE"
for MODULE in WeightedSupport2681 WeightedObject2681 OrdinaryTransfer2673 NumericDAG2673; do
  "$L" -o "$OUT/$MODULE.olean" "$MODULE.lean" | tee "$OUT/$MODULE.log"
done
python audit_logs.py "$OUT/WeightedSupport2681.log" "$OUT/WeightedObject2681.log" "$OUT/OrdinaryTransfer2673.log" "$OUT/NumericDAG2673.log"
python weighted_controls.py
