#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "${1:?exact pinned original checkout with Lake build artifacts}"
test "$(git rev-parse HEAD)" = 9dcae6190db06a0a02c00733ce833d3fbb44f746
test -z "$(git status --porcelain)"
L="${2:?Lean 4.37 binary}"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:$(pwd)/.lake/build/lib/lean:${3:+$3:}$(find "$(pwd)/.lake/packages" -path '*/build/lib/lean' | paste -sd:)"
"$L" --version
cd "$HERE"
for MODULE in SharedSupport2665 ObjectSupport2665 GraphTransfer2673; do
  "$L" -o "$OUT/$MODULE.olean" "$MODULE.lean" | tee "$OUT/$MODULE.log"
done
python audit_logs.py "$OUT/SharedSupport2665.log" "$OUT/ObjectSupport2665.log" "$OUT/GraphTransfer2673.log"
python controls.py
python graph_controls.py
