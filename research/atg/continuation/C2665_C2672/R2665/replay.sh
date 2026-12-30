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
"$L" -o "$OUT/SharedSupport2665.olean" "$HERE/SharedSupport2665.lean"
"$L" "$HERE/ObjectSupport2665.lean"
