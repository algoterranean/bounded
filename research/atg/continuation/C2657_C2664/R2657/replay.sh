#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "${1:?candidate checkout at exact pin with completed Lake artifacts}"
test "$(git rev-parse HEAD)" = "$(cat "$HERE/source-pin.txt")"
test -z "$(git status --porcelain)"
sha256sum -c "$HERE/original-source.sha256"
export LEAN_PATH="$(pwd)/.lake/build/lib/lean:$(find "$(pwd)/.lake/packages" -path '*/build/lib/lean' | paste -sd:)"
"${2:?path to pinned 4.37 lean binary}" --version | grep '4.37.0'
"$2" "$HERE/SupportLocal2657.lean"
