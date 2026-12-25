#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
export MATHLIB_CACHE_DIR="$root/.local/mathlib/cache"
lean --version
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --root="$here" -o "$tmp/PaperIIITrace.olean" "$here/PaperIIITrace.lean"
base="$root/.local/mathlib/mathlib4"
cd "$base"
test "$(git rev-parse HEAD)" = 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67
if [[ ! -f .lake/build/lib/lean/Mathlib/Data/Nat/ModEq.olean ]]; then
  lake exe cache get Mathlib/Data/Nat/ModEq.lean
fi
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$2"' _ "$tmp" "$here/PaperIIICRT.lean"
