#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$here"
lean -o "$build/TwoSortedSemantics.olean" TwoSortedSemantics.lean
cd "$root/.local/mathlib/mathlib4"
lake env lean --root="$here" -o "$build/NonstandardArithmetic.olean" "$here/NonstandardArithmetic.lean"
LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" lake env lean "$here/NonstandardStrings.lean"
