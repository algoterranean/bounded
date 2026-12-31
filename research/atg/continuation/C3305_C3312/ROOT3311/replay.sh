#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
repo="$(git rev-parse --show-toplevel)"
L="${LEAN_BIN:-$(dirname "$repo")/toolchains/lean-4.26.0-linux/bin/lean}"
M="$repo/.replication/mathlib4"
export LEAN_PATH="$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -type d -path '*/.lake/build/lib/lean' | paste -sd:)"
"$L" Threshold3311.lean
python controls.py
