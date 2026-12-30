#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
lean="${1:-$root/../toolchains/lean-4.26.0-linux/bin/lean}"
mp="$(find "$root/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)"
LEAN_PATH="$mp" "$lean" "$(dirname "$0")/PolynomialNormalize2755.lean"
python "$(dirname "$0")/controls.py"
