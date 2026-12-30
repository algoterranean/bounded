#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
lean="${1:-$root/../toolchains/lean-4.26.0-linux/bin/lean}"
mp="$(find "$root/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)"
export LEAN_PATH="$root/../recovered-cache/unpacked/seven-2417/olean:$mp"
"$lean" "$(dirname "$0")/ExactLogLog2739.lean"
python "$(dirname "$0")/controls.py"
