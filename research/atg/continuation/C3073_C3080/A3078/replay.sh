#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3073_C3080/A3078
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)
LEAN_PATH="$PWD/../recovered-cache/unpacked/seven-2417/olean:$M" ../toolchains/lean-4.26.0-linux/bin/lean -j1 "$D/AdaptiveCell3078.lean"
python "$D/controls.py"
