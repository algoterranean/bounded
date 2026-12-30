#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C3153_C3160/G3156
MP=$(find .replication/mathlib4/.lake -path '*/build/lib/lean' -type d|paste -sd:)
LEAN_PATH="$MP" ../toolchains/lean-4.26.0-linux/bin/lean -j1 "$D/SliceIPS3156.lean"
python "$D/controls.py"
