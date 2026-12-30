#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3185_C3192/G3188
MP=$(find .replication/mathlib4/.lake -path '*/build/lib/lean' -type d|paste -sd:)
LEAN_PATH="$MP" ../toolchains/lean-4.26.0-linux/bin/lean -j1 "$D/OddCorrection3188.lean"
python "$D/controls.py"
