#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
BASE=$PWD
P=$BASE/research/atg/continuation/C2641_C2648/Z2643
L=$BASE/../toolchains/lean-4.26.0-linux/bin/lean
H=$BASE/../recovered-cache/unpacked/seven-2417/olean
M=$(cat .replication/mathlib-restoration/lean-path.txt)
"$L" "$P/FiniteGame2643.lean"
LEAN_PATH="$H:$M" "$L" "$P/GameMatrix2643.lean"
python "$P/controls.py"
