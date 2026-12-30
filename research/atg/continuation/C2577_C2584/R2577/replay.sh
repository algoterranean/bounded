#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
ROOT=$PWD/research/atg/continuation
P=$ROOT/C2577_C2584/R2577
export LEAN_PATH="$ROOT/C2513_C2520/L2517:$ROOT/C2521_C2528/L2525:$PWD/../recovered-cache/unpacked/seven-2417/olean:$(cat .replication/mathlib-restoration/lean-path.txt)"
../toolchains/lean-4.26.0-linux/bin/lean "$P/PAValuation2577.lean"
python "$P/controls.py"
