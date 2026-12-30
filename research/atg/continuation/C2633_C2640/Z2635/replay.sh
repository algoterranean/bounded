#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
BASE=$PWD
P=$BASE/research/atg/continuation/C2633_C2640/Z2635
L=$BASE/../toolchains/lean-4.26.0-linux/bin/lean
C=$(mktemp -d)
trap 'rm -rf "$C"' EXIT
M=$(cat .replication/mathlib-restoration/lean-path.txt)
H=$BASE/../recovered-cache/unpacked/seven-2417/olean
LEAN_PATH="$H:$M" "$L" -o "$C/MinReceipt2627.olean" "$BASE/research/atg/continuation/C2625_C2632/Z2627/MinReceipt2627.lean"
LEAN_PATH="$C:$H:$M" "$L" "$P/MaxMask2635.lean"
"$L" "$P/MaskReflection2635.lean"
python "$P/controls.py"
