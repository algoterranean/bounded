#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
BASE=$PWD
P=$BASE/research/atg/continuation/C2625_C2632/Z2627
L=$BASE/../toolchains/lean-4.26.0-linux/bin/lean
C=$(mktemp -d)
trap 'rm -rf "$C"' EXIT
M=$(cat .replication/mathlib-restoration/lean-path.txt)
H=$BASE/../recovered-cache/unpacked/seven-2417/olean
LEAN_PATH="$H:$M" "$L" "$P/MinReceipt2627.lean"
"$L" "$P/Collection2627.lean"
"$L" -o "$C/EFNative2545.olean" "$BASE/research/atg/continuation/C2545_C2552/R2545/EFNative2545.lean"
LEAN_PATH="$C" "$L" "$P/SoftFrontier2627.lean"
python "$P/controls.py"
