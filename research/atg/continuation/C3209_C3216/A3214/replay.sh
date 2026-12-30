#!/usr/bin/env bash
set -euo pipefail
D=research/atg/continuation/C3209_C3216/A3214
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
S=$(find "$PWD/.." -maxdepth 1 -type d -name 'a*-checked-oleans'|paste -sd:)
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
export LEAN_PATH="$S:$H:$M"
../toolchains/lean-4.26.0-linux/bin/lean "$D/SignatureDiagonal3214.lean"
python -u "$D/controls.py"
