#!/bin/bash
set -euo pipefail
D=research/atg/continuation/C3321_C3328/Z3323
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
LEAN_PATH="$H" "$L" -j1 "$D/Prefix3323.lean"
LEAN_PATH="$P:$H:$M" "$L" -j1 "$D/PAPrefix3323.lean"
python "$D/controls.py"
