#!/bin/bash
set -euo pipefail
D=research/atg/continuation/C3337_C3344/Z3339
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
export LEAN_PATH="$P:$H:$M"
"$PWD/../toolchains/lean-4.26.0-linux/bin/lean" -j1 "$D/AllPrefix3339.lean"
python "$D/controls.py"
