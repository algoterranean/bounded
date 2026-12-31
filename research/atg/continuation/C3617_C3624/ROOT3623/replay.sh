#!/bin/bash
set -eu
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3617_C3624/ROOT3623
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
A=$(find "$PWD/.." -maxdepth 1 -name 'a*-checked-oleans' -type d -printf '%p\n'|paste -sd:)
export LEAN_PATH="${ROOT_PEER_PATH:-}:$PWD/$D:$PWD/../recovered-cache/unpacked/seven-2417/olean:$M:$P:$A"
L=../toolchains/lean-4.26.0-linux/bin/lean
for f in "$@"; do "$L" -j1 -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.log" 2>&1; cat "$D/$f.log"; done
python "$D/controls.py"
python "$D/same_equations.py"
