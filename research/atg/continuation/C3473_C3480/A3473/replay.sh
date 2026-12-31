#!/bin/bash
set -eu
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3473_C3480/A3473
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
R=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
export LEAN_PATH="$PWD/$D:$R:$H:$M"
L=../toolchains/lean-4.26.0-linux/bin/lean
for f in FlipEcho3473 FlipSweep3473 ReverseToken3473 FlipBits3473 ReverseAll3473 FlipPosition3473; do
 "$L" -j1 -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.log" 2>&1
 cat "$D/$f.log"
done
python -u "$D/controls.py"
