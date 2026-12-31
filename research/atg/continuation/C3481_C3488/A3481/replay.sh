#!/bin/bash
set -eu
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3481_C3488/A3481
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
R=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
export LEAN_PATH="$PWD/$D:$R:$H:$M"
L=../toolchains/lean-4.26.0-linux/bin/lean
for f in QueryRew3481 QueryRewAll3481 QueryReturn3481 OriginClear3481 OriginReturn3481 ZeroReadback3481; do
 "$L" -s 131072 -j1 -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.log" 2>&1
 cat "$D/$f.log"
done
python -u "$D/controls.py"
