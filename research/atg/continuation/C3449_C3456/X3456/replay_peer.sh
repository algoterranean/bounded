#!/bin/bash
set -eu
cd "$(git rev-parse --show-toplevel)"
B=research/atg/continuation/C3449_C3456
role=$1;shift
D=$B/$role;X=$B/X3456; O=/tmp/x3456/$role;mkdir -p "$O"
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
A=$(find "$PWD/.." -maxdepth 1 -name 'a*-checked-oleans' -type d -printf '%p\n'|paste -sd:)
export LEAN_PATH="$O:$PWD/$D:/tmp/z3451:$PWD/../recovered-cache/unpacked/seven-2417/olean:$M:$P:$A"
L=../toolchains/lean-4.26.0-linux/bin/lean
for f in "$@"; do "$L" -j1 -o "$O/$f.olean" "$D/$f.lean" > "$X/$role.$f.log" 2>&1; done
if [ -f "$D/controls.py" ]; then python "$D/controls.py" > "$X/$role.native.log"; cmp "$D/controls.log" "$X/$role.native.log"; fi
