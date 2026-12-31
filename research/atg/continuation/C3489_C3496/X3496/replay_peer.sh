#!/bin/bash
set -eu
cd "$(git rev-parse --show-toplevel)"
B=research/atg/continuation/C3489_C3496
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
A=$(find "$PWD/.." -maxdepth 1 -name 'a*-checked-oleans' -type d -printf '%p\n'|paste -sd:)
export LEAN_PATH="$PWD/../recovered-cache/unpacked/seven-2417/olean:$M:$P:$A"
L=../toolchains/lean-4.26.0-linux/bin/lean
for I in "$@"; do d=${I%/*}; f=${I#*/}; "$L" -j1 "$B/$d/$f.lean" > "$B/X3496/$d.$f.log" 2>&1; done
