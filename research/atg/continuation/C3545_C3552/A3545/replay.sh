#!/bin/bash
set -e
D=research/atg/continuation/C3545_C3552/A3545
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
R=$(find "$PWD/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
export LEAN_PATH="$PWD/$D:$R:$H:$M"
for i in "$@"; do ../toolchains/lean-4.26.0-linux/bin/lean -s 131072 -j1 -o "$D/$i.olean" "$D/$i.lean" > "$D/$i.log" 2>&1; done
