#!/bin/bash
set -e
B=$PWD
D=$B/research/atg/continuation/C3401_C3408/A3401
H=$B/../recovered-cache/unpacked/seven-2417/olean
MP=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)
R=$(find "$B/research/atg/continuation" -name '*.olean' -printf '%h\n' | sort -u | paste -sd:)
export LEAN_PATH="$D:$R:$H:$MP"
for n in "$@"; do
 "$B/../toolchains/lean-4.26.0-linux/bin/lean" -s 131072 -j1 -o "$D/$n.olean" "$D/$n.lean" >"$D/$n.log" 2>&1 || { cat "$D/$n.log"; exit 1; }
 cat "$D/$n.log"
done
