#!/bin/bash
set -e
B=$PWD; D=$B/research/atg/continuation/C3481_C3488/D3484
H=$B/../recovered-cache/unpacked/seven-2417/olean
M=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(find "$B/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
export LEAN_PATH="$D:${EXTRA_LEAN_PATH:-}:$P:$H:$M"
for n in "$@"; do
 "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -s 65536 -o "$D/$n.olean" "$D/$n.lean" > "$D/$n.log" 2>&1 || { cat "$D/$n.log"; exit 1; }
 grep -E 'depends on axioms|does not depend' "$D/$n.log"
done
