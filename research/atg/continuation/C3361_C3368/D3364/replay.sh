#!/bin/bash
set -eu
B=$PWD;D=$B/research/atg/continuation/C3361_C3368/D3364
H=$B/../recovered-cache/unpacked/seven-2417/olean
PTH=$(find "$B/research/atg/continuation" -name '*.olean' -printf '%h\n'|sort -u|paste -sd:)
MP=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
export LEAN_PATH="$D:$PTH:$H:$MP"
for n in "$@"; do
  "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$D/$n.olean" "$D/$n.lean" >"$D/$n.log" 2>&1 || { cat "$D/$n.log";exit 1; }
  cat "$D/$n.log"
done
