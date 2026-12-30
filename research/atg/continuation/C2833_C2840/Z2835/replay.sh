#!/bin/bash
set -euo pipefail
B=$(git rev-parse --show-toplevel)
D=$(cd "$(dirname "$0")" && pwd)
MP=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)
H="$B/../recovered-cache/unpacked/seven-2417/olean"
export LEAN_PATH="$D:$B/research/atg/continuation/C2825_C2832/Z2827:$B/research/atg/continuation/C2817_C2824/Z2819:$B/research/atg/continuation/C2801_C2808/Z2803:$B/research/atg/continuation/C2785_C2792/Z2787:$H:$MP"
for n in "$@"; do
  "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$D/$n.olean" "$D/$n.lean" > "$D/$n.log" 2>&1 || { cat "$D/$n.log"; exit 1; }
  grep -E 'depends on axioms|does not depend on any axioms' "$D/$n.log"
done
