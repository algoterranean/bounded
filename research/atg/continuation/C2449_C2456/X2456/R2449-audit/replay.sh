#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../../../../../.." && pwd); p="$repo/research/atg/continuation"; cyc="$p/C2449_C2456"
out=/tmp/x2456-r2449-audit; mkdir -p "$out"
MP=$(find "$repo/.replication/mathlib4/.lake" -type d -path '*/build/lib/lean'|paste -sd:)
export LEAN_PATH="$out:/tmp/r2449-olean:/tmp/r2441-olean:/tmp/r2433-olean:$cyc/A2454:$cyc/Z2451:$cyc/G2452/olean:$repo/.replication/seven-2455:$repo/.replication/z2443:$repo/.replication/z2435:$p/C2441_C2448/A2446/final_native:$repo/.replication/seven-2417/l2453:$repo/.replication/seven-2417/l2437:$repo/.replication/seven-2417/l2445:$repo/.replication/seven-2417/l2429:$repo/.replication/seven-2447:$repo/.replication/seven-2439:$repo/.replication/seven-new:$repo/.replication/alias2418/olean:$p/C2441_C2448/G2444/olean:$p/C2433_C2440/G2436/olean:$p/C2425_C2432/G2428/olean:$p/C2425_C2432/A2430:$p/C2433_C2440/A2438:$p/C2441_C2448/A2446:$repo/.replication/seven-syntax/olean:$repo/.replication/seven-2417/olean:$MP"
L="$(dirname "$repo")/toolchains/lean-4.26.0-linux/bin/lean"
for entry in "$@"; do
  role=${entry%/*}; name=${entry##*/}; echo "$role/$name"
  if "$L" -o "$out/$name.olean" "$cyc/$role/$name.lean" > "$here/$name.log" 2>&1; then
    if grep -E 'sorryAx|error:' "$here/$name.log"; then exit 1; fi
    echo "PASS $name"
  else
    tail -30 "$here/$name.log"; exit 1
  fi
done
