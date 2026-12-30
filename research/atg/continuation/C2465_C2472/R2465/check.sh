#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); B=$(cd "$here/../../../../.." && pwd); p="$B/research/atg/continuation"
MP=$(find "$B/.replication/mathlib4/.lake" -type d -path '*/build/lib/lean'|paste -sd:)
export LEAN_PATH="/tmp/r2465-olean:/tmp/r2457-olean:/tmp/r2449-olean:$B/.replication/seven-2471:$B/.replication/seven-2463:$B/.replication/seven-2455:$B/.replication/seven-2439:$p/C2465_C2472/A2470:$p/C2465_C2472/G2468:$p/C2465_C2472/Z2467:$p/C2457_C2464/A2462:$p/C2457_C2464/G2460:$p/C2449_C2456/A2454:$p/C2449_C2456/G2452/olean:$p/C2457_C2464/Z2459:$p/C2449_C2456/Z2451:$p/C2441_C2448/A2446/final_native:$B/.replication/z2443:$B/.replication/z2435:$B/.replication/seven-new:$B/.replication/seven-2447:$B/.replication/alias2418/olean:$B/.replication/seven-2417/l2469:$B/.replication/seven-2417/l2461:$B/.replication/seven-2417/l2453:$B/.replication/seven-2417/l2445:$B/.replication/seven-2417/l2437:$B/.replication/seven-2417/l2429:$p/C2441_C2448/G2444/olean:$p/C2433_C2440/G2436/olean:$p/C2425_C2432/G2428/olean:$p/C2425_C2432/A2430:$p/C2433_C2440/A2438:$p/C2441_C2448/A2446:$B/.replication/seven-2417/olean:$MP"
for name in "$@"; do
  "$B/../toolchains/lean-4.26.0-linux/bin/lean" -o "/tmp/r2465-olean/$name.olean" "$here/$name.lean" > "$here/$name.log" 2>&1 || { cat "$here/$name.log"; exit 1; }
  cat "$here/$name.log"
done
