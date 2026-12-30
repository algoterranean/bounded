#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../../../../.." && pwd); root=$(dirname "$repo")
p="$repo/research/atg/continuation"
out="$repo/.replication/x2464-fresh"; mkdir -p "$out"
export LEAN_PATH="$out:$repo/.replication/z2451:$repo/.replication/z2443:$repo/.replication/z2435:/tmp/r2449-olean:$repo/.replication/seven-2455:/tmp/r2441-olean:/tmp/r2433-olean:$p/C2449_C2456/A2454:$p/C2449_C2456/G2452/olean:$p/C2441_C2448/A2446/final_native:$repo/.replication/seven-2417/l2437:$repo/.replication/seven-2417/l2445:$repo/.replication/seven-2417/l2429:$repo/.replication/seven-2417/l2453:$repo/.replication/seven-2447:$repo/.replication/seven-2439:$repo/.replication/seven-new:$repo/.replication/alias2418/olean:$p/C2441_C2448/G2444/olean:$p/C2433_C2440/G2436/olean:$p/C2425_C2432/G2428/olean:$p/C2425_C2432/A2430:$p/C2433_C2440/A2438:$p/C2441_C2448/A2446:$repo/.replication/seven-syntax/olean:$repo/.replication/seven-2417/olean:$repo/.replication/mathlib4/.lake/build/lib/lean"
while IFS= read -r x; do LEAN_PATH="$LEAN_PATH:$x"; done < <(find "$repo/.replication/mathlib4/.lake/packages" -path '*/build/lib/lean' -type d)
L="$root/toolchains/lean-4.26.0-linux/bin/lean"
export LEAN_PATH="$LEAN_PATH:$p/C2457_C2464/G2460:$p/C2457_C2464/A2462:$repo/.replication/seven-2417/l2461:/tmp/r2457-olean"
mod=ActualManuscript2463
rm -f "$out/$mod.olean"
printf '%s ' "$mod" >> "$here/replay.status"
(cd "$p/C2457_C2464/ROOT2463"; "$L" -o "$out/$mod.olean" "$mod.lean") > "$here/$mod.log" 2>&1 || { printf 'FAIL\n' >> "$here/replay.status"; exit 1; }
grep -q 'sorryAx\|error:' "$here/$mod.log" && { printf 'AUDIT_FAIL\n' >> "$here/replay.status"; exit 1; }
printf 'PASS\n' >> "$here/replay.status"
"$L" "$here/AllTheorems2464.lean" > "$here/AllTheorems2464.log" 2>&1
! grep -q 'sorryAx\|error:' "$here/AllTheorems2464.log"
