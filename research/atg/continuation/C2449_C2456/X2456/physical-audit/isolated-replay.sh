#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../../../.." && pwd)
root=$(dirname "$repo")
p="$repo/research/atg/continuation"
out="$repo/.replication/seven-2456-audit"
mkdir -p "$out"
export LEAN_PATH="$out:/tmp/r2441-olean:/tmp/r2433-olean:$repo/.replication/z2443:$repo/.replication/z2435:$repo/.replication/seven-2417/l2445:$repo/.replication/seven-2417/l2437:$repo/.replication/seven-2417/l2429:$repo/.replication/seven-2447:$repo/.replication/seven-2439:$repo/.replication/seven-new:$repo/.replication/alias2418/olean:$p/C2441_C2448/G2444/olean:$p/C2433_C2440/G2436/olean:$p/C2425_C2432/G2428/olean:$p/C2425_C2432/A2430:$p/C2433_C2440/A2438:$p/C2441_C2448/A2446/final_native:$p/C2441_C2448/A2446:$repo/.replication/seven-syntax/olean:$repo/.replication/seven-2417/olean:$repo/.replication/mathlib4/.lake/build/lib/lean"
while IFS= read -r x; do LEAN_PATH="$LEAN_PATH:$x"; done < <(find "$repo/.replication/mathlib4/.lake/packages" -path '*/build/lib/lean' -type d)
lean="$root/toolchains/lean-4.26.0-linux/bin/lean"
"$lean" --version
for rel in "$@"; do
 name=$(basename "$rel" .lean)
 file="$here/../../$rel"
 echo "REPLAY: $rel"
 sha256sum "$file"
 cd "$(dirname "$file")"
 if "$lean" -o "$out/$name.olean" "$name.lean" >"$here/$name.log" 2>&1; then
   if grep -qE 'sorryAx|declaration uses.*sorry|error:' "$here/$name.log"; then
     echo "AXIOM OR ERROR: $name"; exit 2
   fi
   echo "PASS: $name"
 else
   echo "FAIL: $name"; tail -30 "$here/$name.log"; exit 1
 fi
done
