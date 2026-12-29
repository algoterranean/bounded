#!/usr/bin/env bash
set -e
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../../../.." && pwd)
root=$(dirname "$repo")
old="$repo/research/atg/continuation/C2425_C2432/A2430"
prev="$repo/research/atg/continuation/C2433_C2440/A2438"
export LEAN_PATH="$here:$repo/research/atg/continuation/C2441_C2448/A2446:$repo/.replication/seven-2417/l2445:$repo/.replication/seven-2447:$repo/research/atg/continuation/C2425_C2432/G2428/olean:$repo/.replication/alias2418/olean:$old:$prev:$repo/.replication/seven-syntax/olean:$repo/.replication/seven-2417/olean:$repo/.replication/mathlib4/.lake/build/lib/lean"
while IFS= read -r p; do LEAN_PATH="$LEAN_PATH:$p"; done < <(find "$repo/.replication/mathlib4/.lake/packages" -path '*/build/lib/lean' -type d)
"$root/toolchains/lean-4.26.0-linux/bin/lean" "$@"
