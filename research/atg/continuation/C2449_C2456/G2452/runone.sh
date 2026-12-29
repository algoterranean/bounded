#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$(realpath ../../../../..)
lean="${LEAN_BIN:-$(realpath "$root/../toolchains/lean-4.26.0-linux/bin/lean")}"
mkdir -p olean
export LEAN_PATH="$(realpath olean):$root/research/atg/continuation/C2441_C2448/G2444/olean:$root/research/atg/continuation/C2449_C2456/A2454:$root/research/atg/continuation/C2441_C2448/A2446/final_native:$root/research/atg/continuation/C2441_C2448/A2446:$root/.replication/seven-2417/l2437:$root/.replication/seven-2447:$root/research/atg/continuation/C2433_C2440/G2436/olean:$root/research/atg/continuation/C2433_C2440/A2438:$root/research/atg/continuation/C2425_C2432/A2430:$root/research/atg/continuation/C2425_C2432/G2428/olean:$root/.replication/seven-new:$root/.replication/seven-2439:$root/.replication/seven-2455:$root/.replication/alias2418/olean:$root/.replication/seven-2417/l2453:$root/.replication/seven-syntax/olean:$root/.replication/seven-2417/l2445:$root/.replication/seven-2417/l2429:$root/.replication/seven-2417/olean:$root/.replication/mathlib4/.lake/build/lib/lean:$(find "$root/.replication/mathlib4/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd:)"
"$lean" -o "olean/$1.olean" "$1.lean" > "$1.log" 2>&1
