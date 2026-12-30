#!/bin/bash
set -e
cd "$(dirname "$0")"
root=$(realpath ../../../../..)
M="$root/.replication/mathlib4"
P=$(find "$M/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:'|tr -d '\n')
export LEAN_PATH="$root/.replication/seven-2417/l2453:$root/.replication/seven-2417/l2445:$root/.replication/seven-2417/l2437:$root/.replication/seven-2417/l2429:$root/research/atg/continuation/C2441_C2448/G2444/olean:$root/research/atg/continuation/C2433_C2440/A2438:$root/research/atg/continuation/C2425_C2432/A2430:$root/research/atg/continuation/C2433_C2440/G2436/olean:$root/research/atg/continuation/C2425_C2432/G2428/olean:$root/.replication/seven-new:$root/.replication/seven-syntax/olean:$root/.replication/seven-2417/olean:$M/.lake/build/lib/lean:$P"
"$root/../toolchains/lean-4.26.0-linux/bin/lean" -o "$root/.replication/seven-2417/l2453/$1.olean" "$1.lean"
