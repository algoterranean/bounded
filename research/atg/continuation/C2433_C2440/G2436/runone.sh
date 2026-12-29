#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$(realpath ../../../../..)
lean="${LEAN_BIN:-$(realpath "$root/../toolchains/lean-4.26.0-linux/bin/lean")}"
mkdir -p olean
export LEAN_PATH="$(realpath olean):$root/research/atg/continuation/C2425_C2432/G2428/olean:$root/.replication/seven-new:$root/.replication/seven-syntax/olean:$root/.replication/seven-2417/olean:$root/.replication/mathlib4/.lake/build/lib/lean:$(find "$root/.replication/mathlib4/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd:)"
"$lean" -o "olean/$1.olean" "$1.lean" > "$1.log" 2>&1
