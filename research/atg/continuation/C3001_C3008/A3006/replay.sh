#!/usr/bin/env bash
set -euo pipefail
B=$PWD; D="$B/research/atg/continuation/C3001_C3008/A3006"; H="$B/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
A=${A2974_CACHE:-$B/../a2974-checked-oleans}; C=${A2982_CACHE:-$B/../a2982-checked-oleans}; R=${A2990_CACHE:-$B/../a2990-checked-oleans}; V=${A2998_CACHE:-/tmp/a2998}; T=$(mktemp -d)
export LEAN_PATH="$T:$A:$C:$R:$V:$H:$M"
for n in "$@"; do
 "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$T/$n.olean" "$D/$n.lean"
done
