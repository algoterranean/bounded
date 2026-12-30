#!/usr/bin/env bash
set -euo pipefail
B=$PWD; D="$B/research/atg/continuation/C2985_C2992/A2990"
H="$B/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
A=${A2974_CACHE:-/tmp/a2974-olean}; C=${A2982_CACHE:-/tmp/a2982}; T=$(mktemp -d)
export LEAN_PATH="$T:$A:$C:$H:$M"
for n in LocalMap2990 ActionMap2990 Blocks2990 Caller2990 ReverseBuilder2990 OrdinaryBuilder2990 Forward2990; do
 "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$T/$n.olean" "$D/$n.lean"
done
