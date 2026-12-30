#!/usr/bin/env bash
set -euo pipefail
B=$PWD; D="$B/research/atg/continuation/C2969_C2976/A2974"
H="$B/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
T=$(mktemp -d)
export LEAN_PATH="$T:$H:$M"
for n in Codec2974 ArchiveFrame2974 Reverse2974; do
 "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$T/$n.olean" "$D/$n.lean"
done
