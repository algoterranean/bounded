#!/usr/bin/env bash
set -euo pipefail
B=$PWD; D="$B/research/atg/continuation/C2977_C2984/A2982"
H="$B/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
A=${A2974_CACHE:-/tmp/a2974-olean}; T=$(mktemp -d)
export LEAN_PATH="$T:$A:$H:$M"
for n in Radix2982 Conjugate2982 Executable2982 Compiler2982 Frame2982; do
 "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$T/$n.olean" "$D/$n.lean"
done
