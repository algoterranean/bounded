#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3033_C3040/A3038
OUT=${OUT:-/tmp/a3038}; mkdir -p "$OUT"
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
P=$(printf '%s:' "$PWD"/../a{2974,2982,2990,2998,3006,3014,3022,3030}-checked-oleans)
export LEAN_PATH="$OUT:$P$PWD/../recovered-cache/unpacked/seven-2417/olean:$M"
L=../toolchains/lean-4.26.0-linux/bin/lean
for mod in "$@"; do "$L" -j1 -o "$OUT/$mod.olean" "$D/$mod.lean"; done
