#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3009_C3016/A3014
P=research/atg/continuation/C2417_C2424/D2418
OUT=${OUT:-/tmp/a3014-replay}; mkdir -p "$OUT"
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
export LEAN_PATH="$OUT:${A3006_CACHE:-/tmp/a3006}:${A2998_CACHE:-/tmp/a2998}:$PWD/../a2974-checked-oleans:$PWD/../a2982-checked-oleans:$PWD/../a2990-checked-oleans:$PWD/../recovered-cache/unpacked/seven-2417/olean:$M"
L=../toolchains/lean-4.26.0-linux/bin/lean
for mod in PaperIIAliasNumerical2418 PaperIIAliasSyntax2418; do "$L" -j1 -o "$OUT/$mod.olean" "$P/$mod.lean"; done
for mod in "$@"; do "$L" -j1 -o "$OUT/$mod.olean" "$D/$mod.lean"; done
