#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
TOOL=${LEAN_TOOLCHAIN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux}
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
"$TOOL/bin/lean" -c "$tmp/check.c" EFNative2545.lean
"$TOOL/bin/leanc" -O2 -o "$tmp/check" "$tmp/check.c"
"$tmp/check" small.raw.bits small.ef.bits
gzip -dc ../../C2537_C2544/D2538/m3-full.raw.gz > "$tmp/raw"
gzip -dc ../../C2537_C2544/D2538/m3-full.ef.gz > "$tmp/ef"
"$tmp/check" "$tmp/raw" "$tmp/ef"
head -c -1 "$tmp/ef" > "$tmp/short"
if "$tmp/check" "$tmp/raw" "$tmp/short"; then echo ERROR; exit 1; fi
if "$tmp/check" small.raw.bits "$tmp/ef"; then echo ERROR; exit 1; fi
