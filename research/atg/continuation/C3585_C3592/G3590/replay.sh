#!/usr/bin/env bash
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../../../.." && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:${LEAN_PATH:?supply role, historical archive and Mathlib object paths}"
L="$1"
cd "$ROOT"
sha256sum -c "$HERE/dependency-sources.txt"
while IFS= read -r p; do
  M="$(basename "$p" .lean)"
  timeout 100s "$L" -j1 -M 1600 -s 8192 -o "$OUT/$M.olean" "$ROOT/$p"
done <"$HERE/dependency-order.txt"
for M in NativePaidBit3590 FormedPaidTrace3590 PaidTimeFunction3590; do
  timeout 120s "$L" -j1 -M 2000 -s 8192 -o "$OUT/$M.olean" "$HERE/$M.lean"
done
timeout 45s python "$HERE/controls.py"
