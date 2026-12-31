#!/usr/bin/env bash
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:${LEAN_PATH:?supply role, archive and Mathlib object paths}"
for M in PaidTraceNative3582 HorizonProjection3582 PaidTraceModel3582 HorizonFiber3582; do
  "$1" -j1 -o "$OUT/$M.olean" "$HERE/$M.lean"
done
python "$HERE/controls.py"
