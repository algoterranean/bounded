#!/usr/bin/env bash
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:${LEAN_PATH:?supply role, historical, Mathlib prerequisite object paths}"
for M in CanonicalV03534 RecordTrue3534 MatrixTrue3534 NormalizeTrue3534 FlatMatrix3534; do
  "$1" -j1 -o "$OUT/$M.olean" "$HERE/$M.lean"
done
