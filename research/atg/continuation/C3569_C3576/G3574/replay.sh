#!/usr/bin/env bash
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:${LEAN_PATH:?supply role, archive and Mathlib object paths}"
for M in BaselineCanonical3574 CanonicalModel3574 CanonicalDeferred3574 ReplyFiber3574; do
  "$1" -j1 -o "$OUT/$M.olean" "$HERE/$M.lean"
done
python "$HERE/controls.py"
