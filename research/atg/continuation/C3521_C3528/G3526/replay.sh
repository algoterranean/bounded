#!/usr/bin/env bash
# Usage: replay.sh /absolute/path/to/lean (with LEAN_PATH prereq objects)
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:${LEAN_PATH:?supply role/historical/Mathlib prerequisite object paths}"
for M in TruePrefix3526 TrueChange3526 TrueOrder3526 SharpTransfer3526 AllBounded3526 BoundedCollect3526; do
  "$1" -j1 -o "$OUT/$M.olean" "$HERE/$M.lean"
done
