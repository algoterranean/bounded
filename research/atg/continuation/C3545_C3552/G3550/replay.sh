#!/usr/bin/env bash
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:${LEAN_PATH:?supply role, archive and Mathlib prerequisite object paths}"
for M in CanonicalClock3550 RecoverReply3550 ReducedModel3550; do
  "$1" -j1 -o "$OUT/$M.olean" "$HERE/$M.lean"
done
