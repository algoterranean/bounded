#!/usr/bin/env bash
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
export LEAN_PATH="$OUT:${LEAN_PATH:?supply role, archive and Mathlib object paths}"
for M in FormedHeader3558 FormedRank3558 ReplyFormed3558; do
  "$1" -j1 -o "$OUT/$M.olean" "$HERE/$M.lean"
done
