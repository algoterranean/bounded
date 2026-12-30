#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
L="${1:?Lean 4.26 binary}"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
export LEAN_PATH="$TMP"
cd "$HERE"
for m in Slices2721 Bucket2721 Frontier2721 Average2721; do
 "$L" -o "$TMP/$m.olean" "$m.lean" | tee "$TMP/$m.log"
 if grep -E 'sorryAx|error:' "$TMP/$m.log"; then exit 1; fi
done
python controls.py
