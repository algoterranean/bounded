#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}
python controls.py
"$LEAN" NativeERSound2537.lean
"$LEAN" --run NativeERSound2537.lean prefix4.raw.bits prefix4.er.bits
tmp=$(mktemp);trap 'rm -f "$tmp"' EXIT
# Delete marker from the actual proof, rejected by Lean literal checker.
head -c -1 prefix4.er.bits > "$tmp"
if "$LEAN" --run NativeERSound2537.lean prefix4.raw.bits "$tmp";then
  echo "ERROR accepted marker truncation"; exit 1
fi
