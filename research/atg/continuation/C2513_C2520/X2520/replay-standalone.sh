#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean="${LEAN_BIN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}"
for role in R2513 D2514 Z2515 G2516 A2518 ROOT2519; do
  for f in "$role"/*.lean; do
    echo "=== $f ==="
    "$lean" "$f"
  done
done
for f in D2514/affine_controls.py G2516/controls.py A2518/controls.py ROOT2519/controls.py; do
  echo "=== $f ==="
  (cd "$(dirname "$f")"; python "$(basename "$f")")
done
