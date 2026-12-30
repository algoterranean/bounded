#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
SELF="$PWD"
PYTHONDONTWRITEBYTECODE=1 python extract.py
mkdir -p /tmp/Z2163-base
cp /tmp/Z2163-base.lean /tmp/Z2163-base/Z2163base.lean
cp Tail.lean Append.lean Product.lean /tmp/Z2163-base/
sed 's/import Z2155base/import Z2163base/' ../../C2153_C2160/Z2155/Builder.lean > /tmp/Z2163-base/Builder.lean
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
cd /tmp/Z2163-base
"$L" -o Z2163base.olean Z2163base.lean
LEAN_PATH=. "$L" -o Tail.olean Tail.lean
LEAN_PATH=. "$L" -o Append.olean Append.lean
LEAN_PATH=. "$L" -o Product.olean Product.lean
LEAN_PATH=. "$L" -o Builder.olean Builder.lean
LEAN_PATH=. "$L" "$SELF/BuilderBridge.lean"
cd "$SELF"
PYTHONDONTWRITEBYTECODE=1 python -u check.py
