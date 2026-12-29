#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
SELF="$PWD"
PYTHONDONTWRITEBYTECODE=1 python extract.py
mkdir -p /tmp/Z2155-base
cp /tmp/Z2155-base.lean /tmp/Z2155-base/Z2155base.lean
cp History.lean /tmp/Z2155-base/History.lean
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
cd /tmp/Z2155-base
"$L" -o Z2155base.olean Z2155base.lean
LEAN_PATH=. "$L" -o History.olean History.lean
LEAN_PATH=. "$L" "$SELF/Chrono.lean"
LEAN_PATH=. "$L" "$SELF/Builder.lean"
cd "$SELF"
PYTHONDONTWRITEBYTECODE=1 python -u check.py
