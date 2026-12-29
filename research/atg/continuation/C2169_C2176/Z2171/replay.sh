#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
SELF="$PWD"
PRE="$PWD/../../C2161_C2168/Z2163"
PYTHONDONTWRITEBYTECODE=1 python "$PRE/extract.py"
mkdir -p /tmp/Z2171-base
cp /tmp/Z2163-base.lean /tmp/Z2171-base/Z2163base.lean
cp "$PRE"/{Tail,Append,Product,BuilderBridge}.lean /tmp/Z2171-base/
sed 's/import Z2155base/import Z2163base/' ../../C2153_C2160/Z2155/Builder.lean > /tmp/Z2171-base/Builder.lean
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
cd /tmp/Z2171-base
"$L" -o Z2163base.olean Z2163base.lean
for m in Tail Append Product Builder BuilderBridge; do LEAN_PATH=. "$L" -o "$m".olean "$m".lean; done
LEAN_PATH=. "$L" "$SELF/Generator.lean"
cd "$SELF"
PYTHONDONTWRITEBYTECODE=1 python -u check.py
