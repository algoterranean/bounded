#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
SELF="$PWD"
PRE="$PWD/../../C2169_C2176/Z2171"
# Rebuild exact historical baseline and inherited modules in their established path.
"$PRE/replay.sh"
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
cd /tmp/Z2171-base
cp "$PRE/Generator.lean" .
LEAN_PATH=. "$L" -o Generator.olean Generator.lean
LEAN_PATH=. "$L" "$SELF/Carrier.lean"
cd "$SELF"
PYTHONDONTWRITEBYTECODE=1 python -u check.py
