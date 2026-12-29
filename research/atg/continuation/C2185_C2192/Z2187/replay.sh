#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
SELF="$PWD"
PRE="$PWD/../../C2177_C2184/Z2179"
"$PRE/replay.sh"
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
cd /tmp/Z2171-base
cp "$PRE/Carrier.lean" .
LEAN_PATH=. "$L" -o Carrier.olean Carrier.lean
LEAN_PATH=. "$L" "$SELF/Cut.lean"
cd "$SELF"
PYTHONDONTWRITEBYTECODE=1 python -u check.py
