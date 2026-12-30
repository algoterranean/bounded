#!/bin/bash
set -e
cd "$(dirname "$0")"
SELF="$PWD"
bash extract.sh
LEAN=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
(cd /tmp && "$LEAN" -o G2140base.olean G2140base.lean)
LEAN_PATH=/tmp "$LEAN" "$SELF/TapeLookup.lean"
