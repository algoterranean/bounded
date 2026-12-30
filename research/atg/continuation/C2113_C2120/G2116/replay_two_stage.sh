#!/bin/bash
set -e
cd "$(dirname "$0")"
bash extract.sh
sed '1c import G2116base' Lazy.lean >/tmp/G2116role.lean
cd /tmp
LEAN=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
"$LEAN" -o G2116base.olean G2116base.lean
LEAN_PATH=/tmp "$LEAN" G2116role.lean
