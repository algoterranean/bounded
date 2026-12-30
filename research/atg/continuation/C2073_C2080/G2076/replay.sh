#!/bin/bash
set -e
cd "$(dirname "$0")"
bash extract.sh
TEMP=$(mktemp /tmp/G2076.XXXXXX.lean)
cp /tmp/G2076base.lean "$TEMP"
tail -n +2 Producer.lean >> "$TEMP"
/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean "$TEMP"
