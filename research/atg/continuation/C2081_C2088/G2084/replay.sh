#!/bin/bash
set -e
cd "$(dirname "$0")"
bash extract.sh
TEMP=$(mktemp /tmp/G2084.XXXXXX.lean)
cp /tmp/G2084base.lean "$TEMP"
for f in Cycle Occurrence Shared; do tail -n +2 "$f.lean" >> "$TEMP"; done
tail -n +3 Address.lean >> "$TEMP"
tail -n +2 ClauseIndex.lean >> "$TEMP"
/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean "$TEMP"
