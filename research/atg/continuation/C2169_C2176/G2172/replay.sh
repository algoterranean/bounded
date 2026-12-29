#!/bin/bash
set -e
cd "$(dirname "$0")"
bash extract.sh
LEAN=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
(cd /tmp && "$LEAN" -o G2172base.olean G2172base.lean)>baseline.log
LEAN_PATH=/tmp "$LEAN" Chronology.lean
