#!/bin/bash
set -e
cd "$(dirname "$0")"
bash extract.sh
cp /tmp/G2132base.lean /tmp/G2132run.lean
tail -n +2 BitDAG.lean >> /tmp/G2132run.lean
/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean /tmp/G2132run.lean
