#!/bin/bash
set -e
cd "$(dirname "$0")"
bash extract.sh
cp /tmp/G2124base.lean /tmp/G2124run.lean
tail -n +2 BitBudget.lean >> /tmp/G2124run.lean
/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean /tmp/G2124run.lean
