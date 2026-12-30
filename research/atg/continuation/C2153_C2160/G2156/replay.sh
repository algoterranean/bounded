#!/bin/bash
set -e
cd "$(dirname "$0")"
python3 extract.py
LEAN=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
(cd /tmp && "$LEAN" -o G2156base.olean G2156base.lean)
LEAN_PATH=/tmp "$LEAN" StepMap.lean
