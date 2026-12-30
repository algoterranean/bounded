#!/bin/sh
set -eu
cd "$(dirname "$0")"
"${LEAN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}" -o PositivePack2987.olean PositivePack2987.lean > lean.log 2>&1
cat lean.log
