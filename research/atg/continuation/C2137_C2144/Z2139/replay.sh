#!/bin/bash
set -e
cd "$(dirname "$0")"
SELF="$PWD"
bash ../../C2065_C2072/G2068/extract.sh
mkdir -p /tmp/Z2139-baseline
cp /tmp/G2068base.lean /tmp/Z2139-baseline/Z2139base.lean
tail -n +2 ../../C2065_C2072/G2068/Compile.lean >> /tmp/Z2139-baseline/Z2139base.lean
tail -n +2 Bridge.lean >> /tmp/Z2139-baseline/Z2139base.lean
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
(cd /tmp/Z2139-baseline && "$L" -o Z2139base.olean Z2139base.lean)
LEAN_PATH=/tmp/Z2139-baseline "$L" "$SELF/Packet.lean"
