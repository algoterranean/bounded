#!/bin/bash
set -e
cd "$(dirname "$0")"
python3 ../../C2033_C2040/G2036/extract.py >/dev/null
TEMP=$(mktemp /tmp/G2052.XXXXXX.lean)
cp /tmp/G2036-formed.lean "$TEMP"
tail -n +2 ../../C2033_C2040/G2036/Correctness.lean >> "$TEMP"
tail -n +2 ../../C2041_C2048/G2044/Uniform.lean >> "$TEMP"
cat ../../C2041_C2048/G2044/Adapter.lean >> "$TEMP"
tail -n +2 Complete.lean >> "$TEMP"
/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean "$TEMP"
