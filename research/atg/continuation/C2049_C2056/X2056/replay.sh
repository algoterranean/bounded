#!/bin/bash
set -e
cd "$(dirname "$0")/.."
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
export PYTHONDONTWRITEBYTECODE=1
for d in ROOT2055 R2049 L2054 Z2051 A2053; do
 echo "===== $d ====="
 (cd "$d"; [ ! -f SHA256SUMS.txt ] || sha256sum -c SHA256SUMS.txt; for f in *.lean; do "$L" "$f"; done; python3 check.py)
done
echo ===== D2050 =====
(cd D2050; [ ! -f SHA256SUMS.txt ] || sha256sum -c SHA256SUMS.txt; python3 extract.py; "$L" /tmp/D2050-Object.lean)
echo ===== G2052 =====
(cd G2052; [ ! -f SHA256SUMS.txt ] || sha256sum -c SHA256SUMS.txt; bash replay.sh)
