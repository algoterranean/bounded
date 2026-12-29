#!/bin/bash
set -e
cd "$(dirname "$0")/.."
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
export PYTHONDONTWRITEBYTECODE=1
for d in ROOT2063 R2057 L2062 Z2059 A2061; do
 echo "===== $d ====="
 (cd "$d"; sha256sum -c SHA256SUMS.txt; for f in *.lean; do [ ! -f "$f" ] || "$L" "$f"; done; [ ! -f check.py ] || python3 check.py)
done
echo ===== Z2059 receipt replay =====
(cd Z2059; bash replay_receipt.sh)
echo ===== D2058 =====
(cd D2058; sha256sum -c SHA256SUMS.txt; python3 extract.py; "$L" /tmp/D2058-Object.lean)
echo ===== G2060 =====
(cd G2060; sha256sum -c SHA256SUMS.txt; bash replay.sh; python3 control.py)
