#!/bin/bash
set -e
cd "$(dirname "$0")/.."
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
export PYTHONDONTWRITEBYTECODE=1
for d in ROOT2079 R2073 L2078 Z2075 A2077; do
 echo "==== $d ===="
 (cd "$d";sha256sum -c SHA256SUMS.txt;for f in *.lean;do "$L" "$f";done;python3 check.py)
done
(cd A2077;python3 mixed.py)
(cd Z2075;bash replay_receipt.sh)
(cd D2074;sha256sum -c SHA256SUMS.txt;python3 extract.py;"$L" /tmp/D2074-Object.lean)
(cd G2076;sha256sum -c SHA256SUMS.txt;bash replay.sh;python3 control.py)
