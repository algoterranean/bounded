#!/bin/bash
set -e
cd "$(dirname "$0")/.."
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
export PYTHONDONTWRITEBYTECODE=1
for d in ROOT2087 R2081 L2086 A2085; do
 echo "==== $d ===="
 (cd "$d";sha256sum -c SHA256SUMS.txt;for f in *.lean;do "$L" "$f";done;python3 check.py)
done
(cd Z2083;sha256sum -c SHA256SUMS.txt;"$L" Forest.lean;python3 mass.py;python3 actual.py;bash replay_receipt.sh)
(cd D2082;sha256sum -c SHA256SUMS.txt;python3 extract.py;"$L" /tmp/D2082-SourceIND.lean)
(cd G2084;sha256sum -c SHA256SUMS.txt;bash replay.sh;python3 control.py)
