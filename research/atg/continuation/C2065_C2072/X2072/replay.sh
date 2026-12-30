#!/bin/bash
set -e
cd "$(dirname "$0")/.."
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
export PYTHONDONTWRITEBYTECODE=1
for d in ROOT2071 R2065 L2070 Z2067 A2069; do
 echo "==== $d ===="
 (cd "$d";sha256sum -c SHA256SUMS.txt;for f in *.lean; do "$L" "$f"; done;python3 check.py)
done
(cd Z2067;bash replay_receipt.sh)
(cd D2066;sha256sum -c SHA256SUMS.txt;python3 extract.py;"$L" /tmp/D2066-Object.lean)
(cd G2068;sha256sum -c SHA256SUMS.txt;bash replay.sh;python3 control.py)
# A2069 heavy prefix.py independently rerun by root, not by this auditor.
