#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2105_C2112/G2108/extract.sh
cp /tmp/G2108base.lean /tmp/G2116base.lean
tail -n +2 ../../C2105_C2112/G2108/Memo.lean >> /tmp/G2116base.lean
