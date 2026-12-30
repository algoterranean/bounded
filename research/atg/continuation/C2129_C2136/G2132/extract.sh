#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2121_C2128/G2124/extract.sh
cp /tmp/G2124base.lean /tmp/G2132base.lean
tail -n +2 ../../C2121_C2128/G2124/BitBudget.lean >> /tmp/G2132base.lean
