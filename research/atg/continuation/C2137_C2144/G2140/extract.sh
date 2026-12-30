#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2129_C2136/G2132/extract.sh
cp /tmp/G2132base.lean /tmp/G2140base.lean
tail -n +2 ../../C2129_C2136/G2132/BitDAG.lean >> /tmp/G2140base.lean
