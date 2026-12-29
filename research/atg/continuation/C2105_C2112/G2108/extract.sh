#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2097_C2104/G2100/extract.sh
cp /tmp/G2100base.lean /tmp/G2108base.lean
tail -n +2 ../../C2097_C2104/G2100/Forward.lean >> /tmp/G2108base.lean
