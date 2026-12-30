#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2113_C2120/G2116/extract.sh
cp /tmp/G2116base.lean /tmp/G2124base.lean
tail -n +2 ../../C2113_C2120/G2116/Lazy.lean >> /tmp/G2124base.lean
