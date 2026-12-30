#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2161_C2168/G2164/extract.sh
cp /tmp/G2164base.lean /tmp/G2172base.lean
tail -n +2 ../../C2161_C2168/G2164/Packed.lean >> /tmp/G2172base.lean
