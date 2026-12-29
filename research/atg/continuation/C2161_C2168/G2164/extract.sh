#!/bin/bash
set -e
cd "$(dirname "$0")"
python3 ../../C2153_C2160/G2156/extract.py
cp /tmp/G2156base.lean /tmp/G2164base.lean
tail -n +2 ../../C2153_C2160/G2156/StepMap.lean >> /tmp/G2164base.lean
