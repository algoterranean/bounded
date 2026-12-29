#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2073_C2080/G2076/extract.sh
cp /tmp/G2076base.lean /tmp/G2084base.lean
tail -n +2 ../../C2073_C2080/G2076/Producer.lean >> /tmp/G2084base.lean
