#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2065_C2072/G2068/extract.sh
cp /tmp/G2068base.lean /tmp/G2076base.lean
tail -n +2 ../../C2065_C2072/G2068/Compile.lean >> /tmp/G2076base.lean
