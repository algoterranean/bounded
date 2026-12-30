#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2057_C2064/G2060/extract.sh
cp /tmp/G2060base.lean /tmp/G2068base.lean
tail -n +3 ../../C2057_C2064/G2060/Transport.lean >> /tmp/G2068base.lean
