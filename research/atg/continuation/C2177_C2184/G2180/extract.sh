#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2169_C2176/G2172/extract.sh
cp /tmp/G2172base.lean /tmp/G2180base.lean
tail -n +2 ../../C2169_C2176/G2172/Chronology.lean >> /tmp/G2180base.lean
