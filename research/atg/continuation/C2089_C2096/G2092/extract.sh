#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2081_C2088/G2084/extract.sh
cp /tmp/G2084base.lean /tmp/G2092base.lean
for f in Cycle Occurrence Shared; do tail -n +2 "../../C2081_C2088/G2084/$f.lean" >> /tmp/G2092base.lean; done
tail -n +3 ../../C2081_C2088/G2084/Address.lean >> /tmp/G2092base.lean
tail -n +2 ../../C2081_C2088/G2084/ClauseIndex.lean >> /tmp/G2092base.lean
