#!/bin/bash
set -e
cd "$(dirname "$0")"
bash ../../C2089_C2096/G2092/extract.sh
cp /tmp/G2092base.lean /tmp/G2100base.lean
tail -n +2 ../../C2089_C2096/G2092/Global.lean >> /tmp/G2100base.lean
