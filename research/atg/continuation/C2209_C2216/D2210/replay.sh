#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
P=$PWD/research/atg/continuation
D=$P/C2209_C2216/D2210
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
export PYTHONDONTWRITEBYTECODE=1
"$L" "$D/SepCount.lean"
python "$P/C2161_C2168/Z2163/extract.py"
mkdir -p /tmp/D2210-base
cp /tmp/Z2163-base.lean /tmp/D2210-base/Z2163base.lean
(cd /tmp/D2210-base; "$L" -o Z2163base.olean Z2163base.lean)
LEAN_PATH=/tmp/D2210-base "$L" "$D/Source.lean"
LEAN_PATH=/tmp/D2210-base "$L" "$D/SourceControls.lean"
python "$D/check.py"
