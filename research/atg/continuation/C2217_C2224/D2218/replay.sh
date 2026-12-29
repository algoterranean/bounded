#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
P=$PWD/research/atg/continuation
D=$P/C2217_C2224/D2218
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
mkdir -p /tmp/D2218-base
cp "$P/C2209_C2216/D2210/SepCount.lean" /tmp/D2218-base/
(cd /tmp/D2218-base; "$L" -o SepCount.olean SepCount.lean)
LEAN_PATH=/tmp/D2218-base "$L" "$D/AffineFiber.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
