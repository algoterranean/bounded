#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2201_C2208/D2202
../toolchains/lean-4.26.0-linux/bin/lean "$D/CutViews.lean"
../toolchains/lean-4.26.0-linux/bin/lean "$D/HalfRing.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
