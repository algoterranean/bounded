#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2193_C2200/D2194
../toolchains/lean-4.26.0-linux/bin/lean "$D/RankObstruction.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
