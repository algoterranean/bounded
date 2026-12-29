#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2265_C2272/D2266
../toolchains/lean-4.26.0-linux/bin/lean "$D/PointTree.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
