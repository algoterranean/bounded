#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2249_C2256/D2250
../toolchains/lean-4.26.0-linux/bin/lean "$D/Cut.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
