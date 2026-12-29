#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2257_C2264/D2258
../toolchains/lean-4.26.0-linux/bin/lean "$D/Tree.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
