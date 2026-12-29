#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2273_C2280/D2274
../toolchains/lean-4.26.0-linux/bin/lean "$D/Local.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
