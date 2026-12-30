#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2289_C2296/D2290
../toolchains/lean-4.26.0-linux/bin/lean "$D/Binary.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
PYTHONDONTWRITEBYTECODE=1 python "$D/early_probe.py"
