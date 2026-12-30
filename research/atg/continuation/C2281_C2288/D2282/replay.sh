#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2281_C2288/D2282
../toolchains/lean-4.26.0-linux/bin/lean "$D/Hit.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
