#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2233_C2240/D2234
../toolchains/lean-4.26.0-linux/bin/lean "$D/Repair.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
