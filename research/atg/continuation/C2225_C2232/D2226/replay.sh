#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2225_C2232/D2226
../toolchains/lean-4.26.0-linux/bin/lean "$D/Template.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
