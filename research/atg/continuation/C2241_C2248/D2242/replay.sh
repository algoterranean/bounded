#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2241_C2248/D2242
../toolchains/lean-4.26.0-linux/bin/lean "$D/Trellis.lean"
PYTHONDONTWRITEBYTECODE=1 python "$D/check.py"
