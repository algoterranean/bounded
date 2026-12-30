#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2209_C2216/ROOT2215
L="$PWD/../toolchains/lean-4.26.0-linux/bin/lean"
cat research/atg/continuation/C2201_C2208/ROOT2207/ModularCover.lean "$D/Coset.lean" >/tmp/ROOT2215.lean
"$L" /tmp/ROOT2215.lean
PYTHONDONTWRITEBYTECODE=1 python -u "$D/check.py"
