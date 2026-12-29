#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
cat ../../C2209_C2216/G2212/Topology.lean Selector.lean > /tmp/G2220.lean
L="$(pwd)/../../../../../../toolchains/lean-4.26.0-linux/bin/lean"
"$L" /tmp/G2220.lean
PYTHONDONTWRITEBYTECODE=1 python -u check.py
