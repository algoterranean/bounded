#!/bin/bash
set -euo pipefail
D=research/atg/continuation/C3361_C3368/R3365
../toolchains/lean-4.26.0-linux/bin/lean -j1 "$D/Selector3365.lean"
python -u "$D/controls.py"
