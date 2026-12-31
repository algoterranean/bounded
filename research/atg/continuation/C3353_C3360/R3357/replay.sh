#!/bin/bash
set -euo pipefail
D=research/atg/continuation/C3353_C3360/R3357
../toolchains/lean-4.26.0-linux/bin/lean -j1 "$D/PaidGenerator3357.lean"
python -u "$D/controls.py"
