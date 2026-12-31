#!/bin/bash
set -euo pipefail
D=research/atg/continuation/C3369_C3376/R3373
../toolchains/lean-4.26.0-linux/bin/lean -j1 "$D/LastYes3373.lean"
python -u "$D/controls.py"
