#!/bin/bash
set -eo pipefail
TARGET=research/atg/continuation/C3345_C3352/R3349
set --
source research/atg/continuation/C3321_C3328/L3321/replay.sh
../toolchains/lean-4.26.0-linux/bin/lean -j1 "$TARGET/PowerCut3349.lean"
python -u "$TARGET/controls.py"
