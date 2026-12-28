#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/finite_cut.py"
"${LEAN:-lean}" "$D/FiniteCut.lean"
