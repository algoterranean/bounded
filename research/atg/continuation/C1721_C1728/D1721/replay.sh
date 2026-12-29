#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/clock_wrap.py"
"${LEAN:-lean}" "$D/FixedCut.lean"
