#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/width_dfa.py"
"${LEAN:-lean}" "$D/WidthDFA.lean"
