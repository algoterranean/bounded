#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/symbolic_guard.py"
"${LEAN:-lean}" "$D/Symbolic.lean"
