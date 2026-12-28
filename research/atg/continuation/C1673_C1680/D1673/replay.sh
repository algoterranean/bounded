#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/backward_guard.py"
"${LEAN:-lean}" "$D/Backward.lean"
