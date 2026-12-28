#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/relative.py"
"${LEAN:-lean}" "$D/Relative.lean"
