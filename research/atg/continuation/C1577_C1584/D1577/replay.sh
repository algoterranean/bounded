#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/self_fold.py"
"${LEAN:-lean}" "$D/Fold.lean"
