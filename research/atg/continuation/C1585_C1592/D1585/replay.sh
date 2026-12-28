#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/menu_fold.py"
"${LEAN:-lean}" "$D/MenuFold.lean"
