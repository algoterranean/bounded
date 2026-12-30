#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/anticipate.py"
"${LEAN:-lean}" "$D/Anticipate.lean"
