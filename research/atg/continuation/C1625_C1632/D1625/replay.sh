#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/funnel.py"
"${LEAN:-lean}" "$D/Funnel.lean"
