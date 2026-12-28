#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/recovery_funnel.py"
"${LEAN:-lean}" "$D/Recovery.lean"
