#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/affine_roster.py"
"${LEAN:-lean}" "$D/AffineRoster.lean"
