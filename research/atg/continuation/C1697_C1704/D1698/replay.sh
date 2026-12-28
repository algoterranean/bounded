#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/safety_slice.py"
"${LEAN:-lean}" "$D/Slice.lean"
