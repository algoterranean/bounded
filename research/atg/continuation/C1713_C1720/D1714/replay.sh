#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/mask_window.py"
"${LEAN:-lean}" "$D/Mask.lean"
