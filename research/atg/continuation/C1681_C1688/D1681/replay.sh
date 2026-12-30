#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/early_padding.py"
"${LEAN:-lean}" "$D/Early.lean"
