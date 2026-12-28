#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/split_er.py"
"${LEAN:-lean}" "$D/Split.lean"
