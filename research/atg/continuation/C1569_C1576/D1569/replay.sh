#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/kernel.py"
"${LEAN:-lean}" "$D/Kernel.lean"
