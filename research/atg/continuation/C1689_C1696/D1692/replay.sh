#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/AcceptTrace.py"
"${LEAN:-lean}" "$D/MachineBridge.lean"
