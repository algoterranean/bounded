#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/replay_branch.py"
"${LEAN:-lean}" "$D/PrefixReplay.lean"
