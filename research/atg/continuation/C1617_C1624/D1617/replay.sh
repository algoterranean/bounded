#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/finite_replay.py"
"${LEAN:-lean}" "$D/FiniteReplay.lean"
