#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/minimal_core.py"
"${LEAN:-lean}" "$D/MinimalCore.lean"
