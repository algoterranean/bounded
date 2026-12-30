#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/factory.py"
"${LEAN:-lean}" "$D/Factory.lean"
