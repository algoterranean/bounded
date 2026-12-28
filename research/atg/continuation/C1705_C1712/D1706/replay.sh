#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/hard_window.py"
"${LEAN:-lean}" "$D/Window.lean"
