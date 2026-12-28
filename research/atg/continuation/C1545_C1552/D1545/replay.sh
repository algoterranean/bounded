#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
python "$D/feedback.py"
"${LEAN:-lean}" "$D/Feedback.lean"
