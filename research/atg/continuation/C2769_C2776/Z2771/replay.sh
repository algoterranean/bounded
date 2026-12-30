#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
lean="${1:-$root/../toolchains/lean-4.26.0-linux/bin/lean}"
"$lean" "$(dirname "$0")/SeparatorTeacher2771.lean"
python "$(dirname "$0")/controls.py"
