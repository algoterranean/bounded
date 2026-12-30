#!/usr/bin/env bash
set -euo pipefail
B=$(cd "$(dirname "$0")/../../../../.." && pwd)
D=$(cd "$(dirname "$0")" && pwd)
cd "$D"
"$B/../toolchains/lean-4.26.0-linux/bin/lean" Hull2783.lean
python controls.py
