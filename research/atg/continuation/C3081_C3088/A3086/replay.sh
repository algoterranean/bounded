#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
D=research/atg/continuation/C3081_C3088/A3086
LEAN_PATH="$PWD/../recovered-cache/unpacked/seven-2417/olean" ../toolchains/lean-4.26.0-linux/bin/lean -j1 "$D/Core3086.lean"
python "$D/controls.py"
