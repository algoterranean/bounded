#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; ROLE="$PWD"; REPO=$(git rev-parse --show-toplevel)
cd "$REPO"
../toolchains/lean-4.26.0-linux/bin/lean "$ROLE/Witness3337.lean"
python -u "$ROLE/controls.py"
python -u "$ROLE/codec_controls.py"
