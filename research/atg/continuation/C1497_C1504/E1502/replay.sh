#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
"$lean" "$here/AffineTransport.lean"
python "$here/affine_bank.py"
