#!/bin/bash
set -eu
D=$(dirname "$(realpath "$0")")
BUILD=${BUILD:-"$(mktemp -d)"}
python "$D/normalize.py"
"${LEAN:-lean}" -o "$BUILD/PaperII.olean" "$D/../../../formalization/PaperII.lean"
LEAN_PATH="$BUILD" "${LEAN:-lean}" "$D/Normalize.lean"
