#!/usr/bin/env bash
set -euo pipefail
# LEAN may be set to the pinned Lean 4.26.0 executable.
LEAN="${LEAN:-lean}"
HERE="$(cd "$(dirname "$0")" && pwd)"
FORM="$(cd "$HERE/../../../formalization" && pwd)"
BUILD="$(mktemp -d /tmp/l1668-replay-XXXXXX)"
trap 'rm -rf "$BUILD"' EXIT
(cd "$FORM"; "$LEAN" -o "$BUILD/PaperI.olean" PaperI.lean)
(cd "$FORM"; LEAN_PATH="$BUILD" "$LEAN" -o "$BUILD/PaperIILoader.olean" PaperIILoader.lean)
(cd "$HERE"; LEAN_PATH="$BUILD" "$LEAN" TerminalBridge.lean; "$LEAN" LogicalBridge.lean)
