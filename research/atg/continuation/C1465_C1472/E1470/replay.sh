#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cont=$(cd "$here/../.." && pwd)
lean=$(realpath "$1")
build=$(realpath -m "$2")
# E1333 chain supplies actual PaperI, PaperII, Loader, FirstTerminalNative.
python "$cont/C1329_C1336/E1333/replay_std_native.py" --lean "$lean" --build "$build"
export LEAN_PATH="$build"
"$lean" -o "$build/Diagram.olean" "$here/Diagram.lean" > "$build/DiagramProof.log" 2>&1
if grep -q sorryAx "$build/DiagramProof.log"; then cat "$build/DiagramProof.log"; exit 1; fi
"$lean" "$here/Controls.lean" > "$build/Controls.log" 2>&1
"$lean" "$here/CacheControls.lean" > "$build/CacheControls.log" 2>&1
cat "$build"/{DiagramProof,Controls,CacheControls}.log
