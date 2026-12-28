#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cont=$(cd "$here/../.." && pwd)
lean=$(realpath "$1")
build=$(realpath -m "$2")
python "$cont/C1329_C1336/E1333/replay_std_native.py" --lean "$lean" --build "$build"
export LEAN_PATH="$build"
"$lean" -o "$build/Diagram.olean" "$cont/C1465_C1472/E1470/Diagram.lean" > "$build/DiagramProof.log" 2>&1
"$lean" "$here/SourceExport.lean" > "$build/SourceExport.log" 2>&1
if grep -q sorryAx "$build/SourceExport.log"; then cat "$build/SourceExport.log"; exit 1; fi
python "$here/placed.py" --source-log "$build/SourceExport.log" --output "$build/placed_model.json"
