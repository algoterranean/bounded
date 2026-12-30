#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cont=$(cd "$here/../.." && pwd)
lean=$(realpath "$1")
build=$(realpath -m "$2")
python "$cont/C1329_C1336/E1333/replay_std_native.py" --lean "$lean" --build "$build"
export LEAN_PATH="$build"
"$lean" -o "$build/Diagram.olean" "$cont/C1465_C1472/E1470/Diagram.lean" > "$build/DiagramProof.log" 2>&1
"$lean" "$here/NestedParity.lean" > "$build/NestedParity.log" 2>&1
if grep -q sorryAx "$build/NestedParity.log"; then cat "$build/NestedParity.log"; exit 1; fi
python "$here/signed.py" --source-log "$build/NestedParity.log" --output "$build/signed_model.json"
