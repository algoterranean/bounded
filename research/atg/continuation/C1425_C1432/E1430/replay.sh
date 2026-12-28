#!/usr/bin/env bash
# Arguments: Lean 4.26.0 executable, new empty build directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cont=$(cd "$here/../.." && pwd)
lean=$(realpath "$1")
build=$(realpath -m "$2")
bash "$cont/C1417_C1424/E1422/replay.sh" "$lean" "$build"
export LEAN_PATH="$build"
for m in ReadableLive CleanModeLive WidthOrientation WidthModeLink HeaderWidthMode FullLive; do
  log="$build/$m.log"
  "$lean" -o "$build/$m.olean" "$here/$m.lean" > "$log" 2>&1
  if grep -q sorryAx "$log"; then cat "$log"; exit 1; fi
  echo "PASS $m"
done
