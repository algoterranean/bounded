#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cont=$(cd "$here/../.." && pwd)
lean=$(realpath "$1")
build=$(realpath -m "$2")
bash "$cont/C1441_C1448/E1446/replay.sh" "$lean" "$build"
export LEAN_PATH="$build"
for m in BodyLive BodyOrientation ModeProbe ModeBodyLink ModeBodyLive BodyDispatchLink WidenBodyFull FullBodyLive; do
  log="$build/$m.log"
  "$lean" -o "$build/$m.olean" "$here/$m.lean" > "$log" 2>&1
  if grep -q sorryAx "$log"; then cat "$log"; exit 1; fi
  echo "PASS $m"
done
