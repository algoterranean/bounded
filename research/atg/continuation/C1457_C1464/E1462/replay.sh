#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cont=$(cd "$here/../.." && pwd)
lean=$(realpath "$1")
build=$(realpath -m "$2")
bash "$cont/C1449_C1456/E1454/replay.sh" "$lean" "$build"
export LEAN_PATH="$build"
for m in DestinationEmit TailSpec; do
  "$lean" -o "$build/$m.olean" "$here/$m.lean" > "$build/$m.log" 2>&1
  if grep -q sorryAx "$build/$m.log"; then cat "$build/$m.log"; exit 1; fi
  echo "PASS $m"
done
