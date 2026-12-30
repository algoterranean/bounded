#!/bin/bash
set -eu
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
atg="$(CDPATH= cd -- "$here/../../.." && pwd)"
if [ -z "${LEAN-}" ]; then LEAN=lean; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
cd "$atg/formalization"
"$LEAN" -o "$tmp/PaperII.olean" PaperII.lean
cd "$here"
for n in FiniteRosterRecovered NativeRosterRecovered IntegerATARecovered TensorRecovered; do
  "$LEAN" -o "$tmp/$n.olean" "$n.lean"
done
