#!/bin/bash
set -eu
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
root="$(CDPATH= cd -- "$here/../../../../.." && pwd)"
if [ -z "${LEAN-}" ]; then LEAN=lean; fi
if [ -z "${ARCHIVE_OLEAN-}" ]; then ARCHIVE_OLEAN="$root/../recovered-cache/unpacked/seven-2417/olean"; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$ARCHIVE_OLEAN"
cd "$here"
for n in MarkedPA2517 SubPA2517 FullPA2517 CanonicalPA2517 ModelPA2517 MarkedModel2517 FullModel2517 LengthModel2517 LengthUnique2517; do
  "$LEAN" -o "$tmp/$n.olean" "$n.lean"
done
# Official restored pinned Mathlib paths for the actual native named import.
if [ -z "${MATHLIB_LEAN_PATH-}" ]; then MATHLIB_LEAN_PATH="$(cat "$root/.replication/mathlib-restoration/lean-path.txt")"; fi
LEAN_PATH="$LEAN_PATH:$MATHLIB_LEAN_PATH" "$LEAN" -o "$tmp/NamedNativePA2517.olean" NamedNativePA2517.lean
