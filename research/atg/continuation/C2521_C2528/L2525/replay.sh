#!/bin/bash
set -eu
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
root="$(CDPATH= cd -- "$here/../../../../.." && pwd)"
M="$(CDPATH= cd -- "$here/../../C2513_C2520/L2517" && pwd)"
if [ -z "${LEAN-}" ]; then LEAN=lean; fi
if [ -z "${ARCHIVE_OLEAN-}" ]; then ARCHIVE_OLEAN="$root/../recovered-cache/unpacked/seven-2417/olean"; fi
if [ -z "${MATHLIB_LEAN_PATH-}" ]; then MATHLIB_LEAN_PATH="$(cat "$root/.replication/mathlib-restoration/lean-path.txt")"; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$M:$ARCHIVE_OLEAN"
cd "$here"
for n in PAAlgebra2525 PAOrder2525 PADivision2525 PAExpansion2525 PACong2525 PAChinese2525 PABetaCommon2525 PABetaFinal2525; do
  "$LEAN" -o "$tmp/$n.olean" "$n.lean"
done
LEAN_PATH="$LEAN_PATH:$MATHLIB_LEAN_PATH" "$LEAN" -o "$tmp/PANative2525.olean" PANative2525.lean
