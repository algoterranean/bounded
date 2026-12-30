#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
L=$(realpath ../../../../../toolchains/lean-4.26.0-linux/bin/lean)
B=$PWD
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
export LEAN_PATH="$TMP:/tmp/x2560-R-olean"
for m in ByteCore2561 RawWidth2561 RecordSound2561 FinalSound2561 OriginalEq2561 OriginalSound2561 Controls2561; do
  (cd "$B/R2561" && "$L" -o "$TMP/$m.olean" "$m.lean") > "$B/X2568/$m.log" 2>&1
done
