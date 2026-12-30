#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
BASE=$PWD
P=$BASE/research/atg/continuation/C2601_C2608/Z2603
R=$BASE/research/atg/continuation
L=$BASE/../toolchains/lean-4.26.0-linux/bin/lean
C=$(mktemp -d)
trap 'rm -rf "$C"' EXIT
"$L" -o "$C/NativeERSound2537.olean" "$R/C2537_C2544/R2537/NativeERSound2537.lean"
# Both prior executables define the unqualified entry point main.
# Rename ONLY EF's unused executable entry point in a temp source;
# all actual parser/checker definitions and proofs remain unchanged.
sed 's/^def main /def efNativeMain /' "$R/C2545_C2552/R2545/EFNative2545.lean" > "$C/EFNative2545.lean"
(cd "$C"; "$L" -o EFNative2545.olean EFNative2545.lean)
"$L" "$P/SelectorModel2603.lean"
LEAN_PATH="$C" "$L" -o "$C/LiteralScan2603.olean" "$P/LiteralScan2603.lean"
LEAN_PATH="$C" "$L" "$P/Controls2603.lean"
