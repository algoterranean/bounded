#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
BASE=$PWD
P=$BASE/research/atg/continuation/C2617_C2624/Z2619
L=$BASE/../toolchains/lean-4.26.0-linux/bin/lean
C=$(mktemp -d)
trap 'rm -rf "$C"' EXIT
"$L" -o "$C/EFNative2545.olean" "$BASE/research/atg/continuation/C2545_C2552/R2545/EFNative2545.lean"
LEAN_PATH="$C" "$L" "$P/Padding2619.lean"
