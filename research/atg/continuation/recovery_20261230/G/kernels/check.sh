#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
L="${LEAN_BIN:-lean}"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
"$L" -o "$D/GradedTruth2484.olean" GradedTruth2484.lean
LEAN_PATH="$D" "$L" FiniteReflection2500.lean
"$L" Amplification2492.lean
"$L" Plateau2508.lean
