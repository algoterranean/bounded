#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
L="$(realpath "${LEAN_BIN:-../../../../../../toolchains/lean-4.26.0-linux/bin/lean}")"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
(cd ../../C2513_C2520/G2516 && "$L" -o "$D/GradeForcing2516.olean" GradeForcing2516.lean)>prior.log 2>&1
LEAN_PATH="$D" "$L" WindowTransport2524.lean >proof.log 2>&1
! grep -E 'error:|sorryAx' prior.log proof.log
python controls.py >controls.log
