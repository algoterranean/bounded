#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
L="$(realpath "${LEAN_BIN:-../../../../../../toolchains/lean-4.26.0-linux/bin/lean}")"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
(cd ../../../formalization && "$L" -o "$D/PaperII.olean" PaperII.lean)>paperII.log 2>&1
LEAN_PATH="$D" "$L" PaddedMenu2540.lean >proof.log 2>&1
"$L" MenuCost2540.lean >cost.log 2>&1
! grep -E 'error:|sorryAx' paperII.log proof.log cost.log
python controls.py >controls.log
