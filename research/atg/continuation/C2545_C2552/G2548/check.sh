#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
L="$(realpath "${LEAN_BIN:-../../../../../../toolchains/lean-4.26.0-linux/bin/lean}")"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
(cd ../../../formalization && "$L" -o "$D/PaperII.olean" PaperII.lean)>paperII.log 2>&1
(cd ../../C2537_C2544/G2540 && LEAN_PATH="$D" "$L" -o "$D/PaddedMenu2540.olean" PaddedMenu2540.lean)>prior.log 2>&1
(cd ../../C2537_C2544/G2540 && "$L" -o "$D/MenuCost2540.olean" MenuCost2540.lean)>priorcost.log 2>&1
LEAN_PATH="$D" "$L" LogMenu2548.lean >proof.log 2>&1
LEAN_PATH="$D" "$L" LogMenuCost2548.lean >cost.log 2>&1
! grep -E 'error:|sorryAx' paperII.log prior.log priorcost.log proof.log cost.log
python controls.py >controls.log
