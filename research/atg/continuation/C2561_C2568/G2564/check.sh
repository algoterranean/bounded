#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
L="$(realpath "${LEAN_BIN:-../../../../../../toolchains/lean-4.26.0-linux/bin/lean}")"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
"$L" DistinctWitness2564.lean >proof.log 2>&1
"$L" RankBudget2564.lean >cost.log 2>&1
(cd ../../../formalization && "$L" -o "$D/PaperII.olean" PaperII.lean)>paperII.log 2>&1
LEAN_PATH="$D" "$L" RawAmbiguity2564.lean >raw.log 2>&1
! grep -E 'error:|sorryAx' proof.log cost.log raw.log paperII.log
python controls.py >controls.log
