#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
L="$(realpath "${LEAN_BIN:-../../../../../../toolchains/lean-4.26.0-linux/bin/lean}")"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
(cd ../../C2537_C2544/R2537 && "$L" -o "$D/NativeERSound2537.olean" NativeERSound2537.lean)>prior.log 2>&1
(cd ../../../formalization && "$L" -o "$D/PaperII.olean" PaperII.lean)>paperII.log 2>&1
LEAN_PATH="$D" "$L" LocalReceipt2580.lean >proof.log 2>&1
"$L" FirstLeftDFS2580.lean >dfs.log 2>&1
LEAN_PATH="$D" "$L" RawAddress2580.lean >raw.log 2>&1
python controls.py >controls.log
LEAN_PATH="$D" "$L" ReceiptFixture2580.lean >fixture.log 2>&1
! grep -E 'error:|sorryAx' prior.log paperII.log proof.log dfs.log raw.log fixture.log
