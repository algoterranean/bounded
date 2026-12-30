#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
repo="$(cd ../../../.. && pwd)"
lean="${LEAN_BIN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
for d in R2537 D2538 Z2539 G2540 A2542 ROOT2543;do
 for f in "$d"/*.lean;do
  if [[ "$f" == *PaddedMenu* ]]; then continue;fi
  echo "=== $f ==="; "$lean" "$f"
 done
done
(cd "$repo/research/atg/formalization"; "$lean" -o "$T/PaperII.olean" PaperII.lean) > X2544/paperII-prior.log
echo '=== G2540/PaddedMenu2540.lean ==='
LEAN_PATH="$T" "$lean" G2540/PaddedMenu2540.lean
P="$repo/../recovered-cache/unpacked/seven-2417/olean";M=$(cat "$repo/.replication/mathlib-restoration/lean-path.txt")
export LEAN_PATH="$T:$repo/research/atg/continuation/C2529_C2536/L2533:$repo/research/atg/continuation/C2521_C2528/L2525:$repo/research/atg/continuation/C2513_C2520/L2517:$P:$M"
for n in ClockLocal2541 ClockExtract2541 Power2541 ClipPower2541 NamedPower2541 CapExists2541;do
 echo "=== L2541/$n.lean ==="; "$lean" -o "$T/$n.olean" "L2541/$n.lean"
done
