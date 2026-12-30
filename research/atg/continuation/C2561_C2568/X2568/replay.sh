#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
B=$(pwd)
REPO=$(realpath ../../../../)
L=$(realpath ../../../../../toolchains/lean-4.26.0-linux/bin/lean)
A="$B/X2568"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
# Independent principal core replays with fresh log destinations.
for mod in A2566/ParityTrace Z2563/PersistentTail2563 ROOT2567/CompactModel ROOT2567/ATASlice G2564/DistinctWitness2564 G2564/RankBudget2564; do
  "$L" "$B/$mod.lean" >"$A/$(basename "$mod").log" 2>&1
done
# Actual archive source dependency rebuilt (not counted among new checks).
(cd "$REPO/research/atg/formalization" && "$L" -o "$TMP/PaperII.olean" PaperII.lean) >"$A/PaperII-dependency.log" 2>&1
LEAN_PATH="$TMP" "$L" "$B/G2564/RawAmbiguity2564.lean" >"$A/RawAmbiguity2564.log" 2>&1
# Pinned actual binary proof source imports; prior modules untouched.
M=$(cat "$REPO/.replication/mathlib-restoration/lean-path.txt")
P="$REPO/../recovered-cache/unpacked/seven-2417/olean"
D="$REPO/research/atg/continuation"
export LEAN_PATH="$TMP:$D/C2553_C2560/L2557:$D/C2545_C2552/L2549:$D/C2537_C2544/L2541:$D/C2529_C2536/L2533:$D/C2521_C2528/L2525:$D/C2513_C2520/L2517:$P:$M"
for mod in PowerLaws2565 LengthLaws2565 BaseAx2565 NotationAx2565 BinaryFormula2565 AllAx2565; do
  "$L" -o "$TMP/$mod.olean" "$B/L2565/$mod.lean" >"$A/$mod.log" 2>&1
done
(cd "$D/C2417_C2424/G2420" && "$L" -o "$TMP/PIND.olean" PIND.lean && "$L" -o "$TMP/Collection.olean" Collection.lean) >"$A/D-collection-dependency.log" 2>&1
(cd "$D/C2553_C2560/D2554" && "$L" -o "$TMP/DependentPack.olean" DependentPack.lean && "$L" -o "$TMP/FormedPack.olean" FormedPack.lean) >"$A/FormedPack-dependency.log" 2>&1
"$L" "$B/D2562/RowVerifier.lean" >"$A/RowVerifier.log" 2>&1
