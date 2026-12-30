#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
repo="$(cd ../../../.. && pwd)"
lean="${LEAN_BIN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}"
T="$(mktemp -d)";trap 'rm -rf "$T"' EXIT
for d in R2545 D2546 Z2547 A2550 ROOT2551;do
 for f in "$d"/*.lean;do
  if [[ "$f" == *NativeSplice* ]];then continue;fi
  echo "=== $f ===";"$lean" "$f"
 done
done
(cd ../C2537_C2544/R2537;"$lean" -o "$T/NativeERSound2537.olean" NativeERSound2537.lean) > X2552/R-prior.log
echo '=== D2546/NativeSplice.lean ==='
LEAN_PATH="$T" "$lean" D2546/NativeSplice.lean
(cd "$repo/research/atg/formalization";"$lean" -o "$T/PaperII.olean" PaperII.lean)>X2552/PaperII-prior.log
(cd ../C2537_C2544/G2540;LEAN_PATH="$T" "$lean" -o "$T/PaddedMenu2540.olean" PaddedMenu2540.lean;"$lean" -o "$T/MenuCost2540.olean" MenuCost2540.lean)>X2552/G-prior.log
for f in G2548/*.lean;do echo "=== $f ===";LEAN_PATH="$T" "$lean" "$f";done
P="$repo/../recovered-cache/unpacked/seven-2417/olean"; M=$(cat "$repo/.replication/mathlib-restoration/lean-path.txt")
export LEAN_PATH="$T:$repo/research/atg/continuation/C2537_C2544/L2541:$repo/research/atg/continuation/C2529_C2536/L2533:$repo/research/atg/continuation/C2521_C2528/L2525:$repo/research/atg/continuation/C2513_C2520/L2517:$P:$M"
for n in HalfShift2549 AppendBit2549 Comprehension2549 ClockPack2549 NamedEquiv2549 AlternativeD2549;do
 echo "=== L2549/$n.lean ===";"$lean" -o "$T/$n.olean" "L2549/$n.lean"
done
