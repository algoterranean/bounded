#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
repo="$(cd ../../../.. && pwd)"
lean="${LEAN_BIN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
for d in A2534 D2530 Z2531 ROOT2535 G2532;do
  for f in "$d"/*.lean;do
    if [[ "$f" == *RawNonregular* ]]; then continue;fi
    echo "=== $f ==="; "$lean" "$f"
  done
done
(cd "$repo/research/atg/formalization"; "$lean" -o "$T/PaperII.olean" PaperII.lean) > X2536/paperII-prior.log
echo '=== G2532/RawNonregular2532.lean ==='
LEAN_PATH="$T" "$lean" G2532/RawNonregular2532.lean
P="$repo/../recovered-cache/unpacked/seven-2417/olean";M=$(cat "$repo/.replication/mathlib-restoration/lean-path.txt")
export LEAN_PATH="$T:$repo/research/atg/continuation/C2521_C2528/L2525:$repo/research/atg/continuation/C2513_C2520/L2517:$P:$M"
for n in FiniteChoice2533 NativePA2533 MarkerPA2533 NativeCollection2533 ClockRoster2533;do
 echo "=== L2533/$n.lean ==="
 "$lean" -o "$T/$n.olean" "L2533/$n.lean"
done
