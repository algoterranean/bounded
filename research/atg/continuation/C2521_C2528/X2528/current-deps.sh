#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
repo="$(cd ../../../.. && pwd)"
lean="${LEAN_BIN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$repo/research/atg/continuation/C2513_C2520/L2517:/workspace/scratch/b5b7365c2bdb/recovered-cache/unpacked/seven-2417/olean:$repo/.replication/mathlib4/.lake/build/lib/lean:$(find "$repo/.replication/mathlib4/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
(cd ../C2513_C2520/G2516; "$lean" -o "$tmp/GradeForcing2516.olean" GradeForcing2516.lean)
echo '=== current G2524 ==='
"$lean" G2524/WindowTransport2524.lean
echo '=== current ROOT2527 ==='
"$lean" ROOT2527/Avoid.lean
for n in PAAlgebra2525 PAOrder2525 PADivision2525 PAExpansion2525 PACong2525 PAChinese2525 PABetaCommon2525 PABetaFinal2525 PANative2525; do
  echo "=== current L2525/$n.lean ==="
  if test -f "L2525/$n.lean"; then "$lean" -o "$tmp/$n.olean" "L2525/$n.lean"; else echo "PENDING $n"; fi
done
