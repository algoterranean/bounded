#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../../../.." && pwd)"
cd "$ROOT"
export PATH="/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin:$PATH"
ML="$ROOT/.replication/mathlib4"
OUT="$ROOT/.replication/seven-2439"
mkdir -p "$OUT"
LP="$OUT:$ROOT/.replication/seven-new:$ROOT/.replication/seven-syntax/olean:$ROOT/.replication/seven-2417/olean:$ROOT/research/atg/continuation/C2425_C2432/G2428/olean:$ROOT/research/atg/continuation/C2433_C2440/G2436/olean:$ML/.lake/build/lib/lean"
for pkg in "$ML"/.lake/packages/*; do LP="$LP:$pkg/.lake/build/lib/lean"; done
P="$ROOT/research/atg/continuation/C2433_C2440/ROOT2439"
for M in AdviceOldBridge AdviceOldBounded AdviceOldPhysical AdviceLiteralSAT AdviceSameSolver; do
  LEAN_PATH="$LP" lean -o "$OUT/$M.olean" "$P/$M.lean" > "$P/$M.log" 2>&1
  if grep -E 'error:|sorryAx|declaration uses .sorry.' "$P/$M.log"; then exit 1; fi
done
