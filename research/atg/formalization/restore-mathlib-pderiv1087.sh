#!/usr/bin/env bash
set -euo pipefail
root="${1:-/workspace/scratch/b5b7365c2bdb}"
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
cd "$root/.local/mathlib/mathlib4"
for m in Mathlib/Algebra/MvPolynomial/Supported Mathlib/RingTheory/Derivation/Basic Mathlib/Algebra/MvPolynomial/Derivation Mathlib/Algebra/MvPolynomial/PDeriv; do
  if [ -f ".lake/build/lib/lean/$m.olean" ]; then continue; fi
  mkdir -p ".lake/build/lib/lean/$(dirname "$m")"
  lake env lean -DautoImplicit=false -Dexperimental.module=true -Dbackward.privateInPublic=true -Dbackward.proofsInPublic=true -DmaxSynthPendingDepth=3 --root=. -o ".lake/build/lib/lean/$m.olean" "$m.lean"
done
