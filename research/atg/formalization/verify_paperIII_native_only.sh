#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." ; pwd)
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
lean --version
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
for a in TwoSortedSemantics TwoSortedProof V0Syntax PaperI PaperINativeFormula PaperIIITrace PaperIIIModSyntax PaperIIIModEntail PaperIIIModNative PaperIIIV0Arith PaperIIIV0Mod PaperIIIV0MoreArith PaperIIINativeScanFormula PaperIIINativeOnly; do
  lean --root="$here" -o "$tmp/$a.olean" "$here/$a.lean"
done
cd "$root/.local/mathlib/mathlib4"
for a in NonstandardArithmetic NonstandardStrings CanonicalStrings BoundedCanonicalTransfer CanonicalV0Proof PowerCut PowerCutProof StandardV0; do
  lake env lean --root="$here" -o "$tmp/$a.olean" "$here/$a.lean"
done
lake env lean "$here/PaperIIINativeOnlyStandard.lean"
