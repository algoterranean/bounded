#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
lean --version
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
for a in TwoSortedSemantics TwoSortedProof V0Syntax PaperI PaperINativeFormula PaperIIITrace PaperIIIModSyntax PaperIIIModEntail PaperIIIModNative PaperIIIV0Arith PaperIIIV0Mod PaperIIIV0MoreArith PaperIIIBitGuard PaperIIIBitGuardModel PaperIIIPureBitLength PaperIIICNExponent PaperIIICNBare PaperIIICNBarePow PaperIIICNBareMask PaperIIICNBarePPow PaperIIICNBareRecords PaperIIICNBareInverse PaperIIICNBareAppend PaperIIICNBareTotal PaperIIICNBareLaws PaperIIICNBarePadding PaperIIINativeScanFormula PaperIIINativeOnly PaperIIICNBareNative PaperIIICNClosedGuard PaperIRankFormula PaperIDynamicProof PaperITransitionProof PaperIIIGenericScanRank PaperIIIGenericScanRows PaperIIIGenericScanStep PaperIIIGenericScanBlock PaperIIIGenericScanGlobal PaperIIIGenericScanResidue PaperIIIGenericScanHost PaperIIIGenericScanGrant; do
  lean --root="$here" -o "$tmp/$a.olean" "$here/$a.lean"
done
if [[ -n "${GUARDED_BUILD_PATH:-}" ]]; then
  export LEAN_PATH="$tmp:$GUARDED_BUILD_PATH"
  lean --root="$here" -o "$tmp/PaperIIIGenericScanSource.olean" "$here/PaperIIIGenericScanSource.lean"
else
  echo "Set GUARDED_BUILD_PATH to the compiled shared GuardedLiteralPrefixModel dependency chain (including its Mathlib environment) to replay the final actual source correspondence."
fi
