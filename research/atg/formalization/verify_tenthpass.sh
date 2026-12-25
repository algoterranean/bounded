#!/usr/bin/env bash
# Independent reproducible compile of the tenth-pass sources, using a temporary
# import directory. Does not alter the historical project's lakefile or toolchain.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
base=${1:-$root/.local/mathlib/mathlib4}
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
actual=$(lean --version)
echo "$actual"
[[ "$actual" == *"version 4.26.0"* ]] || { echo "Expected Lean 4.26.0" >&2; exit 1; }
test "$(git -C "$base" rev-parse HEAD)" = 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
compile_core() {
  printf '\n>>> %s\n' "$1"
  lean --root="$here" -o "$build/${1%.lean}.olean" "$here/$1"
}
compile_mathlib() {
  printf '\n>>> %s (Mathlib)\n' "$1"
  (cd "$base" && lake env lean --root="$here" -o "$build/${1%.lean}.olean" "$here/$1")
}
for f in TwoSortedSemantics.lean BoundedSelectorEval.lean BoundedFormulaCircuit.lean BoundedCircuitComposition.lean TwoSortedProof.lean V0Syntax.lean PaperI.lean PaperINativeFormula.lean PaperIRankFormula.lean PaperIDynamicProof.lean PaperITransitionProof.lean PaperILiveProof.lean PaperII.lean PaperIPrefixCNF.lean PaperIPrefixBudget.lean PaperIINativeLCC.lean PaperIILoader.lean PaperIIComparator.lean PaperIIKeyMove.lean PaperIIFiniteList.lean PaperIIGeneratedList.lean PaperIII.lean PaperIIITrace.lean PaperIIINative.lean PaperIIIMarked.lean PaperIIIModSyntax.lean PaperIIIModNative.lean PaperIIIModEntail.lean PaperIIIV0Arith.lean PaperIIIV0Mod.lean PaperIIIBitGuard.lean PaperIIIV0MoreArith.lean PaperIIINativeScanFormula.lean PaperIIINativeOnly.lean PaperIIIBitGuardModel.lean RankOneModCertificate.lean GrammarRecords.lean AnchorCollision.lean UniqueCoverIdeal.lean FiberTypeRestriction.lean RelativeCoatom.lean CoatomDiagonal.lean WitnessGateDiagonal.lean ConflictFamily.lean NamedHullAbsoluteness.lean ChoiceHull.lean; do
  compile_core "$f"
done
for f in MathlibModelTheorySmoke.lean NonstandardArithmetic.lean NonstandardStrings.lean CoordinateSelector.lean CanonicalStrings.lean BoundedCanonicalTransfer.lean CanonicalV0Proof.lean PowerCut.lean PowerCutProof.lean StandardV0.lean MonotoneTV0.lean PaperIIIModTheory.lean PowerGrammarHorizon.lean GrammarCut.lean GrammarCYK.lean GrammarBounded.lean GrammarPumping.lean GrammarLowerStandard.lean GrammarField.lean GrammarWidth.lean GrammarRecordCheck.lean GrammarListCheck.lean GrammarArbitraryCYK.lean GrammarPackedFields.lean GrammarWholeFormula.lean GrammarPhysicalRows.lean GrammarProjection.lean GrammarRuleProjection.lean GrammarBundle.lean GrammarBundleCut.lean GrammarClosed.lean GrammarClosedFail.lean ChoiceHullCountable.lean CanonicalChoiceHull.lean CanonicalChoiceOmission.lean PaperIIExtension.lean PaperIIICRT.lean BilinearPath.lean RankOneStability.lean UnweightedAnchor.lean SparsePLSPoint.lean FiniteFieldChecks.lean FivePowerDegree.lean FivePowerQuotient.lean FivePowerPath.lean FiveFlatCode.lean FiveSquaringRecord.lean FiveBoundedRecord.lean FiveRecordModel.lean FiveRecordConsequences.lean PolynomialApproxComposition.lean ArbitraryFieldChecks.lean BooleanFieldApprox.lean BooleanTensorLower.lean BooleanTensorBasis.lean BooleanTensorSpan.lean BooleanCharacterError.lean PrimeCharacterField.lean CentralBinomialBounds.lean ResidueCharacterApprox.lean ShiftedResidueBits.lean CoordinateResourcePrograms.lean CoordinateResourceHull.lean CoordinateResourceModel.lean PaperIIINativeOnlyStandard.lean CoordinateNativeModTransfer.lean MixedGateCompiler.lean MixedGateFamilies.lean MixedFormulaFamilies.lean MixedProgramCompiler.lean OppositeModNetwork.lean OppositeModAsymptotic.lean MixedGateNetwork.lean MixedGateModLower.lean MixedPortfolioLower.lean PrimePowerHullIndependence.lean ProjectiveModPrefix.lean ProjectiveModRankOne.lean RankOneCertificateOrdinary.lean RankOneModIndependence.lean; do
  compile_mathlib "$f"
done
echo 'PASS: all tenth-pass source modules compiled. Inspect axiom audit and status for actual theorem scope.'
