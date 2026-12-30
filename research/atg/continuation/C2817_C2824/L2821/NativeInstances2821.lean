import QuantDual2821
import Conventional2813
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2693
open Arithmetic (feval push)
set_option maxHeartbeats 2000000

-- Actual specialization of the exact conventional native failure matrix.
def failedInstance2821 (e d:Nat):DFormula:=
  twoInstance2821 (.neg pureSigma2Matrix2813) e d
def goodPairInstance2821 (e d:Nat):DFormula:=
  .all (.all (substF (instanceMatrixMap2821 e d) pureSigma2Matrix2813))

theorem failedInstanceProof2821 (h:¬PNP.Complexity.PeqNP)(e d:Nat):
    Nonempty (HilbertPA (failedInstance2821 e d)):=
  twoInstanceProof2821 (.neg matrixBound2813) ((standard_Pi2_2813 (fun _=>0)).mpr h) e d

theorem notGoodPairProof2821 (h:¬PNP.Complexity.PeqNP)(e d:Nat):
    Nonempty (HilbertPA (.neg (goodPairInstance2821 e d))):=
  twoInstanceNegUniversal2821 e d (failedInstanceProof2821 h e d)

-- Actual native positive sentence ∃e∃d good(e,d) together with PA's
-- proofs of the negation of every fixed standard pair instance. The
-- finite-extension predicate here is a two-variable omega-inconsistency
-- witness, not silently a single-variable omega-rule derivation.
def PairOmegaWitness2821 (body:DFormula):Prop:=
  ∀e d:Nat,Nonempty (HilbertPA (.neg (.all (.all (substF (instanceMatrixMap2821 e d) body)))))

theorem nativePairOmega2821 (h:¬PNP.Complexity.PeqNP):
    PairOmegaWitness2821 pureSigma2Matrix2813:=notGoodPairProof2821 h

-- Semantic consequence: positive PA models under standard P≠NP can
-- have no all-standard code and degree witness pair.
theorem noStandardPairInPositive2821 (h:¬PNP.Complexity.PeqNP)
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)(e d:Nat):
    ¬feval A ρ (goodPairInstance2821 e d):=by
  obtain ⟨p⟩:=notGoodPairProof2821 h e d
  exact hilbert_sound2805 A P ρ p

#print axioms failedInstanceProof2821
#print axioms notGoodPairProof2821
#print axioms nativePairOmega2821
#print axioms noStandardPairInPositive2821
end ATG.PAResearch.L2781
