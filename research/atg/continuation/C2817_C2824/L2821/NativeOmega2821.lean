import NativeInstances2821
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)
set_option maxHeartbeats 1000000

-- Actual counterexample relation on the verified bounded matrix.
def counterexampleRel2821 (A:Arithmetic.{0})(e d z w:A.α):Prop:=
    ¬feval A (push w (push z (push d (push e (fun _=>A.zero))))) pureSigma2Matrix2813

theorem counterexampleTotalExact2821 (A:Arithmetic.{0})(P:ModelsPA A):
    (∀e d,∃z w,counterexampleRel2821 A e d z w)↔¬feval A (fun _=>A.zero) PA_TDec:=by
  have h:=actual_PA_pureSigma2_2813 A P (fun _=>A.zero)
  have p:=actual_PA_purePi2_2813 A (fun _=>A.zero)
  change (∀e d,∃z w,counterexampleRel2821 A e d z w)↔_
  exact p.trans (not_congr h.symm)

theorem counterexampleTotalInEveryPA2821
    (h:Nonempty (HilbertPA (.neg PA_TDec)))(A:Arithmetic.{0})(P:ModelsPA A):
    ∀e d,∃z w,counterexampleRel2821 A e d z w:=by
  obtain ⟨p⟩:=h
  exact (counterexampleTotalExact2821 A P).mpr
    (hilbert_sound2805 A P (fun _=>A.zero) p)

-- Earlier exact least-failure theorem uses literal PA induction. Therefore
-- a Hilbert proof of the ordinary negative statement entails existence
-- and uniqueness of the least actual bad input in every PA model.
theorem leastNativeFailureFromProof2821 (h:Nonempty (HilbertPA (.neg PA_TDec)))
    (A:Arithmetic.{0})(P:ModelsPA A):
    ∀e d,leP A (oneA A) d→∃z,NumericBad A P e d z∧
      ∀x,ltP A x z→¬NumericBad A P e d x:=by
  obtain ⟨p⟩:=h
  have hh:¬feval A (fun _=>A.zero) PA_TDec:=hilbert_sound2805 A P _ p
  intro e d hd
  obtain ⟨z,hz,_⟩:=(negative_iff_least_total A P _).mp hh e d hd
  exact ⟨z,(firstFailure_eval A P _ _ _).mp hz⟩

#print axioms leastNativeFailureFromProof2821
#print axioms counterexampleTotalExact2821
#print axioms counterexampleTotalInEveryPA2821
end ATG.PAResearch.L2781
