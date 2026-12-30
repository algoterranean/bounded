import BoxGuard2869
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Arithmetic (feval push)
set_option maxHeartbeats 2000000

-- When the bare PA theorem is available, the actual minimum witness
-- graph (not a separate hardness assumption) satisfies the guard in
-- every literal PA model.
theorem negativeTotal2877(h:Nonempty (HilbertPA (.neg PA_TDec)))
    (A:Arithmetic.{0})(P:ModelsPA A)(e d:A.α):
    ∃k,modelCoded2829 A pureSigma2Matrix2813 k e d:=by
  obtain ⟨p⟩:=h
  obtain ⟨z,w,hw⟩:=(counterexampleTotalExact2821 A P).mpr
    (hilbert_sound2805 A P (fun _=>A.zero) p) e d
  exact ⟨pairVal A z w,z,w,rfl,hw⟩

theorem canonicalGuardAll2877
    (T:∀(A:Arithmetic.{0})(P:ModelsPA A)(e d:A.α),∃k,modelCoded2829 A pureSigma2Matrix2813 k e d)
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ (majorantGuard2837 (leastGraph2869 pureSigma2Matrix2813 matrixBound2813 T) pureSigma2Matrix2813):=by
  let G:=leastGraph2869 pureSigma2Matrix2813 matrixBound2813 T
  apply (majorantGuardModel2837 A P G _ ρ).mpr
  intro e d n b hn hG
  change feval A (push n (push b (fun _=>A.zero))) (leastGraphD2869 pureSigma2Matrix2813) at hG
  obtain ⟨e',d',hn',hb⟩:=(leastGraphModel2869 A P _ _).mp hG
  have hp:=congrArg (unpairVal A P) (hn.symm.trans hn')
  rw [unpair_pairVal,unpair_pairVal] at hp
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj hp
  exact ⟨b,le_refl A (core_of_literal_PA A P) b,
    ((leastFormula_model2829 A P _ b e d).mp hb).1⟩

-- Bare PA is exactly "there exists an internally certified majorant",
-- in contrast to the standard-correct majorant criterion for PA+ThΠ₁.
-- The exact Hilbert implication uses the named external completeness.
theorem bareMajorantCriterion2877 (hc:HilbertComplete2805):
    Nonempty (HilbertPA (.neg PA_TDec))↔
    ∃(g:Nat→Nat)(G:StandardGraph g),ModelTotal G ∧
      Nonempty (HilbertPA (majorantGuard2837 G pureSigma2Matrix2813)):=by
  constructor
  · intro h
    let T:=negativeTotal2877 h
    let G:=leastGraph2869 pureSigma2Matrix2813 matrixBound2813 T
    refine ⟨_,G,leastGraphTotal2869 _ _ T,?_⟩
    exact hc _ (canonicalGuardAll2877 T)
  · rintro ⟨g,G,hG,⟨p⟩⟩
    exact hc _ (fun A P ρ=>majorantGuardImpliesNegative2837 A P G hG ρ
      (hilbert_sound2805 A P ρ p))

theorem actualGuardIndependent2877 (hc:HilbertComplete2805){g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G)
    (truth:∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d))
    (negativeUnprovable:¬Nonempty (HilbertPA (.neg PA_TDec))):
    ¬Nonempty (HilbertPA (majorantGuard2837 G pureSigma2Matrix2813)) ∧
    ¬Nonempty (HilbertPA (.neg (majorantGuard2837 G pureSigma2Matrix2813))):=by
  constructor
  · intro H
    exact negativeUnprovable ((bareMajorantCriterion2877 hc).mpr ⟨g,G,hG,H⟩)
  · rintro ⟨p⟩
    exact (hilbert_sound2805 StandardNat StandardNat_PA (fun _=>(0:Nat)) p)
      ((majorantGuardStandard2837 G _).mpr truth)

#print axioms negativeTotal2877
#print axioms canonicalGuardAll2877
#print axioms bareMajorantCriterion2877
#print axioms actualGuardIndependent2877
end ATG.PAResearch.L2781
