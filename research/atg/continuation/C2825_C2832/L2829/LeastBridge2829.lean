import LeastCodePA2829
import NativeWitnessPR2829
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Arithmetic (feval push)
open Primrec
set_option maxHeartbeats 2000000

theorem standardPairExact2829 (z w:Nat):pairVal StandardNat z w=Nat.pair z w:=by
  let ρ:Nat→Nat:=push (A:=StandardNat) (Nat.pair z w) (push w (push z (fun _=>(0:Nat))))
  have h:feval StandardNat ρ (pairAt (.var 2) (.var 1) (.var 0)):=
    (pairAt_exact ρ (.var 2) (.var 1) (.var 0)).mpr rfl
  exact ((pairAt_model_value StandardNat ρ (.var 2) (.var 1) (.var 0)).mp h).symm

theorem modelCodedStandard2829 (k e d:Nat):
    modelCoded2829 StandardNat pureSigma2Matrix2813 k e d↔codedWitness2829 k (e,d):=by
  constructor
  · rintro ⟨z,w,hk,hf⟩
    have he:k=Nat.pair z w:=hk.trans (standardPairExact2829 z w)
    unfold codedWitness2829
    rw [he,Nat.unpair_pair]
    exact hf
  · intro h
    refine ⟨(Nat.unpair k).1,(Nat.unpair k).2,?_,h⟩
    rw [standardPairExact2829,Nat.pair_unpair]

theorem leastFormulaStandard2829 (k e d:Nat):
    feval StandardNat (searchEnv2829 StandardNat k e d) (leastFormula2829 pureSigma2Matrix2813)
      ↔leastCodedWitness2829 k (e,d):=by
  rw [leastFormula_model2829 StandardNat StandardNat_PA]
  unfold leastCodedWitness2829
  simp only [std_ltP,modelCodedStandard2829]
  rfl

theorem actualLeastFormulaPR2829:PrimrecRel (fun (k:Nat)(p:Nat×Nat)=>
    feval StandardNat (searchEnv2829 StandardNat k p.1 p.2)
      (leastFormula2829 pureSigma2Matrix2813)):=
  leastCodedWitnessPR2829.of_eq (fun k p=>(leastFormulaStandard2829 k p.1 p.2).symm)

theorem actualLeastTotalFromHilbert2829
    (h:Nonempty (HilbertPA (.neg PA_TDec)))(A:Arithmetic.{0})(P:ModelsPA A):
    ∀e d,∃!k,feval A (searchEnv2829 A k e d) (leastFormula2829 pureSigma2Matrix2813):=by
  obtain ⟨p⟩:=h
  exact (nativeLeastTotalIff2829 A P).mpr (hilbert_sound2805 A P (fun _=>A.zero) p)

#print axioms standardPairExact2829
#print axioms modelCodedStandard2829
#print axioms leastFormulaStandard2829
#print axioms actualLeastFormulaPR2829
#print axioms actualLeastTotalFromHilbert2829
end ATG.PAResearch.L2781
