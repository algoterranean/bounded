import GuardProofFamily2877
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open ATG.PAResearch.L2669 ATG.PAResearch.L2685 ATG.PAResearch.L2717 ATG.PAResearch.L2773
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
noncomputable def conSigma2877:Sigma (normOf2797 contradictionFormula):=
  normAtSigma2797 _
def conMap2877:TS | 0=>.var 0 | _=>.zero
noncomputable def conGuard2877:DFormula:=.neg (substF conMap2877 conSigma2877.matrix)
noncomputable def conGuardBound2877:Bounded conGuard2877:=.neg (.subst _ conSigma2877.bounded)

theorem conGuardFree2877:FBound2805 1 conGuard2877:=by
  change FBound2805 1 (substF conMap2877 conSigma2877.matrix)
  apply substF_allbound2805
  intro i
  cases i
  · exact (by omega:0<1)
  · trivial

theorem conGuardModel2877(A:Arithmetic.{0})(P:ModelsPA A):
    feval A (fun _=>A.zero) (.all conGuard2877)↔feval A (fun _=>A.zero) normCon2797:=by
  change (∀n,¬feval A (qEnv2869 A n) (substF conMap2877 conSigma2877.matrix))↔
    ¬feval A (fun _=>A.zero) (normOf2797 contradictionFormula)
  have he(n:A.α):Arithmetic.envT A (qEnv2869 A n) conMap2877=push n (fun _=>A.zero):=by
    funext i;cases i <;> rfl
  simp only [Arithmetic.substF_eval,he,conSigma2877.exact A P]
  exact not_exists.symm

-- This is an actual counterexample to transferring true-guard
-- correctness to bare PA automatically (not a SAT independence proof).
theorem conGuardIndependence2877(hc:HilbertComplete2805):
    (∀n:Nat,Nonempty (HilbertPA (guardInstance2877 conGuard2877 n))) ∧
    ¬Nonempty (HilbertPA (.all conGuard2877)) :=by
  constructor
  · intro n
    exact guardInstanceProof2877 conGuardBound2877 conGuardFree2877
      ((conGuardModel2877 StandardNat StandardNat_PA).mpr (normCon_standard _)) n
  · rintro ⟨p⟩
    apply norm_con_unprovable2805 hc
    exact hc _ (fun A P ρ=>
      (closedEnv2837 A normCon_closed2805 (fun _=>A.zero) ρ).mp
        ((conGuardModel2877 A P).mp (hilbert_sound2805 A P _ p)))

#print axioms conGuardFree2877
#print axioms conGuardModel2877
#print axioms conGuardIndependence2877
end ATG.PAResearch.L2781
