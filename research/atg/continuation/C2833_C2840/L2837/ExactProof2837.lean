import ProofTotal2829
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2589 ATG.PAResearch.L2709
open Arithmetic (feval teval push)
set_option maxHeartbeats 2000000

theorem termBoundEnv2837 (A:Arithmetic.{0}) {n:Nat}{t:PATerm}
    (ht:TBound2805 n t)(ρ σ:A.Env)(h:∀i,i<n→ρ i=σ i):
    teval A ρ t=teval A σ t:=by
  induction t with
  | var i=>exact h i ht
  | zero=>rfl
  | succ t ih=>exact congrArg A.succ (ih ht)
  | add s t ih jh=>exact congrArg₂ A.add (ih ht.1) (jh ht.2)
  | mul s t ih jh=>exact congrArg₂ A.mul (ih ht.1) (jh ht.2)

theorem formulaBoundEnv2837 (A:Arithmetic.{0}) {n:Nat}{f:DFormula}
    (hf:FBound2805 n f)(ρ σ:A.Env)(h:∀i,i<n→ρ i=σ i):
    feval A ρ f↔feval A σ f:=by
  induction f generalizing n ρ σ with
  | eq s t=>exact Iff.of_eq (congrArg₂ Eq (termBoundEnv2837 A hf.1 ρ σ h) (termBoundEnv2837 A hf.2 ρ σ h))
  | neg p ih=>exact not_congr (ih hf ρ σ h)
  | imp p q ih jh=>exact imp_congr (ih hf.1 ρ σ h) (jh hf.2 ρ σ h)
  | all p ih=>
    apply forall_congr'
    intro x
    exact ih hf _ _ (fun i hi=>by cases i with
      | zero=>rfl
      | succ i=>exact h i (Nat.lt_of_succ_lt_succ hi))
  | ex p ih=>
    apply exists_congr
    intro x
    exact ih hf _ _ (fun i hi=>by cases i with
      | zero=>rfl
      | succ i=>exact h i (Nat.lt_of_succ_lt_succ hi))

theorem closedEnv2837 (A:Arithmetic.{0}) {f:DFormula}(hf:FBound2805 0 f)(ρ σ:A.Env):
    feval A ρ f↔feval A σ f:=
  formulaBoundEnv2837 A hf ρ σ (by intro i hi;omega)

-- Original raw ordinary formula's semantic closure follows from the
-- actual all-model closed Sigma2 normalization.
theorem originalEnv2837 (A:Arithmetic.{0})(P:ModelsPA A)(ρ σ:A.Env):
    feval A ρ PA_TDec↔feval A σ PA_TDec:=
  (actual_PA_pureSigma2_2813 A P ρ).trans ((closedEnv2837 A pureSigma2Closed2813 ρ σ).trans
    (actual_PA_pureSigma2_2813 A P σ).symm)

theorem exactProofTotal2837 (hc:HilbertComplete2805):
    Nonempty (HilbertPA (.neg PA_TDec))↔
      Nonempty (HilbertPA (totalLeastD2829 pureSigma2Matrix2813)):=by
  constructor
  · exact proofTotalFromNegative2829 hc
  · rintro ⟨p⟩
    exact hc _ (fun A P ρ=>(not_congr (originalEnv2837 A P (fun _=>A.zero) ρ)).mp
      ((normTotal_equiv2829 A P ρ).mp (hilbert_sound2805 A P ρ p)))

#print axioms termBoundEnv2837
#print axioms formulaBoundEnv2837
#print axioms closedEnv2837
#print axioms originalEnv2837
#print axioms exactProofTotal2837
end ATG.PAResearch.L2781
