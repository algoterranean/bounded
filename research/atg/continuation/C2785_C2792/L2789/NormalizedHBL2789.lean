import BoundedFinal2789
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2677
open Arithmetic (feval teval push)
set_option maxHeartbeats 4000000

variable (A:Arithmetic.{0})(P:ModelsPA A)

theorem arbitrary_ex_intro (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(w:A.α)
    (hw:TermGuard A P w)(p:DFormula)
    (hp:OrderProvRel A P (formM A (push w σ) 0 p)):
    OrderProvRel A P (formM A σ 0 (.ex p)):=by
  change OrderProvRel A P (exCodeM A (formM A σ 1 p))
  have hl:OrderProvRel A P (impM A (formM A (push w σ) 0 p)
    (exCodeM A (formM A σ 1 p))):=
    gQuantOrder A P hw (form_sub A P σ hσ 0 w p) (by simp [genQuantCodesM,quantLeavesM])
  exact order_provRel_MP A P hl hp

theorem exists_bounded_truth_proof {p:DFormula}(f:Bounded p)(ρ σ:A.Env)
    (h:∀i,NumRel A P (ρ i) (σ i))(hp:feval A ρ (.ex p)):
    OrderProvRel A P (formM A σ 0 (.ex p)):=by
  obtain ⟨x,hx⟩:=hp
  obtain ⟨w,hw,_⟩:=numRel_total A P x
  have henv:∀i,NumRel A P (push x ρ i) (push w σ i):=by
    intro i;cases i with
    | zero=>exact hw
    | succ i=>exact h i
  exact arbitrary_ex_intro A P σ (fun i=>numeral_guard A P (h i)) w
    (numeral_guard A P hw) p ((bounded_all_proof A P f _ _ henv).1 hx)

-- Use the *literal* chosen bounded Sigma normal form, fixing free variables
-- other than the code parameter to zero. The matrix remains Bounded.
noncomputable def normMatrix2789:DFormula:=
  substF (under (oneMap (.var 0))) OrderProvTrace_sigma.matrix
noncomputable def normMatrixBound2789:Bounded normMatrix2789:=
  .subst _ OrderProvTrace_sigma.bounded
noncomputable def normProv2789:DFormula:=.ex normMatrix2789

theorem normProv_model (ρ:A.Env):feval A ρ normProv2789↔OrderProvRel A P (ρ 0):=by
  change feval A ρ (substF (oneMap (.var 0)) (.ex OrderProvTrace_sigma.matrix))↔_
  rw [Arithmetic.substF_eval]
  change (∃w:A.α,feval A (push w (Arithmetic.envT A ρ (oneMap (.var 0)))) OrderProvTrace_sigma.matrix)↔_
  rw [←OrderProvTrace_sigma.exact A P _,OrderProvTrace_model A P]
  rfl

theorem norm_positive_proof (ρ σ:A.Env)(h:∀i,NumRel A P (ρ i) (σ i))
    (hp:feval A ρ normProv2789):OrderProvRel A P (formM A σ 0 normProv2789):=
  exists_bounded_truth_proof A P normMatrixBound2789 ρ σ h hp

theorem normHBL3_semantic {x s:A.α}(hs:NumRel A P x s)(h:OrderProvRel A P x):
    feval A (push (formM A (push s (fun _=>zeroCodeM A)) 0 normProv2789)
      (fun _=>A.zero)) normProv2789:=by
  let ρ:A.Env:=push x (fun _=>A.zero)
  let σ:A.Env:=push s (fun _=>zeroCodeM A)
  have henv:∀i,NumRel A P (ρ i) (σ i):=by
    intro i;cases i with
    | zero=>exact hs
    | succ j=>exact (numRel_zero A P _).mpr rfl
  have hp:feval A ρ normProv2789:=(normProv_model A P ρ).mpr h
  apply (normProv_model A P _).mpr
  exact norm_positive_proof A P ρ σ henv hp

#print axioms arbitrary_ex_intro
#print axioms exists_bounded_truth_proof
#print axioms normMatrixBound2789
#print axioms normProv_model
#print axioms norm_positive_proof
#print axioms normHBL3_semantic
end ATG.PAResearch.L2781
