import NestedTerms2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2677
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

noncomputable def termTruthProofD (values codes:TS)(p:DFormula):DFormula:=
  let φ:=substF values p
  let c:=formT codes 0 p
  .imp (variableGuardD values codes (formulaFree 0 p))
    (dand (.imp φ (subProvAt c)) (.imp (.neg φ) (subProvAt (negT c))))

variable (A:Arithmetic.{0})(P:ModelsPA A)
include P in
theorem term_truth_to_proof (ρ:A.Env)(values codes:TS){p:DFormula}(f:BTerm p):
    feval A ρ (termTruthProofD values codes p):=by
  change feval A ρ (variableGuardD values codes (formulaFree 0 p))→feval A ρ (dand _ _)
  rw [variableGuard_model A P,Arithmetic.dand_eval]
  intro h
  let env:=Arithmetic.envT A ρ values
  let σ:=Arithmetic.envT A ρ codes
  obtain ⟨τ,hτ,hcon⟩:=complete_env A P env σ (formulaFree 0 p) h
  have hc:=form_congr A σ τ 0 p hcon
  change (feval A ρ (substF values p)→feval A ρ (subProvAt (formT codes 0 p)))∧
    (¬feval A ρ (substF values p)→feval A ρ (subProvAt (negT (formT codes 0 p))))
  rw [Arithmetic.substF_eval,subProvAt_model A P,subProvAt_model A P,form_eval,negT_eval,form_eval]
  change (feval A env p→SubProvRel A P (formM A σ 0 p))∧
    (¬feval A env p→SubProvRel A P (negM A (formM A σ 0 p)))
  rw [hc]
  exact all_term_proof A P f env τ hτ

#print axioms term_truth_to_proof
end ATG.PAResearch.L2781
