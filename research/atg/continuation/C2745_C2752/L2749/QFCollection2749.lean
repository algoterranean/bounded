import FiniteProofCollection2749
namespace ATG.PAResearch.L2749
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)

def qfRowCode {p:DFormula}(f:QF p):PATerm:=qfCodeT (fun i=>.var i) f

theorem qfRowCode_eval (σ:A.Env)(w:A.α){p:DFormula}(f:QF p):
    teval A (push w σ) (qfRowCode f)=qfCodeM A (push w σ) f:=by
  rw [qfRowCode,qfCode_eval]
  rfl

theorem qf_finite_true_receipt (ρ σ:A.Env)(hσ:∀i,NumRel A P (ρ i) (σ i))
    (k:A.α){p:DFormula}(f:QF p)(ht:∀i,ltP A i k→feval A (push i ρ) p):
    Collect A P (qfRowCode f) σ k:=by
  apply finite_collect A P
  intro i hi
  obtain ⟨u,hu,_⟩:=numRel_total A P i
  refine ⟨u,hu,?_⟩
  rw [qfRowCode_eval]
  apply propProv_embeds A P
  have hh:∀j,NumRel A P (push i ρ j) (push u σ j):=by
    intro j;cases j with
    | zero=>exact hu
    | succ j=>exact hσ j
  exact (qf_proof A P (push i ρ) (push u σ) hh f).1 (ht i hi)

theorem qf_finite_false_receipt (ρ σ:A.Env)(hσ:∀i,NumRel A P (ρ i) (σ i))
    (k:A.α){p:DFormula}(f:QF p)(ht:∀i,ltP A i k→¬feval A (push i ρ) p):
    Collect A P (negT (qfRowCode f)) σ k:=by
  apply finite_collect A P
  intro i hi
  obtain ⟨u,hu,_⟩:=numRel_total A P i
  refine ⟨u,hu,?_⟩
  rw [negT_eval,qfRowCode_eval]
  apply propProv_embeds A P
  have hh:∀j,NumRel A P (push i ρ j) (push u σ j):=by
    intro j;cases j with
    | zero=>exact hu
    | succ j=>exact hσ j
  exact (qf_proof A P (push i ρ) (push u σ) hh f).2 (ht i hi)

-- A literal coverage statement: if arithmetic bounded universal is true
-- then an accepted internal proof trace contains every actual closed
-- numeral instance, with an internally paid line index and numeral code.
-- This is a finite receipt, NOT a proof of the quantified formula itself.
noncomputable def qfReceiptD {p:DFormula}(f:QF p):DFormula:=collectD (qfRowCode f)

include P in
theorem qf_finite_true_literal (ρ σ:A.Env)(hσ:∀i,NumRel A P (ρ i) (σ i))
    (k:A.α){p:DFormula}(f:QF p)(ht:∀i,ltP A i k→feval A (push i ρ) p):
    feval A (push k σ) (qfReceiptD f):=
  (collect_model A P σ k _).mpr (qf_finite_true_receipt A P ρ σ hσ k f ht)

#print axioms qfRowCode_eval
#print axioms qf_finite_true_receipt
#print axioms qf_finite_false_receipt
#print axioms qf_finite_true_literal
end ATG.PAResearch.L2749
