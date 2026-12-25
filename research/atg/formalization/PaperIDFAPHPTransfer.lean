import PaperIDFAProofTransfer

/-! Exact theorem-level transfer of PHP literature results. This file
does not introduce or assume Ajtai's lower bound or VTC0/VNC1 proofs as
Lean axioms; it exposes the precise equivalence of proof/nonproof in any
extension of V0. -/
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def IndepSentence (T : Theory) (p : FullFormula) : Prop :=
    ¬Provable T p∧¬Provable T (.not p)

theorem proof_equiv_of_v0_model_equiv (T : Theory)
    (hV : ∀ x,V0.Axiom x→T x) (p q : FullFormula)
    (hEq : ∀ M : Model.{0,0},Satisfies M V0.Axiom→∀ n s,(Holds M n s p↔Holds M n s q)) :
    Provable T p↔Provable T q := by
  constructor
  · intro hp
    apply (literal_complete T q).mpr
    intro M ht n s
    have hv : Satisfies M V0.Axiom := fun x hx=>ht x (hV x hx)
    exact (hEq M hv n s).mp (theorem_sound hp M ht n s)
  · intro hq
    apply (literal_complete T p).mpr
    intro M ht n s
    have hv : Satisfies M V0.Axiom := fun x hx=>ht x (hV x hx)
    exact (hEq M hv n s).mpr (theorem_sound hq M ht n s)

theorem independence_equiv_of_v0_model_equiv (T : Theory)
    (hV : ∀ x,V0.Axiom x→T x) (p q : FullFormula)
    (hEq : ∀ M : Model.{0,0},Satisfies M V0.Axiom→∀ n s,(Holds M n s p↔Holds M n s q)) :
    IndepSentence T p↔IndepSentence T q := by
  have hNeg : ∀ M : Model.{0,0},Satisfies M V0.Axiom→∀ n s,
      (Holds M n s (.not p)↔Holds M n s (.not q)) := by
    intro M h n s
    change (¬Holds M n s p)↔¬Holds M n s q
    rw [hEq M h n s]
  unfold IndepSentence
  rw [proof_equiv_of_v0_model_equiv T hV p q hEq,proof_equiv_of_v0_model_equiv T hV _ _ hNeg]

theorem nfin_provable_iff_php (T : Theory) (hV:∀ x,V0.Axiom x→T x) :
    Provable T NFinFormula↔Provable T PHPFormula :=
  proof_equiv_of_v0_model_equiv T hV _ _ literal_nfin_iff_php

theorem nfin_independent_iff_php (T : Theory) (hV:∀ x,V0.Axiom x→T x) :
    IndepSentence T NFinFormula↔IndepSentence T PHPFormula :=
  independence_equiv_of_v0_model_equiv T hV _ _ literal_nfin_iff_php

theorem v0_nfin_independent_iff_php :
    IndepSentence V0.Axiom NFinFormula↔IndepSentence V0.Axiom PHPFormula :=
  nfin_independent_iff_php V0.Axiom (fun _ h=>h)

theorem wfin_independent_iff_nguyen (T : Theory) (hV:∀ x,V0.Axiom x→T x) :
    IndepSentence T WFinFormula↔IndepSentence T ngSinglePATHFormula :=
  independence_equiv_of_v0_model_equiv T hV _ _ (by
    intro M hM n s
    have h:=literal_all_error_reversals M hM n s
    exact h.1.trans (h.2.2.2.trans (literal_nguyen_iff_onehot M hM n s).symm))

theorem wl_independent_iff_nguyen (T : Theory) (hV:∀ x,V0.Axiom x→T x) (b : Bool) :
    IndepSentence T (WLFormula b)↔IndepSentence T ngSinglePATHFormula :=
  independence_equiv_of_v0_model_equiv T hV _ _ (by
    intro M hM n s
    have h:=literal_all_error_reversals M hM n s
    have h' : Holds M n s (WLFormula b)↔Holds M n s RUNFormula := by
      cases b
      · exact h.2.1
      · exact h.2.2.1
    exact h'.trans (h.2.2.2.trans (literal_nguyen_iff_onehot M hM n s).symm))

#print axioms proof_equiv_of_v0_model_equiv
#print axioms independence_equiv_of_v0_model_equiv
#print axioms nfin_provable_iff_php
#print axioms nfin_independent_iff_php
#print axioms v0_nfin_independent_iff_php
#print axioms wfin_independent_iff_nguyen
#print axioms wl_independent_iff_nguyen
end
end PaperI.RelDFA
