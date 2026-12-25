import PaperIDFANguyenAxiom
import PaperIDFAFullReversals
import LiteralOpenCompleteness

/-! Transfer literal all-model reversals to the custom first-order
bounded arithmetic proof calculus using the existing kernel-checked
completeness proof. No appeal to an unchecked completeness axiom. -/
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def iffFull (p q : FullFormula) : FullFormula :=
  .and (.implies p q) (.implies q p)

theorem iffFull_sem (M : Model) (n : NEnv M) (s : SEnv M) (p q : FullFormula) :
    Holds M n s (iffFull p q)↔(Holds M n s p↔Holds M n s q) :=
  ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem v0_proves_nfin_iff_php :
    Provable V0.Axiom (iffFull NFinFormula PHPFormula) := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  exact (iffFull_sem _ _ _ _ _).mpr (literal_nfin_iff_php M hM n s)

theorem v0_proves_wfin_iff_run :
    Provable V0.Axiom (iffFull WFinFormula RUNFormula) := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  exact (iffFull_sem _ _ _ _ _).mpr (literal_all_error_reversals M hM n s).1

theorem v0_proves_wl_iff_run :
    Provable V0.Axiom (iffFull (WLFormula false) RUNFormula) := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  exact (iffFull_sem _ _ _ _ _).mpr (literal_all_error_reversals M hM n s).2.1

theorem v0_proves_wl2m_iff_run :
    Provable V0.Axiom (iffFull (WLFormula true) RUNFormula) := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  exact (iffFull_sem _ _ _ _ _).mpr (literal_all_error_reversals M hM n s).2.2.1

theorem v0_proves_run_iff_onehot :
    Provable V0.Axiom (iffFull RUNFormula SinglePathFormula) := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  exact (iffFull_sem _ _ _ _ _).mpr (literal_all_error_reversals M hM n s).2.2.2

theorem v0_proves_onehot_iff_nguyen :
    Provable V0.Axiom (iffFull SinglePathFormula ngSinglePATHFormula) := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  exact (iffFull_sem _ _ _ _ _).mpr (literal_nguyen_iff_onehot M hM n s).symm

theorem v0_proves_run_iff_nguyen :
    Provable V0.Axiom (iffFull RUNFormula ngSinglePATHFormula) := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  exact (iffFull_sem _ _ _ _ _).mpr
    ((literal_all_error_reversals M hM n s).2.2.2.trans (literal_nguyen_iff_onehot M hM n s).symm)

theorem v0_proves_wfin_iff_nguyen :
    Provable V0.Axiom (iffFull WFinFormula ngSinglePATHFormula) := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  have h:=literal_all_error_reversals M hM n s
  exact (iffFull_sem _ _ _ _ _).mpr (h.1.trans (h.2.2.2.trans (literal_nguyen_iff_onehot M hM n s).symm))

theorem v0_proves_wl_iff_nguyen (b : Bool) :
    Provable V0.Axiom (iffFull (WLFormula b) ngSinglePATHFormula) := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  have h:=literal_all_error_reversals M hM n s
  have h' : Holds M n s (WLFormula b)↔Holds M n s RUNFormula := by
    cases b
    · exact h.2.1
    · exact h.2.2.1
  exact (iffFull_sem _ _ _ _ _).mpr (h'.trans (h.2.2.2.trans (literal_nguyen_iff_onehot M hM n s).symm))

#print axioms iffFull_sem
#print axioms v0_proves_nfin_iff_php
#print axioms v0_proves_wfin_iff_run
#print axioms v0_proves_wl_iff_run
#print axioms v0_proves_wl2m_iff_run
#print axioms v0_proves_run_iff_onehot
#print axioms v0_proves_onehot_iff_nguyen
#print axioms v0_proves_run_iff_nguyen
#print axioms v0_proves_wfin_iff_nguyen
#print axioms v0_proves_wl_iff_nguyen
end
end PaperI.RelDFA
