import PaperIDFAErrorReversal
import PaperIDFASinglePath

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith
noncomputable section

theorem wfin_exact_profile (M : Model) (B : Satisfies M V0.Axiom)
    (S : SEnv M) : WFin M↔RUN M∧PHP M := by
  let F:=basic_facts M B S
  constructor
  · intro H
    exact ⟨wfin_implies_run F B S H,(nfin_iff_php F B S).mp (wfin_implies_nfin M B H)⟩
  · rintro ⟨R,P⟩
    exact run_and_php_imply_wfin M B R P

theorem run_and_php_imply_wl (M : Model) (B : Satisfies M V0.Axiom) (S : SEnv M) (b : Bool) :
    RUN M∧PHP M→WL M b := fun H=>
  wfin_implies_wl (basic_facts M B S) B S ((wfin_exact_profile M B S).mpr H) b

theorem bounded_wl_implies_unbounded (M : Model) : WL M true→WL M false := by
  intro H m s D0 D1 A hv
  obtain ⟨L,Y,K,hY,_,hK,hErr⟩:=H m s D0 D1 A hv
  exact ⟨L,Y,K,hY,fun h=>False.elim (Bool.false_ne_true h),hK,hErr⟩

theorem literal_wfin_exact_profile (M : Model) (B : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) :
    Holds M n s WFinFormula↔(Holds M n s RUNFormula∧Holds M n s PHPFormula) := by
  rw [wfin_sentence_sem,run_sentence_sem,php_sentence_sem]
  exact wfin_exact_profile M B s

theorem literal_error_reversals_with_php (M : Model) (B : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (hp : Holds M n s PHPFormula) (b : Bool) :
    (Holds M n s (WLFormula b)↔Holds M n s RUNFormula)∧
      (Holds M n s WFinFormula↔Holds M n s RUNFormula) := by
  have hp':PHP M := (php_sentence_sem M n s).mp hp
  rw [wl_sentence_sem,run_sentence_sem,wfin_sentence_sem,wfin_exact_profile M B s]
  exact ⟨⟨wl_implies_run (basic_facts M B s) B s b,fun R=>run_and_php_imply_wl M B s b ⟨R,hp'⟩⟩,
    ⟨And.left,fun R=>⟨R,hp'⟩⟩⟩

#print axioms wfin_exact_profile
#print axioms run_and_php_imply_wl
#print axioms bounded_wl_implies_unbounded
#print axioms literal_wfin_exact_profile
#print axioms literal_error_reversals_with_php
end
end PaperI.RelDFA
