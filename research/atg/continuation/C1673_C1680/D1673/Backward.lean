import Std
namespace ATG.PaperII.Backward1673
/-- Conditional symbolic replay uses the hypothetical current witness, not
an actually represented earlier satisfying assignment. -/
theorem backward_negative {W H : Type} (val : W → Prop) (pass : H → Prop)
    (winning : ∀ h, ¬pass h)
    (lift : ∀ w, val w → ∃ h,pass h) : ∀ w, ¬val w := by
  intro w hw
  obtain ⟨h,hp⟩ := lift w hw
  exact winning h hp
/-- Checked local witness sections compose without separately proving
existence of any earlier positive witness. -/
theorem conditional_prefix {W A B : Type}
    (val : W → Prop) (p : A → Prop) (q : A → B → Prop)
    (section1 : W → A) (section2 : W → B)
    (pr1 : ∀ w,val w → p (section1 w))
    (pr2 : ∀ w,val w → p (section1 w) → q (section1 w) (section2 w)) :
    ∀ w,val w → ∃ a b,p a ∧ q a b := by
  intro w hw
  exact ⟨section1 w,section2 w,pr1 w hw,pr2 w hw (pr1 w hw)⟩
/-- Satisfiability-preserving augmentation is not a verdict-preserving
translation of arbitrary actual candidate machines. -/
theorem no_common_verdict (r0 r1 : Bool) (different : r0 ≠ r1) :
    ¬∃ v : Bool, v = r0 ∧ v = r1 := by
  rintro ⟨v,h0,h1⟩
  exact different (h0.symm.trans h1)

#print axioms backward_negative
#print axioms conditional_prefix
#print axioms no_common_verdict
end ATG.PaperII.Backward1673
