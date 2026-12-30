import Std
namespace ATG.Fixed1714
/-- If hidden negatives are all ambient accepted, each mismatch is
an ambient accepted revealed positive, never a missed hidden negative. -/
theorem mismatch_positive (hidden ambient : Bool)
    (complete : hidden=true → ambient=true)
    (mismatch : hidden ≠ ambient) :
    hidden=false ∧ ambient=true := by
  cases hidden <;> cases ambient <;> simp_all
/-- Correct internal deterministic signs with actual ambient records
give no mismatching index. -/
theorem deterministic_no_mismatch {I : Type} (mask sign : I → Bool)
    (exact : ∀ i,mask i=sign i) :
    ¬∃ i,mask i≠sign i := by
  rintro ⟨i,hi⟩
  exact hi (exact i)
/-- Ambient accepted positive with internal safety means its accepting
record is not represented internally. -/
theorem omitted_accepting {R : Type} (A : R → Prop) (Rep : R → Prop)
    (internalSafe : ∀ r,Rep r → ¬A r) (r : R) (hr : A r) :
    ¬Rep r := by
  intro h
  exact internalSafe r h hr
#print axioms mismatch_positive
#print axioms deterministic_no_mismatch
#print axioms omitted_accepting
end ATG.Fixed1714
