import Std
namespace ATG.PaperII.Symbolic1665

/-- Sign-free original response: positive separate witness and invalid
submitted challenge suffice for either genuine native terminal sign. -/
theorem verdict_independent (yes submittedValid witnessValid : Bool)
    (bad : submittedValid = false) (good : witnessValid = true) :
    (if yes then witnessValid else !submittedValid) = true := by
  cases yes <;> simp [bad,good]

/-- Actual record existence may be used existentially without retrieving
its representation in a certificate of prefix extension. -/
theorem symbolic_extend {H R : Type} (Prefix : H → Prop)
    (Record : H → R → Prop) (Pass : H → R → Prop)
    (existsPrefix : ∃ h,Prefix h)
    (total : ∀ h,Prefix h → ∃ r,Record h r)
    (guard : ∀ h r,Prefix h → Record h r → Pass h r) :
    ∃ h r,Prefix h ∧ Record h r ∧ Pass h r := by
  obtain ⟨h,hp⟩ := existsPrefix
  obtain ⟨r,hr⟩ := total h hp
  exact ⟨h,r,hp,hr,guard h r hp hr⟩

/-- A terminal source-view equality identifies the exact frozen raw key
for every actual existentially constructed prefix. -/
theorem frozen_guard {H F : Type} (Prefix : H → Prop)
    (Next : H → F) (f : F) (Invalid : H → Prop)
    (existsPrefix : ∃ h,Prefix h)
    (view : ∀ h,Prefix h → Next h = f ∧ Invalid h) :
    ∃ h,Prefix h ∧ Next h = f ∧ Invalid h := by
  obtain ⟨h,hp⟩ := existsPrefix
  exact ⟨h,hp,(view h hp).1,(view h hp).2⟩

/-- Negative priority: one accepted negative program suffices regardless
of any positive program results. -/
theorem negative_priority (neg pos : Bool) (h : neg = true) :
    (if neg then false else if pos then true else true) = false := by
  simp [h]

#print axioms verdict_independent
#print axioms symbolic_extend
#print axioms frozen_guard
#print axioms negative_priority
end ATG.PaperII.Symbolic1665
