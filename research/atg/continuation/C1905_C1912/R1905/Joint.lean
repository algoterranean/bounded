import Std
namespace R1905

theorem residualDecreases (mi mj oi oj : Nat)
    (earlier : oj < oi → mj ≤ mi)
    (newer : oi ≤ oj → mj < mi) :
    mj < mi ∨ (mj = mi ∧ oj < oi) := by
  by_cases h : oj < oi
  · have hle := earlier h
    by_cases he : mj = mi
    · exact Or.inr ⟨he,h⟩
    · exact Or.inl (by omega)
  · exact Or.inl (newer (by omega))

theorem lexTrans (a b c : Nat × Nat)
    (h₁ : a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))
    (h₂ : b.1 < c.1 ∨ (b.1 = c.1 ∧ b.2 < c.2)) :
    a.1 < c.1 ∨ (a.1 = c.1 ∧ a.2 < c.2) := by
  rcases h₁ with h | ⟨h,ho⟩ <;> rcases h₂ with h' | ⟨h',ho'⟩
  · exact Or.inl (Nat.lt_trans h h')
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h.trans h',Nat.lt_trans ho ho'⟩

theorem noSelfRank (a : Nat × Nat) :
    ¬(a.1 < a.1 ∨ (a.1 = a.1 ∧ a.2 < a.2)) := by omega

theorem permittedSubset {I : Type} (c : (I → Bool) → Prop)
    (mono : ∀ a b, (∀ i, a i = true → b i = true) → c a → c b)
    (allowed chosen : I → Bool) (hallowed : ¬c allowed)
    (subset : ∀ i, chosen i = true → allowed i = true) : ¬c chosen := by
  intro hc
  exact hallowed (mono chosen allowed subset hc)

theorem blockedJoint {D W : Type} (bundle : D → Prop) (val : W → Prop)
    (lift : ∀ d, bundle d → ∃ w, val w) (safe : ∀ w, ¬val w) :
    ∀ d, ¬bundle d := by
  intro d hd
  obtain ⟨w,hw⟩ := lift d hd
  exact safe w hw

#print axioms residualDecreases
#print axioms lexTrans
#print axioms noSelfRank
#print axioms permittedSubset
#print axioms blockedJoint
end R1905
