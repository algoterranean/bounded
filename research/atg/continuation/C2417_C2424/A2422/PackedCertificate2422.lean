import Std
namespace ATG.C2422

/-- A standard fixed-matrix NP verifier can preserve the existential witness
    by including its original value alongside the verifying certificate. -/
theorem packed_certificate_normalization
    {X : Type} (target : X → Nat → Prop)
    (t : X → Nat) (cBound : X → Nat → Nat)
    (test : X → Nat → Nat → Prop)
    (complete : ∀ x y, target x y ↔ ∃ c ≤ cBound x y, test x y c)
    (pack : Nat → Nat → Nat) (left right : Nat → Nat)
    (left_exact : ∀ y c, left (pack y c) = y)
    (right_exact : ∀ y c, right (pack y c) = c)
    (pBound : X → Nat)
    (fits : ∀ x y c, y ≤ t x → c ≤ cBound x y → pack y c ≤ pBound x) :
    (∀ x, (∃ y ≤ t x, target x y) ↔
      ∃ z ≤ pBound x, left z ≤ t x ∧
        right z ≤ cBound x (left z) ∧ test x (left z) (right z)) ∧
    (∀ x z, (left z ≤ t x ∧
        right z ≤ cBound x (left z) ∧ test x (left z) (right z)) →
      left z ≤ t x ∧ target x (left z)) := by
  have project (x : X) (z : Nat)
      (h : left z ≤ t x ∧ right z ≤ cBound x (left z) ∧ test x (left z) (right z)) :
      left z ≤ t x ∧ target x (left z) :=
    ⟨h.1, (complete x (left z)).2 ⟨right z, h.2.1, h.2.2⟩⟩
  refine ⟨?_, project⟩
  intro x
  constructor
  · intro h
    obtain ⟨y, hy, ht⟩ := h
    obtain ⟨c, hc, hv⟩ := (complete x y).1 ht
    refine ⟨pack y c, fits x y c hy hc, ?_⟩
    rw [left_exact, right_exact]
    exact ⟨hy, hc, hv⟩
  · intro h
    obtain ⟨z, _, hz⟩ := h
    exact ⟨left z, (project x z hz).1, (project x z hz).2⟩

#print axioms packed_certificate_normalization
end ATG.C2422
