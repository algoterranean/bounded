import Std
theorem feature_transfer {F G J Z : Type} (feat : F → G)
    (R : G → J → Z → Prop) (a b : F) (h : feat a = feat b)
    (j : J) (z : Z) (ok : R (feat a) j z) : R (feat b) j z := by
  rw [← h]
  exact ok

theorem pad_preserves {A C : Type} (eval : A → C → Prop)
    (core extra : List C) (a : A) (taut : ∀ c ∈ extra, eval a c) :
    (∀ c ∈ core ++ extra, eval a c) ↔ (∀ c ∈ core, eval a c) := by
  constructor
  · intro h c hc
    exact h c (by simp [hc])
  · intro h c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · exact taut c hc

theorem exact_counts (r c w d s t C : Nat)
    (hc : c+1+d=C) (hcap : s+t≤d)
    (hbits : r+(2*w+6)+8*d+2*s+3*t=10*C) :
    r+(2*w+6)+8*(d-s-t)+10*s+11*t=10*C := by omega

#print axioms feature_transfer
#print axioms pad_preserves
#print axioms exact_counts
