import Std

theorem preimageBound (n a m : Nat)
    (hn : n≤a) (ha : a<2^(m+1)) : n<2^(m+1) :=
  Nat.lt_of_le_of_lt hn ha

theorem capMonotone (a b t : Nat) (h : a≤b) (ht : t≤a) : t≤b :=
  Nat.le_trans ht h

theorem gapContradiction (found bad : Prop) (h1 : found→False)
    (h2 : ¬bad→found) : ¬¬bad := by
  intro h
  exact h1 (h2 h)

theorem projectedSuccess (P Q : Nat → Prop) (m n : Nat)
    (h : P n → Q m) (hp : P n) : Q m := h hp

theorem slowWitness (R : Nat → Prop) (w : Nat) (h : R w)
    (noFast : ∀ x, x<w→¬R x) : (∃ x,R x) ∧ (∀ x,x<w→¬R x) :=
  ⟨⟨w,h⟩,noFast⟩

#print axioms preimageBound
#print axioms capMonotone
#print axioms gapContradiction
#print axioms projectedSuccess
#print axioms slowWitness
