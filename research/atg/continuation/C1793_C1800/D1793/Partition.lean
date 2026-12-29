import Std
theorem unsafe_leaf {F X W Y : Type} (Sat : F → W → Prop)
    (LeafSat : X → Y → Prop) (D : X → Prop)
    (covered : ∀ f w, Sat f w → ∃ x y, LeafSat x y ∧ D x)
    (f : F) (w : W) (h : Sat f w) :
    ∃ x y, LeafSat x y ∧ D x := covered f w h

theorem positive_lift {F X W Y : Type} (Sat : F → W → Prop)
    (Leaf : F → X → Prop) (LeafSat : X → Y → Prop)
    (lift : ∀ f x y, Leaf f x → LeafSat x y → ∃ w, Sat f w)
    (f : F) (x : X) (y : Y) (h : Leaf f x) (hs : LeafSat x y) :
    ∃ w, Sat f w := lift f x y h hs

theorem matching_bit_error (Fzero Fone : Prop)
    (exclusive : ¬(Fzero ∧ Fone)) (h : Fone) : ¬Fzero := by
  intro h0
  exact exclusive ⟨h0,h⟩

theorem coefficient_absorb (a B P : Nat) (ha : a≤B) : a*P≤B*P :=
  Nat.mul_le_mul_right P ha

#print axioms unsafe_leaf
#print axioms positive_lift
#print axioms matching_bit_error
#print axioms coefficient_absorb
