import Lean

theorem diagonal_threshold {bad : Nat → Nat → Nat → Prop}
    {M : Nat → Nat} (h : ∀ k i, i ≤ k → ∀ m, M k ≤ m → ¬bad k i m)
    (k i m : Nat) (hi : i ≤ k) (hm : M k ≤ m) : ¬bad k i m :=
  h k i hi m hm

theorem larger_hull_no_witness {P W : Type}
    (V : P → W → Prop) (word : Nat → P → W)
    (p : P) (h : ∀ i, ¬V p (word i p))
    (w : W) (hgen : ∃ i, w = word i p) : ¬ V p w := by
  obtain ⟨i, rfl⟩ := hgen
  exact h i

theorem small_hull_cover {W : Type} (valid : W → Prop)
    (small : W → Prop) (menu : List W)
    (cover : ∀ w, small w → w ∈ menu)
    (hn : ∀ w ∈ menu, ¬valid w)
    (w : W) (hw : small w) : ¬ valid w :=
  hn w (cover w hw)

theorem failure_outside_small_hull {W : Type}
    (valid small : W → Prop)
    (h : ∀ w, small w → ¬valid w)
    (w : W) (hv : valid w) : ¬small w := by
  intro hs
  exact h w hs hv

#print axioms diagonal_threshold
#print axioms larger_hull_no_witness
#print axioms small_hull_cover
#print axioms failure_outside_small_hull
