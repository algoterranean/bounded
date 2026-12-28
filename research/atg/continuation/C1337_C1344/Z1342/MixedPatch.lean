import Lean

theorem failure_is_hard {R H E : Prop} (hr : R) (he : E)
    (bad : ¬R ∨ ¬H ∨ ¬E) : ¬H := by
  rcases bad with h | h | h
  · exact False.elim (h hr)
  · exact h
  · exact False.elim (h he)

theorem fresh_small_pair {K : Type} (key : Nat × Nat → K)
    (table : List K) (seen : List (Nat × Nat))
    (h : ∀ p ∈ seen, key p ∈ table) (p : Nat × Nat)
    (hf : key p ∉ table) : p ∉ seen := by
  intro hs
  exact hf (h p hs)

theorem patch_preserves {K : Type} (key : Nat × Nat → K)
    (table : List K) (seen : List (Nat × Nat))
    (h : ∀ p ∈ seen, key p ∈ table) (p : Nat × Nat) :
    ∀ q ∈ p :: seen, key q ∈ key p :: table := by
  intro q hq
  simp only [List.mem_cons] at hq ⊢
  rcases hq with rfl | hq
  · exact Or.inl rfl
  · exact Or.inr (h q hq)

theorem status_transport {Z : Type} (R Y : Z → Prop)
    (det : ∀ a b, R a → R b → (Y a ↔ Y b))
    (a b : Z) (ha : R a) (hb : R b) (hy : Y b) : Y a :=
  (det a b ha hb).mpr hy

theorem negative_outside_procedural_cover {P Z : Type} (R Y : Z → Prop)
    (inRange : P → Prop)
    (witness : ∀ p, inRange p → ∃ z, R z ∧ Y z)
    (det : ∀ a b, R a → R b → (Y a ↔ Y b))
    (p : P) (z : Z) (hr : R z) (hn : ¬Y z) : ¬inRange p := by
  intro hp
  obtain ⟨z',hr',hy'⟩ := witness p hp
  exact hn ((det z z' hr hr').mpr hy')

#print axioms failure_is_hard
#print axioms fresh_small_pair
#print axioms patch_preserves
#print axioms status_transport
#print axioms negative_outside_procedural_cover
