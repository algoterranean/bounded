import Lean

theorem component_no_transport {F C W : Type} (V : F → W → Prop)
    (VC : C → W → Prop) (core : F → C) (proj : W → W)
    (hproj : ∀ f w, V f w → VC (core f) (proj w))
    (f : F) (hn : ∀ w, ¬VC (core f) w) : ∀ w, ¬V f w :=
  fun w hw => hn _ (hproj f w hw)

theorem component_all_yes_append {C : Type} (Y : C → Prop)
    (a b : List C) : (∀ c ∈ a ++ b, Y c) ↔
      (∀ c ∈ a, Y c) ∧ (∀ c ∈ b, Y c) := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
           fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · intro h c hc
    rcases List.mem_append.mp hc with ha | hb
    · exact h.1 c ha
    · exact h.2 c hb

theorem duplicated_component_reuse {C W : Type} (V : C → W → Prop)
    (key : C) (w : W) (h : V key w) (cs : List C)
    (same : ∀ c ∈ cs, c = key) : ∀ c ∈ cs, V c w := by
  intro c hc
  rw [same c hc]
  exact h

theorem stable_core_rejects_alias {F C : Type} (contains : F → C → Prop)
    (NO : F → Prop) (core : C) (rule : ∀ f, contains f core → NO f)
    (newKey : F) (same : contains newKey core) : NO newKey := rule newKey same

theorem tag_distinct (n i j r s : Nat) (hi : i < j) (hr : r ≤ n)
    (hs : s ≤ n) : r + 1 + i*(n+2) ≠ s + 1 + j*(n+2) := by
  intro h
  have hj : i+1 ≤ j := hi
  have hm := Nat.mul_le_mul_right (n+2) hj
  rw [Nat.add_mul] at hm
  simp at hm
  omega

#print axioms component_no_transport
#print axioms component_all_yes_append
#print axioms duplicated_component_reuse
#print axioms stable_core_rejects_alias
#print axioms tag_distinct
