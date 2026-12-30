import Std
namespace A1713
theorem fixed_safety_transport {S Val J : Prop}
    (relative : S → Val → J) (omitJ : ¬J) : S → ¬Val :=
  fun s w => omitJ (relative s w)
theorem compose_uniform {α β γ : Type} (V : α → Prop)
    (Short : α → β → Prop) (Rel : α → γ → Prop)
    (cover : ∀ x, V x → ∃ s, Short x s)
    (comp : ∀ x s, Short x s → ∃ c, Rel x c) :
    ∀ x, V x → ∃ c, Rel x c := by
  intro x h
  obtain ⟨s,hs⟩ := cover x h
  exact comp x s hs
theorem recursive_forge_gap {Base Forge : Prop}
    (h : Base ∨ Forge) (noBase : ¬Base) : Forge := by
  rcases h with hb | hf
  · exact False.elim (noBase hb)
  · exact hf
theorem rank_descent_impossible {P : Nat → Prop}
    (lower : ∀ r, P r → ∃ s < r, P s) : ∀ r, ¬P r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind n ih =>
      intro hp
      obtain ⟨s,hs,hp2⟩ := lower n hp
      exact ih s hs hp2
#print axioms fixed_safety_transport
#print axioms compose_uniform
#print axioms recursive_forge_gap
#print axioms rank_descent_impossible
end A1713
