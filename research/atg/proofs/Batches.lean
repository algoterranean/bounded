import Std

namespace TrackA.Batches

-- A99. A late success has strictly less slack than the lost interval.
theorem strip (n h t s : Nat) (endpt : t ≤ (n+h+2)^2)
    (late : (n+2)^2 < t-s) :
    (n+h+2)^2 - t + s < (n+h+2)^2 - (n+2)^2 := by
  omega

-- PI-120. A center fiber with a forced bit opposite to it.
theorem forced {α : Type} (a : α) (f : α → Bool) (ok : α → Prop)
    (pin : ∀ x, x ≠ a → ok x → f x ≠ f a)
    (x : α) (ne : x ≠ a) (same : f x = f a) : ¬ok x :=
  fun h => pin x ne h same

-- PI-122. Surjectivity on patterns suffices for an exclusion.
theorem covered {α β γ : Type} (trial : α → β) (sweep : γ → β)
    (good : β → Prop) (cover : ∀ x, ∃ i, sweep i = trial x)
    (excluded : ∀ i, ¬good (sweep i)) (x : α) : ¬good (trial x) := by
  obtain ⟨i,h⟩ := cover x
  rw [← h]
  exact excluded i

-- PI-123. If a bundle from separated ranges cannot exist, a whole range fails.
theorem gap {ι α : Type} (R : ι → α → Prop)
    (excl : ¬ ∃ f : ι → α, ∀ i, R i (f i)) :
    ∃ i, ∀ a, ¬ R i a := by
  classical
  apply Classical.byContradiction
  intro bad
  have h : ∀ i, ∃ a, R i a := by
    intro i
    exact Classical.byContradiction (fun no => bad ⟨i,fun a r => no ⟨a,r⟩⟩)
  exact excl ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

end TrackA.Batches

#print axioms TrackA.Batches.strip
#print axioms TrackA.Batches.forced
#print axioms TrackA.Batches.covered
#print axioms TrackA.Batches.gap
