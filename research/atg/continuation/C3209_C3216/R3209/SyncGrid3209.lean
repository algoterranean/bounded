import Std
namespace ATG.SyncGrid3209

/-- Clear denominators in the heavy-image prefix weighting inequality. -/
theorem prefix_weight (p q c z : Nat) (h : q ≤ p*c) :
    q*z ≤ (p*c)*z := Nat.mul_le_mul_right z h

/-- One unknown good index contributes to the total success numerator. -/
theorem uniform_grid (a : List Nat) (x : Nat) (h : x ∈ a) : x ≤ a.sum := by
  induction a with
  | nil => simp at h
  | cons b a ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with h | h
    · subst b; omega
    · have hh := ih h; omega

/-- One-grid component collision extracted from collision of concatenated words. -/
theorem grid_collision {K : Nat} {α β : Type} (g : Fin K → α → β)
    (x y : α) (hne : x ≠ y) (h : (fun i => g i x) = (fun i => g i y)) :
    ∀ j, x ≠ y ∧ g j x = g j y :=
  fun j => ⟨hne, congrFun h j⟩

/-- Fixed padded output does not hide original output. -/
theorem pad_extract {α β : Type} (f : α → β) (tag : β → List Bool)
    (h : ∀ {u v}, tag u = tag v → u = v) (x x' : α) :
    tag (f x') = tag (f x) → f x' = f x := fun h' => h h'

/-- Any valid preimage suffices for a Lamport opening, with no injectivity assumption. -/
theorem unopened_preimage {α β : Type} (f : α → β) (sk : Bool → α)
    (b b' : Bool) (hne : b' ≠ b) (z : α)
    (hv : f z = f (sk b')) : b' ≠ b ∧ f z = f (sk b') := ⟨hne,hv⟩

#print axioms prefix_weight
#print axioms uniform_grid
#print axioms grid_collision
#print axioms pad_extract
#print axioms unopened_preimage
end ATG.SyncGrid3209
