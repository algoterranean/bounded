import Std
namespace Committee
theorem zero_fold {R : Type} (z : R) (add : R → R → R)
    (addzero : add z z = z) (l : List R) (h : ∀ x ∈ l, x = z) :
    l.foldr add z = z := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, y = z := by
      intro y hy
      exact h y (by simp [hy])
    rw [List.foldr_cons, hx, ih hs, addzero]
theorem committee_of_selected_cover {X Y R : Type} (z : R)
    (V : X → Y → Prop) (B : X → Y → R) (rows : List X)
    (sound : ∀ x y, B x y ≠ z → V x y)
    (cover : ∀ y, (∃ x, V x y) → ∃ x, B x y ≠ z)
    (spanzero : ∀ y, (∀ x ∈ rows, B x y = z) → ∀ x, B x y = z) :
    (∃ y, ∀ x, ¬ V x y) ∨ (∀ y, ∃ x ∈ rows, V x y) := by
  classical
  by_cases h : ∃ y, ∀ x ∈ rows, B x y = z
  · left
    obtain ⟨y, hy⟩ := h
    refine ⟨y, ?_⟩
    intro x hx
    obtain ⟨w, hw⟩ := cover y ⟨x, hx⟩
    exact hw (spanzero y hy w)
  · right
    intro y
    have hn : ¬ (∀ x ∈ rows, B x y = z) := by
      intro hy
      exact h ⟨y, hy⟩
    have ht : ∃ x ∈ rows, B x y ≠ z := by
      exact Classical.byContradiction (fun hh => hn (fun x hx => Classical.byContradiction (fun hne => hh ⟨x, hx, hne⟩)))
    obtain ⟨x, hx, hne⟩ := ht
    exact ⟨x, hx, sound x y hne⟩
theorem represented_linear_zero {X Y R : Type} (z : R)
    (add mul : R → R → R) (az : add z z = z)
    (mz : ∀ x, mul x z = z)
    (B : X → Y → R) (coef : X → X → R) (rows : List X)
    (repr : ∀ x y, B x y = (rows.map (fun i => mul (coef x i) (B i y))).foldr add z) :
    ∀ y, (∀ i ∈ rows, B i y = z) → ∀ x, B x y = z := by
  intro y hy x
  rw [repr]
  apply zero_fold z add az
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  rw [hy i hi, mz]
#print axioms zero_fold
#print axioms committee_of_selected_cover
#print axioms represented_linear_zero
end Committee
