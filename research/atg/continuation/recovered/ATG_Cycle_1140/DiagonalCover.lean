import Std

namespace Cycle1140

/-- Semantic kernel of diagonal range-cover elimination. -/
theorem diagonal_cover_eliminate {W : Type} (sat : W → Prop)
    (out : Nat → W → W) (cover : Nat → W → Prop) (rounds : Nat)
    (disj : ∀ y, ¬ sat y ∨ ∃ i, i < rounds ∧ sat (out i y))
    (mem : ∀ i, i < rounds → ∀ y, cover i (out i y))
    (reject : ∀ i, i < rounds → ∀ a, cover i a → ¬ sat a) :
    ∀ y, ¬ sat y := by
  intro y hy
  rcases disj y with h | ⟨i, hi, hs⟩
  · exact h hy
  · exact reject i hi (out i y) (mem i hi y) hs

/-- A certified factorization yields a finite cover indexed by its feature type. -/
theorem factor_cover {W G : Type} (f : W → W) (g : W → G) (h : G → W)
    (cert : ∀ y, f y = h (g y)) : ∀ y, ∃ z, f y = h z := by
  intro y
  exact ⟨g y, cert y⟩

theorem factor_reject {W G : Type} (sat : W → Prop)
    (f : W → W) (g : W → G) (h : G → W)
    (cert : ∀ y, f y = h (g y)) (reject : ∀ z, ¬ sat (h z)) :
    ∀ y, ¬ sat (f y) := by
  intro y
  rw [cert y]
  exact reject (g y)

/-- In a one-hot incidence tensor, each reachable output exposes one coefficient. -/
def oneHot {W : Type} [DecidableEq W] (f : W → W) (y a : W) : Nat :=
  if f y = a then 1 else 0

theorem oneHot_at_preimage {W : Type} [DecidableEq W] (f : W → W)
    (y a : W) (h : f y = a) : oneHot f y a = 1 := by
  simp [oneHot, h]

theorem oneHot_other {W : Type} [DecidableEq W] (f : W → W)
    (y a b : W) (h : f y = a) (hab : a ≠ b) : oneHot f y b = 0 := by
  simp [oneHot, h, hab]

theorem oneHot_distinct_cols {W : Type} [DecidableEq W] (f : W → W)
    (a b : W) (hab : a ≠ b) (ha : ∃ y, f y = a) :
    (fun y => oneHot f y a) ≠ (fun y => oneHot f y b) := by
  intro eq
  obtain ⟨y, hy⟩ := ha
  have h := congrFun eq y
  rw [oneHot_at_preimage f y a hy, oneHot_other f y a b hy hab] at h
  exact Nat.noConfusion h

/-- Selecting a constant assignment for the current challenge gives one output,
    even when the solver code had previously been chosen adaptively. -/
theorem fixed_output_cover {W : Type} (a : W) :
    ∀ _y : W, ∃ z : Unit, (fun _ : Unit => a) z = a := by
  intro _
  exact ⟨(), rfl⟩

end Cycle1140
