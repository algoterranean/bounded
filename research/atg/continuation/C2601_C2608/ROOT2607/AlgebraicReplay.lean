import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega
open scoped BigOperators

namespace AlgebraicReplay2607
variable {α ι R : Type} [DecidableEq α] [DecidableEq ι]

/-- Adding a disjoint Boolean support of total weight zero preserves
an actual linear measurement. -/
theorem linear_flip [AddCommMonoid R] (old added : Finset α)
    (w : α → R) (hdisj : Disjoint old added)
    (hzero : ∑ x ∈ added, w x = 0) :
    ∑ x ∈ old ∪ added, w x = ∑ x ∈ old, w x := by
  rw [Finset.sum_union hdisj, hzero, add_zero]

/-- Combining disjoint blocks that are zero at one place with
zero total at another preserves both arithmetic places. -/
theorem mixed_block [AddCommMonoid R] {S : Type} [AddCommMonoid S]
    (indices : Finset ι) (blocks : ι → Finset α)
    (u : α → R) (v : α → S)
    (hi : indices.Nonempty) (hdisj : (↑indices : Set ι).PairwiseDisjoint blocks)
    (hn : ∀ i ∈ indices, (blocks i).Nonempty)
    (hu : ∀ i ∈ indices, ∑ x ∈ blocks i, u x = 0)
    (hv : ∑ i ∈ indices, ∑ x ∈ blocks i, v x = 0) :
    (indices.biUnion blocks).Nonempty ∧
    (∑ x ∈ indices.biUnion blocks, u x) = 0 ∧
    (∑ x ∈ indices.biUnion blocks, v x) = 0 := by
  obtain ⟨i, h⟩ := hi
  refine ⟨Finset.biUnion_nonempty.mpr ⟨i,h,hn i h⟩, ?_, ?_⟩
  · rw [Finset.sum_biUnion hdisj]
    exact Finset.sum_eq_zero hu
  · rwa [Finset.sum_biUnion hdisj]

/-- When the added nonempty witness support lies in a paid candidate list,
a scan can recover a real witness without computing the zero-sum subset. -/
theorem recover_from_pool (pool added : Finset α) (h : added.Nonempty)
    (sub : added ⊆ pool) :
    ∃ x ∈ pool, x ∈ added := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x, sub hx, hx⟩

/-- Finite CRT/linear-measurement preservation survives any paid product
of values already preserved, including powers with divergent exponents. -/
theorem amplification_no_new_measurement [CommMonoid R]
    (measurement₁ measurement₂ : α → R) (pts : List α) (e : Nat)
    (same : ∀ x ∈ pts, measurement₁ x = measurement₂ x) :
    ((pts.map measurement₁).prod)^e = ((pts.map measurement₂).prod)^e := by
  have hmap : pts.map measurement₁ = pts.map measurement₂ := by
    induction pts with
    | nil => rfl
    | cons x xs ih =>
        have hx := same x (by simp)
        have hs : ∀ y ∈ xs, measurement₁ y = measurement₂ y := by
          intro y hy
          exact same y (by simp [hy])
        simp [hx, ih hs]
  rw [hmap]

/-- Nonlinear truncated weighted contractions can be tracked in a
commutative product group: identity block inserts change no coefficient. -/
theorem multiplicative_flip [CommMonoid R] (old added : Finset α)
    (factor : α → R) (hdisj : Disjoint old added)
    (hid : ∏ x ∈ added, factor x = 1) :
    ∏ x ∈ old ∪ added, factor x = ∏ x ∈ old, factor x := by
  rw [Finset.prod_union hdisj, hid, mul_one]

/-- If aggregate modulus exceeds the maximum Boolean support size,
the residue of the all-ones weight evaluation is the exact count. -/
theorem full_precision (n count M : Nat) (hc : count ≤ 2^n)
    (hM : 2^n < M) : count % M = count := by
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt hc hM)

/-- A single unit-weight query separates the exact zero count at sufficient
precision, even though low precision can erase every observed difference. -/
theorem full_precision_distinguishes (n count M : Nat) (hc : count ≤ 2^n)
    (hM : 2^n < M) : count % M = 0 ↔ count = 0 := by
  rw [full_precision n count M hc hM]

#print axioms linear_flip
#print axioms mixed_block
#print axioms recover_from_pool
#print axioms amplification_no_new_measurement
#print axioms multiplicative_flip
#print axioms full_precision
#print axioms full_precision_distinguishes
end AlgebraicReplay2607
