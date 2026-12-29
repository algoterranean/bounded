import Std
namespace D2298

theorem sum_mod_zero (p : Int) (xs : List Int)
    (h : ∀ x ∈ xs, x % p = 0) : xs.sum % p = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y % p = 0 := fun y hy => h y (by simp [hy])
    rw [List.sum_cons, Int.add_emod, hx, ih ht]
    simp

-- The chosen largest differing index has no later terms. Every prior
-- contribution is zero modulo p, whereas its own contribution is nonzero.
theorem last_digit_separates (p d a : Int) (prev : List Int)
    (hz : ∀ x ∈ prev, x % p = 0) (hu : (a*d) % p ≠ 0) :
    (prev.sum + a*d) % p ≠ 0 := by
  rw [Int.add_emod, sum_mod_zero p prev hz, Int.zero_add, Int.emod_emod]
  exact hu

-- Any p-integral linear combination of zero residues remains zero.
theorem zero_residue_combo {I : Type} (p : Int) (c v : I → Int) (is : List I)
    (h : ∀ i ∈ is, v i % p = 0) :
    (is.map fun i => c i * v i).sum % p = 0 := by
  apply sum_mod_zero
  intro x hx
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
  rw [←he,Int.mul_emod,h i hi,Int.mul_zero]
  simp

-- After clearing the p-part of a denominator, agreement mod p*s implies
-- agreement mod p before clearing (here an integer quotient witness).
theorem clear_paid_factor (s p x y k : Int) (hs : s ≠ 0)
    (h : s*x - s*y = s*(p*k)) : x-y = p*k := by
  have hh : s*(x-y-p*k)=0 := by
    rw [Int.mul_sub,Int.mul_sub,h,Int.sub_self]
  have hz := (Int.mul_eq_zero.mp hh).resolve_left hs
  omega

-- For a finite list of genuine selected records, a unit-hit prior record
-- cannot exist if the current query was uncovered by the catalogue.
theorem fresh_hit {W : Type} (Val : W → Prop) (catalogue : List W) (w : W)
    (h : ∀ u ∈ catalogue, ¬ Val u) (hw : Val w) :
    w ∉ catalogue := fun hm => h w hm hw

theorem catalogue_after_hit {W : Type} (Val : W → Prop) (catalogue : List W)
    (w : W) (hw : Val w) : ∃ u ∈ w :: catalogue, Val u :=
  ⟨w, by simp, hw⟩

-- Simple arithmetic corollary of the exact injection estimate.
theorem denominator_budget (n r h : Nat) (bound : n ≤ r*(h+1)) :
    n ≤ r*h+r := by
  simpa [Nat.mul_add] using bound

-- Distinct-place sharp example: powers of a common product divide powers
-- of the denominator separately.
theorem common_product_pow (p q n : Nat) :
    (p*q)^n = p^n*q^n := by simp [Nat.mul_pow]

#print axioms sum_mod_zero
#print axioms last_digit_separates
#print axioms zero_residue_combo
#print axioms clear_paid_factor
#print axioms fresh_hit
#print axioms catalogue_after_hit
#print axioms denominator_budget
#print axioms common_product_pow
end D2298
