import Std
namespace D2314

theorem sum_zero_mod (p : Int) (xs : List Int)
    (h : ∀ x ∈ xs, x % p = 0) : xs.sum % p = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, x % p = 0 := fun x hx => h x (by simp [hx])
    rw [List.sum_cons,Int.add_emod,ha,ih ht,Int.zero_add]
    simp

theorem row_coeff_transfer (p : Int) (as bs : List Int)
    (h : ∀ z ∈ as.zip bs, z.1 % p = 0) :
    ((as.zip bs).map fun z => z.1*z.2).sum % p = 0 := by
  apply sum_zero_mod
  intro x hx
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hx
  rw [←he,Int.mul_emod,h z hz,Int.zero_mul]
  simp

-- Integer-valued Newton coefficients with congruences on coefficients
-- give the same congruence after evaluating integer binomial features.
theorem paired_transfer (p : Int) (a b c : Int) (h : (a-b) % p = 0) :
    (a*c-b*c) % p = 0 := by
  rw [←Int.sub_mul,Int.mul_emod,h,Int.zero_mul]
  simp

theorem basepoint_separates (p a b : Int)
    (ha : a % p ≠ 0) (hb : b % p = 0) : (b-a) % p ≠ 0 := by
  intro h
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
  rw [hb] at he
  exact ha he.symm

-- An annihilator product can be reduced modulo p after any zero factor.
theorem zero_factor (p a b : Int) (h : a % p = 0) : (a*b) % p = 0 := by
  rw [Int.mul_emod,h,Int.zero_mul]
  simp

theorem denominator_charge (k h v : Nat) (hv : v ≤ k+h) : v-k ≤ h := by omega

theorem zero_diag_requires_nonempty {α : Type} (xs : List α)
    (h : xs.length = 0) : xs = [] := List.length_eq_zero_iff.mp h

#print axioms sum_zero_mod
#print axioms row_coeff_transfer
#print axioms paired_transfer
#print axioms basepoint_separates
#print axioms zero_factor
#print axioms denominator_charge
#print axioms zero_diag_requires_nonempty
end D2314
