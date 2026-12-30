import Std
namespace Root2319

theorem positive_scaled_gap (q err d : Int)
    (he : 4*err ≤ q) (hd : q ≤ d) :
    3*q ≤ 4*(d-err) := by omega

theorem negative_scaled_gap (q err d : Int)
    (he : 4*err ≤ q) (hd : d ≤ -q) :
    4*(d+err) ≤ -3*q := by omega

theorem pDigit_nonzero_mod (p d : Int)
    (hd : 0 < d) (hlt : d < p) : d % p ≠ 0 := by
  rw [Int.emod_eq_of_lt (by omega) hlt]
  omega

theorem sparse_count_budget (k a b : Nat)
    (ha : a ≤ k) (hb : b ≤ k) : a+b ≤ 2*k := by omega

theorem sparse_error_budget (k e q : Nat) (h : 8*k*e ≤ q) :
    4*(2*k*e) ≤ q := by
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

theorem last_diff_cancellation {X : Type} {i j : Nat} {x y : Nat → X}
    (h : ∀ t, i < t → x t = y t) (hij : i < j) : x j = y j := h j hij

theorem graded_restrict {I : Type} (e : I → Nat) (a b : Nat)
    (h : a ≤ b) (i : I) (hi : e i ≤ a) : e i ≤ b :=
  Nat.le_trans hi h

theorem different_unit_key {I : Type} (x y : I → Bool)
    (j : I) (h : x j ≠ y j) : ¬ (∀ k, x k = y k) := fun hxy => h (hxy j)

theorem zero_rank_gap {A : Type} (v w : A) (f : A → Int)
    (h : 0 < f v - f w) : v ≠ w := by
  intro hh
  rw [hh] at h
  omega

#print axioms positive_scaled_gap
#print axioms negative_scaled_gap
#print axioms pDigit_nonzero_mod
#print axioms sparse_count_budget
#print axioms sparse_error_budget
#print axioms last_diff_cancellation
#print axioms graded_restrict
#print axioms different_unit_key
#print axioms zero_rank_gap
end Root2319
