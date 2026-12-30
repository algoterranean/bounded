import Std
set_option autoImplicit false
namespace Cycle1163

-- Normalize both distributions to a common denominator (repeat weights).
-- 3a ≥ 2N means true random acceptance ≥ 2/3.
theorem positive_majority (N a b : Nat)
    (hN : 0 < N) (hA : 2*N ≤ 3*a) (hGap : 6*a < 6*b+N) :
    N < 2*b := by omega

theorem negative_majority (N a b : Nat)
    (hN : 0 < N) (hA : 3*a ≤ N) (hGap : 6*b < 6*a+N) :
    2*b < N := by omega

theorem hitting_positive (N a b : Nat)
    (hN : 0 < N) (hA : 2*N ≤ 3*a) (hGap : 6*a < 6*b+N) :
    0 < b := by
  have := positive_majority N a b hN hA hGap
  omega

-- Local IW seed parameters ℓ=a*j, where j bounds log2(n^p).
-- If M≤j≤kM, then ℓ lies in a multiplicative hard window.
theorem hard_scale_alignment (M a j k K : Nat)
    (ha : 1 ≤ a) (hj₁ : M ≤ j) (hj₂ : j ≤ k*M)
    (hK : a*k ≤ K) :
    M ≤ a*j ∧ a*j ≤ K*M := by
  constructor
  · have h := Nat.mul_le_mul_right j ha
    simpa using Nat.le_trans hj₁ (by simpa using h)
  · have h := Nat.mul_le_mul_left a hj₂
    rw [← Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right M hK)

-- Short-table threshold u, security λ=u^4, time budget 2^(u^2).
theorem parameter_table_security (u C : Nat) (h : C ≤ u) :
    2^(C*u) ≤ 2^(u*u) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right u h)

theorem key_loading_bound (u n q : Nat) (h : u ≤ n) :
    (u^4)^q ≤ n^(4*q) := by
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

-- A polynomial-time adversary on a code of size ≤2^(C*u)
-- has a time envelope at most 2^((C*k+c)*u), which eventually
-- lies below the subexponential security bound.
theorem adversary_scale (u C k c m : Nat)
    (hm : m ≤ 2^(C*u)) (hu : C*k+c ≤ u) :
    2^(c*u)*m^k ≤ 2^(u*u) := by
  have h₁ : m^k ≤ (2^(C*u))^k := Nat.pow_le_pow_left hm _
  have h₂ := Nat.mul_le_mul_left (2^(c*u)) h₁
  rw [← Nat.pow_mul, ← Nat.pow_add] at h₂
  have he : c*u + C*u*k = (C*k+c)*u := by
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]
  rw [he] at h₂
  exact Nat.le_trans h₂ (parameter_table_security u (C*k+c) hu)

#print axioms positive_majority
#print axioms negative_majority
#print axioms hitting_positive
#print axioms hard_scale_alignment
#print axioms parameter_table_security
#print axioms key_loading_bound
#print axioms adversary_scale
end Cycle1163
