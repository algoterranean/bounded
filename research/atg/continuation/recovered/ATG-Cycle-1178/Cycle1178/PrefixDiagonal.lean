import Std
set_option autoImplicit false
namespace Cycle1178

-- Native short-input branch establishes correctness up to N. A purported
-- checked failure therefore lies strictly beyond N.
theorem beyond_prefix (N n : Nat) (ok : Nat → Prop)
    (hp : ∀ m, m ≤ N → ok m) (bad : ¬ ok n) : N < n := by
  exact Nat.lt_of_not_ge (fun hn => bad (hp n hn))

-- For sufficiently large input n, the elementary brute-force bound
-- C*(2^a)^n*(n+2)^c fits the variable clock.
theorem brute_bound (C a c n s : Nat)
    (hc : C ≤ n+2) (ha : 2^a ≤ n+2)
    (hs : n+c+1 ≤ s) :
    C * (2^a)^n * (n+2)^c ≤ (n+2)^s := by
  have hpow : (2^a)^n ≤ (n+2)^n := Nat.pow_le_pow_left ha n
  calc
    C * (2^a)^n * (n+2)^c
        ≤ (n+2) * (n+2)^n * (n+2)^c := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hpow)
    _ = (n+2)^(n+c+1) := by
          rw [show n+c+1 = 1+n+c by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    _ ≤ (n+2)^s := Nat.pow_le_pow_right (by omega) hs

theorem prefix_half_budget (n s c : Nat)
    (hn : n ≤ s/2) (hc : 2*(c+1) ≤ s) :
    n+c+1 ≤ s := by omega

-- If a long-branch candidate is a genuine failure, the actual verified
-- success path must exceed the long input's inclusive clock, not just 2^s.
theorem diagonal_cost (N n s T : Nat)
    (hn : N < n) (hT : (n+2)^s < T) :
    (N+2)^s < T := by
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) s) hT

theorem budget_contradiction (N n s T L d : Nat)
    (hn : N < n) (hT : (n+2)^s < T)
    (hbudget : T ≤ L^d) :
    (N+2)^s < L^d :=
  Nat.lt_of_lt_of_le (diagonal_cost N n s T hn hT) hbudget

theorem separable_exponential (K u v : Nat) :
    2^(K*(u+v)) = 2^(K*u) * 2^(K*v) := by
  rw [Nat.mul_add, Nat.pow_add]

#print axioms beyond_prefix
#print axioms brute_bound
#print axioms prefix_half_budget
#print axioms diagonal_cost
#print axioms budget_contradiction
#print axioms separable_exponential
end Cycle1178
