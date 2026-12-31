import Std
namespace R3549

def padLen (m : Nat) : Nat := 2^((m+1)*(m+1))

theorem payload_query_strict (m q : Nat) (h : q ≤ 2^m) :
    q < padLen m := by
  unfold padLen
  have hm : m+1 ≤ (m+1)*(m+1) := by
    have hh := Nat.mul_le_mul_left (m+1) (show 1≤m+1 by omega)
    simpa using hh
  exact Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Number of possible canonical compact payloads, including all smaller sizes. -/
def countWords : Nat → Nat
  | 0 => 1
  | m+1 => countWords m + 2^(m+1)

theorem countWords_exact (m : Nat) : countWords m + 1 = 2^(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [countWords]
      change countWords m + 2^(m+1) + 1 = 2^((m+1)+1)
      rw [Nat.pow_succ]
      omega

/-- Sequentially revealed permutation pairs have a cumulative query bound. -/
theorem exposure_step (j q seen new : Nat)
    (hseen : seen ≤ j*(q+1)) (hnew : new≤q+1) :
    seen+new ≤ (j+1)*(q+1) := by
  rw [Nat.add_mul]
  omega

/-- If k(q+1)/goodCount≤1/2 then the kth moment bound is dyadic
after clearing the rational denominator. This checks the arithmetic
part only, not the probability argument for adaptively queried permutations. -/
theorem dyadic_tail_cleared (k q goodCount : Nat)
    (h : 2*(k*(q+1))≤goodCount) :
    2^k*(k*(q+1))^k≤goodCount^k := by
  rw [←Nat.mul_pow]
  exact Nat.pow_le_pow_left h _

theorem service_table_bound (m tableBits : Nat) (h : tableBits≤countWords m) :
    tableBits<2^(m+1) := by
  have hc:=countWords_exact m
  omega

#print axioms payload_query_strict
#print axioms countWords_exact
#print axioms exposure_step
#print axioms dyadic_tail_cleared
#print axioms service_table_bound
end R3549
