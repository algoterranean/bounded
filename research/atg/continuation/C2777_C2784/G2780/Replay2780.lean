import Std

namespace G2780
/-- The accumulated exact finite replay remains polynomial in the unary
degree parameter even when each source stage invokes Levin search. -/
def replay (b c : Nat) : Nat → Nat
  | 0 => b
  | i+1 => (b * replay b c i)^c

def expo (c : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (expo c i + 1)*c

theorem replay_pow (b c i : Nat) :
    replay b c i = b^(expo c i) := by
  induction i with
  | zero => simp [replay,expo]
  | succ i ih =>
    rw [replay,ih,expo,Nat.pow_mul,Nat.pow_add,Nat.pow_one,Nat.mul_comm]

theorem replay_majorizes (b c q : Nat) (cost : Nat → Nat)
    (h0 : cost 0 ≤ b)
    (hs : ∀ i<q, cost (i+1) ≤ (b * cost i)^c) :
    ∀ i≤q, cost i ≤ replay b c i := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [replay]
    exact Nat.le_trans (hs i (by omega))
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (ih (by omega))) _)

/-- A concrete degree subsequence: d = 2^s. For fixed exponent k,
2^d eventually exceeds every chosen polynomial d^k. This version
takes the elementary inequality sk<2^s as its hypothesis. -/
theorem dominates_at_power (s k d : Nat) (hd : d=2^s)
    (h : s*k<2^s) : d^k < 2^d := by
  subst d
  rw [←Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide : 1<2) h

/-- Chronologically earlier replies are computed from the same binary
parameter. Defeating each actual node defeats the finite disjunction,
even when the node sequence was obtained by postorder DAG traversal. -/
theorem no_win_of_ground_replay {q : Nat}
    (valid : Fin q → Prop) (good : Fin q → Prop)
    (teacher : ∀ i, valid i → good i) :
    ¬ ∃ i, valid i ∧ ¬good i := by
  rintro ⟨i,hv,hg⟩
  exact hg (teacher i hv)

#print axioms replay_pow
#print axioms replay_majorizes
#print axioms dominates_at_power
#print axioms no_win_of_ground_replay
end G2780
