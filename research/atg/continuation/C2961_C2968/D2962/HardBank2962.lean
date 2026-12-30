import Std
namespace ATG.HardBank2962

-- Connected acyclic output subgraph with t reachable input leaves and
-- g binary gates has at least g+t-1 edges, at most 2g.
theorem dependency_bound (g t edges : Nat)
    (connected : g+t≤edges+1) (fanin : edges≤2*g) : t≤g+1 := by omega

-- Opposite parity in each pair, while gate output independent of
-- selected missing variable: exactly one agreement.
theorem parity_pair (p c : Bool) :
    (if c=p then 1 else 0 : Nat) + (if c= !p then 1 else 0 : Nat)=1 := by
  cases p <;> cases c <;> decide

-- Each of the finite small arities 5..15 has floor((2^r)^(1/4))
-- strictly less than r-1. Pairing gives exact half agreement.
theorem small_arities :
    ∀ r ∈ [5,6,7,8,9,10,11,12,13,14,15], 2^r < (r-1)^4 := by decide

-- A finite upper-tail summation: geometric bound from large integer
-- exponent, no precision-dependent cardinal exponent.
theorem two_power_large (j : Nat) : 2^(j+8)≥2*(j+8)+3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j.succ+8=(j+8)+1 by omega,Nat.pow_succ]
    omega

theorem tail_exponent (r : Nat) (hr : 16≤r) :
    r+2≤2^(r/2) := by
  have h : 8≤r/2 := by omega
  have hh := two_power_large (r/2-8)
  rw [show r/2-8+8=r/2 by omega] at hh
  omega

-- If independent hidden root event has conditional probability≥1/2,
-- every old fixed-exponent substantial conjunction remains so.
theorem mass_shift (n c total good : Nat) (hn : 2≤n)
    (h : total≤2*good*n^c) : total≤good*n^(c+1) := by
  calc
    total ≤ 2*good*n^c := h
    _ = 2*(good*n^c) := by rw [Nat.mul_assoc]
    _ ≤ n*(good*n^c) := Nat.mul_le_mul_right _ hn
    _ = good*n^(c+1) := by rw [Nat.pow_succ,Nat.mul_comm n (good*n^c),Nat.mul_assoc]

#print axioms dependency_bound
#print axioms parity_pair
#print axioms small_arities
#print axioms two_power_large
#print axioms tail_exponent
#print axioms mass_shift
end ATG.HardBank2962
