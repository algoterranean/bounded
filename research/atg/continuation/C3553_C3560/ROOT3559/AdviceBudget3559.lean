import Mathlib.Tactic.Ring
import Std
namespace ROOT3559

-- Integer multiples of the security denominator give a particularly
-- simple subfamily of the asymptotic parameter inequalities in NOTE.
-- The external proof handles roundings/all n separately.
def nExp (c t:Nat):Nat := 12*(c+4)*t
def kExp (c t:Nat):Nat := 4*(c+4)*t
def qExp (c t:Nat):Nat := c*t

theorem n_k_ratio (c t:Nat): nExp c t = 3*kExp c t := by
  unfold nExp kExp
  ring

theorem queryScale (c t:Nat): 2*(kExp c t + qExp c t) ≤ nExp c t := by
  unfold kExp qExp nExp
  ring_nf
  omega

theorem successScale (c t:Nat)(ht:1≤t):
    2*(kExp c t + qExp c t + t + 2) ≤ nExp c t := by
  unfold kExp qExp nExp
  ring_nf
  omega

theorem adviceScale (c t:Nat):4*t≤kExp c t := by
  unfold kExp
  exact Nat.mul_le_mul_right t (by omega)

theorem lowHitBudget (c t:Nat):
    (2^t)^3 * 2^t ≤ 2^(kExp c t) := by
  rw [←Nat.pow_mul,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have h:=adviceScale c t;omega)

-- An elementary denominator-cleared dyadic fresh-hit bound.
-- Probability law and sampling remain external to these arithmetic checks.
theorem freshHitDyadic (H Q N:Nat)(h:4*Q≤N):
    2^H*(2*Q)^H≤N^H := by
  rw [←Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem lowHitDyadic (l Q E N:Nat)(h:4*Q*E≤N):
    2^l*(2*Q*E)^l≤N^l := by
  rw [←Nat.mul_pow]
  apply Nat.pow_le_pow_left
  convert h using 1 <;> ring

#print axioms n_k_ratio
#print axioms queryScale
#print axioms successScale
#print axioms adviceScale
#print axioms lowHitBudget
#print axioms freshHitDyadic
#print axioms lowHitDyadic
end ROOT3559
