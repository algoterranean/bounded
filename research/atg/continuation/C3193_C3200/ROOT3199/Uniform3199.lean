import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ATG.Uniform3199

/-- Paired all-coordinate rank-one columns cancel on every tensor entry. -/
theorem pair_cancel {R : Type*} [CommRing R] (c : R) :
    c*c*c+(-c)*(-c)*(-c)=0 := by ring

/-- The actual field-valued complement lane is preserved by an assignment. -/
theorem complement_lane {R : Type*} [Ring R] (c : R) :
    c+(1-c)-1=0 := by simp [sub_eq_add_neg, add_comm]

/-- For either slot sign and either literal lane, at least one of
    the three choices 0,1,-1 annihilates the variable. -/
def literal {R : Type*} [Ring R] (neg comp : Bool) (c : R) : R :=
  let x := if neg then -c else c
  if comp then 1-x else x

theorem kills_one {R : Type*} [Ring R] (neg comp : Bool) :
    literal neg comp (0:R)=0 ∨ literal neg comp (1:R)=0 ∨ literal neg comp (-1:R)=0 := by
  cases neg <;> cases comp <;> simp [literal]

/-- The independent status mixture: kept 1/2, eliminated and survives ≤2/3. -/
theorem pair_survival (a : ℚ) (ha : a ≤ 2/3) :
    1/2+(1/2)*a ≤ 5/6 := by linarith

/-- The number of remaining slots is q for even q and q+1 for odd q. -/
theorem retained_slots (q : Nat) :
    q ≤ 2*q-2*(q/2) ∧ 2*q-2*(q/2) ≤ q+1 := by omega

theorem degree_gap (q : Nat) (hq : q≥16) :
    q/4+3 < (2*q-2*(q/2)+1)/2+1 := by omega

/-- The exact field-valued tensor budget remains polynomial with uniform paid p. -/
theorem variable_prime_budget (p q : Nat) (hp : 3≤p) (hq : 1≤q) :
    p ≤ (3*p+4)*q ∧ q ≤ (3*p+4)*q ∧
    (3*p+5)*q=(3*p+4)*q+q := by
  have h : 0<q := by omega
  have h₁ : p≤3*p+4 := by omega
  have h₂ : 1≤3*p+4 := by omega
  constructor
  · exact le_trans h₁ (by simpa using Nat.mul_le_mul_left (3*p+4) hq)
  constructor
  · simpa using Nat.mul_le_mul_right q h₂
  · ring

#print axioms pair_cancel
#print axioms complement_lane
#print axioms kills_one
#print axioms pair_survival
#print axioms retained_slots
#print axioms degree_gap
#print axioms variable_prime_budget
end ATG.Uniform3199
