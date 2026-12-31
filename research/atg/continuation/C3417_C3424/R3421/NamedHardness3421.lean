import Std
namespace NamedHardness3421

/-- Exact tail constant and volume constant, without real arithmetic. -/
theorem noise_const : 2*5^4 ≤ 6^4 ∧ 6*6561 ≤ 5*8192 := by decide
theorem volume_const : 8*16^4 ≤ 27^4 := by decide

theorem pow_mul_bound {a b c n : Nat} (h : a*b ≤ c) :
    a^n*b^n ≤ c^n := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left h n

theorem noise_decay (n : Nat) : 2^n*(5^(4*n)) ≤ 6^(4*n) := by
  have h := pow_mul_bound (n:=n) noise_const.1
  simpa [Nat.pow_mul] using h

theorem volume_decay (n : Nat) : 8^n*16^(4*n) ≤ 27^(4*n) := by
  have h := pow_mul_bound (n:=n) volume_const
  simpa [Nat.pow_mul] using h

/-- Equal-mixture misclassification bound: each branch error is charged once. -/
theorem distinction_from_accuracy {total p u e1 e0 wrong1 wrong0 : Nat}
    (hp : total ≤ p+e1+wrong1) (hu : u ≤ e0+wrong0) :
    total ≤ p+e1+wrong1+e0+wrong0 ∧
    u ≤ e0+wrong0 := by exact ⟨by omega,hu⟩

/-- If total equals 8 units and both statistical label errors plus
classification errors total at most 2 units, the difference is at least 6. -/
theorem advantage_lower {total p u errors stat : Nat}
    (h : total+u ≤ p+errors+stat)
    (he : 4*(errors+stat) ≤ total) : 3*total+4*u ≤ 4*p := by omega

/-- Every successfully inverted original preimage is either a collision
or belongs to the set of exact originals reproduced by the inverter.
Cardinality of exact originals is paid by the range size separately. -/
theorem collision_budget {success exactHit collision range : Nat}
    (h : success ≤ exactHit+collision) (hcard : exactHit ≤ range) :
    success ≤ collision+range := by omega

theorem compression_gap (bits gap : Nat) :
    2^bits*2^gap = 2^(bits+gap) := by exact (Nat.pow_add 2 bits gap).symm

#print axioms noise_const
#print axioms volume_const
#print axioms noise_decay
#print axioms volume_decay
#print axioms distinction_from_accuracy
#print axioms advantage_lower
#print axioms collision_budget
#print axioms compression_gap
end NamedHardness3421
