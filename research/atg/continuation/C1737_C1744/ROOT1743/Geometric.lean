import Std

namespace ATGRoot1743

theorem lower_population_margin (c K R : Nat) (h : c+2 < K) (hR : 0 < R) :
    (K+c+2)*R < (K+K)*R := by
  apply Nat.mul_lt_mul_of_pos_right _ hR
  omega

theorem witness_population_margin (c b K R : Nat) (h : b+c+2 < K) (hR : 0 < R) :
    (b+c+2)*R < K*R := Nat.mul_lt_mul_of_pos_right h hR

theorem signature_population_margin (c s K R : Nat) (h : s+1+c+2 < K) (hR : 0 < R) :
    (s+1+c+2)*R < K*R := Nat.mul_lt_mul_of_pos_right h hR

theorem mixed_radix_step (base lo hi lo' hi' : Nat)
    (hhi : hi < base) (hlo : lo < lo') :
    lo*base+hi < lo'*base+hi' := by
  have hnext : lo+1 ≤ lo' := by omega
  have hm := Nat.mul_le_mul_right base hnext
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

theorem safe_transport (SATF SATG accepted : Prop)
    (forward : SATF → SATG) (safe : accepted → ¬SATG) :
    accepted → ¬SATF := by
  intro a f
  exact safe a (forward f)

theorem complete_transport (SATF SATG accepted : Prop)
    (reverse : SATG → SATF) (complete : ¬SATG → accepted) :
    ¬SATF → accepted := by
  intro nf
  exact complete (fun g => nf (reverse g))

#print axioms safe_transport
#print axioms complete_transport
#print axioms lower_population_margin
#print axioms witness_population_margin
#print axioms signature_population_margin
#print axioms mixed_radix_step
end ATGRoot1743
