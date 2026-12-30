import Std

theorem stateBudget (S L H M : Nat)
    (hM : M ≤ L*H) (hS : 2+L*H ≤ S) : 2+M ≤ S := by omega

theorem pathBound (r L H K S : Nat)
    (hH : H ≤ r*K) (hS : 2+L*(r*K) ≤ S) : 2+L*H ≤ S :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left L hH) 2) hS

theorem replicatedBudget (M S N : Nat) (h : M ≤ S) : M^N ≤ S^N :=
  Nat.pow_le_pow_left h N

#print axioms stateBudget
#print axioms replicatedBudget
