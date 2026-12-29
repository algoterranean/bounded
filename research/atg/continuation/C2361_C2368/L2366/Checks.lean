import Std
namespace L2366
theorem rare_subsupport (hits image seeds : Nat)
    (h : hits ≤ image) (hi : image ≤ seeds) : hits ≤ seeds := Nat.le_trans h hi
theorem rare_threshold (hits seeds threshold : Nat)
    (h : hits ≤ seeds) (ht : seeds < threshold) : hits < threshold :=
  Nat.lt_of_le_of_lt h ht
theorem diagonal_exceeds (B tail : Nat) (h : B+1 ≤ tail) :
    B < tail := Nat.lt_of_lt_of_le (Nat.lt_succ_self B) h
theorem false_first_nonempty (S A : Nat → Prop) (n : Nat)
    (hs : S n) (ha : A n) : ∃ x, S x ∧ A x := ⟨n,hs,ha⟩
theorem paid_horizon (heavy : Nat → Prop) (N : Nat)
    (noHeavy : ∀ n, N ≤ n → ¬ heavy n) (n : Nat) (h : heavy n) :
    n < N := Nat.lt_of_not_ge (fun hn => noHeavy n hn h)
theorem transfer_count (Heavy Hits : Nat) (h : Heavy ≤ Hits) (B : Nat)
    (hb : Hits ≤ B) : Heavy ≤ B := Nat.le_trans h hb
#print axioms rare_subsupport
#print axioms rare_threshold
#print axioms diagonal_exceeds
#print axioms false_first_nonempty
#print axioms paid_horizon
#print axioms transfer_count
end L2366
