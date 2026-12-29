import Std
namespace G1916

def trial (j : Nat) : Nat := j-1

theorem strict_pred {j : Nat} (h : 0 < j) : trial j < j := by
  unfold trial
  omega

def repairs : Nat → Nat
| 0 => 0
| j+1 => repairs j + 1

theorem repair_count (j : Nat) : repairs j = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [repairs, ih]

theorem neg_first_count (n : Nat) : 1 + repairs (2^n-1) = 2^n := by
  rw [repair_count]
  have h : 0 < 2^n := by exact Nat.pow_pos (by decide)
  omega

theorem speculative_not_fresh {F : Type} (f : F) (retained speculative : List F)
    (_h : f ∉ retained) (old : f ∈ speculative) : f ∈ speculative ++ retained := by
  exact List.mem_append_left retained old

theorem speculative_pair_not_fresh {F S : Type} (f : F) (s : S)
    (retained speculative : List (F × S)) (_h : (f,s) ∉ retained)
    (old : (f,s) ∈ speculative) : (f,s) ∈ speculative ++ retained := by
  exact List.mem_append_left retained old

#print axioms strict_pred
#print axioms repair_count
#print axioms neg_first_count
#print axioms speculative_not_fresh
#print axioms speculative_pair_not_fresh
end G1916
