import Std
namespace ATG.G2596
theorem two_pow_square (m : Nat) (hm : 4≤m) : m*m≤2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hh : m=3
    · subst m; decide
    have h4 : 4≤m := by omega
    have hi:=ih h4
    have hmul : 4*m≤m*m := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left m h4
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ,Nat.mul_succ]
    omega
theorem linear_exceeds_log (k m : Nat) (hm : 4≤m) (hk : k<m) :
    k*m<2^m := by
  have h₁ : k*m<m*m := Nat.mul_lt_mul_of_pos_right hk (by omega)
  exact Nat.lt_of_lt_of_le h₁ (two_pow_square m hm)
def Slow (f : Nat→Nat) : Prop := ∃ c M, ∀ m≥M, f m=c
def Linear (f : Nat→Nat) : Prop := ∃ k M, ∀ m≥M, 2^m≤k*f m
theorem omitted_log (f : Nat→Nat) (h : Slow f ∨ Linear f) :
    ∃ N, ∀ m≥N, f m≠m := by
  rcases h with ⟨c,M,hc⟩|⟨k,M,hk⟩
  · refine ⟨max M (c+1),fun m hm eq => ?_⟩
    have he := hc m (by omega)
    omega
  · refine ⟨max M (max 4 (k+1)),fun m hm eq => ?_⟩
    have he := hk m (by omega)
    rw [eq] at he
    have hl := linear_exceeds_log k m (by omega) (by omega)
    omega
#print axioms two_pow_square
#print axioms linear_exceeds_log
#print axioms omitted_log
end ATG.G2596
