import NativeDense
namespace D2594

/-- Exact insert, idempotent on duplicate literal. No carry into an
    already-present bit; the numeric addition is only applied to a zero
    bit. -/
def insert (c j:Nat):Nat:=if c.testBit j then c else c+2^j

theorem insert_or (c j:Nat):insert c j=c ||| 2^j:=by
  induction j generalizing c with
  | zero=>
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero=>
      rw [Nat.testBit_or,Nat.testBit_two_pow]
      unfold insert
      rw [Nat.testBit_zero,Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one c with h|h <;> simp [h,Nat.add_mod]
    | succ k=>
      rw [Nat.testBit_or,Nat.testBit_two_pow]
      simp only [Nat.zero_ne_add_one,decide_false,Bool.or_false]
      by_cases h:c.testBit 0=true
      · simp [insert,h]
      · have hm:c%2=0:=by
          rw [Nat.testBit_zero,decide_eq_true_eq] at h;omega
        rw [insert,if_neg (by simpa using h)]
        rw [Nat.pow_zero,Nat.testBit_succ,Nat.testBit_succ]
        have he:(c+1)/2=c/2:=by omega
        rw [he]
  | succ j ih=>
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or,Nat.testBit_two_pow]
    cases k with
    | zero=>
      simp only [Nat.add_one_ne_zero,decide_false,Bool.or_false]
      by_cases h:c.testBit (j+1)=true
      · simp [insert,h]
      · rw [insert,if_neg (by simpa using h),Nat.testBit_zero,Nat.testBit_zero,
            Nat.pow_succ,Nat.add_mul_mod_self_right]
    | succ k=>
      have he:insert c (j+1)/2=insert (c/2) j:=by
        unfold insert
        rw [Nat.testBit_succ]
        split
        · rfl
        · rw [Nat.pow_succ,Nat.add_mul_div_right _ _ (by decide)]
      rw [Nat.testBit_succ,he,ih,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_succ]
      simp

theorem insert_clause (C:NativeERSound2537.Clause)(p:NativeERSound2537.Lit):
  insert (D2570.clauseMask C) (D2570.index p)=D2570.clauseMask (p::C):=by
  rw [insert_or,D2570.clauseMask,Nat.or_comm]

#print axioms insert_or
#print axioms insert_clause
end D2594
