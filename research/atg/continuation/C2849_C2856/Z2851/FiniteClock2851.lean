import Std
namespace Z2851
theorem le_two_pow (n:Nat):n≤2^n:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    rw [Nat.pow_succ]
    have h:0<2^n:=Nat.pow_pos (by decide)
    omega

theorem member_le_sum (xs:List Nat)(x:Nat)(hx:x∈xs):x≤xs.sum:=by
  induction xs with
  | nil=>simp at hx
  | cons a as ih=>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with h|h
    · omega
    · have :=ih h
      omega

-- A finite roster of actual execution times can all be covered by an
-- exterior clock exponent, without changing machine or input encoding.
theorem finite_clock (sizes times:List Nat) (h:sizes.length=times.length):
    ∃D,∀d≥D,∀i:Fin times.length,
      times[i]≤(sizes[i.val]'(by omega)+2)^d:=by
  refine ⟨times.sum,?_⟩
  intro d hd i
  have hm:times[i]∈times:=List.getElem_mem i.isLt
  have hmax:=member_le_sum times times[i] hm
  have hpow:times[i]≤2^d:=
    Nat.le_trans hmax (Nat.le_trans (le_two_pow times.sum) (Nat.pow_le_pow_right (by decide) hd))
  exact Nat.le_trans hpow (Nat.pow_le_pow_left (by omega) d)
#print axioms le_two_pow
#print axioms finite_clock
end Z2851
