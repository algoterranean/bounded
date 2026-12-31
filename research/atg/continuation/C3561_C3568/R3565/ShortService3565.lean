import Std
namespace R3565

theorem exponentBound {a b : Nat} (h : 2^a ≤ 2^b) : a ≤ b := by
  by_cases hn : a ≤ b
  · exact hn
  · have hh : b<a := by omega
    exact False.elim ((Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hh)) h)

/-- At unary test input length 2^r, every physically polynomial-time
    reachable padded service has a base query cap STRICTLY below that
    test length. The padding constant need not be bounded by r. -/
theorem shortServicePower (m pad r c : Nat)
    (hr : c<r)
    (h : 2^((m+pad)*(m+pad)) ≤ (2^r)^c) :
    2^m < 2^r := by
  rw [← Nat.pow_mul] at h
  have hb := exponentBound h
  apply Nat.pow_lt_pow_right (by decide)
  by_cases hn : m<r
  · exact hn
  · have hh : r ≤ m+pad := by omega
    have hm : r*r ≤ (m+pad)*(m+pad) := Nat.mul_le_mul hh hh
    have hz : r*c < r*r := Nat.mul_lt_mul_of_pos_left hr (by omega)
    exact False.elim ((Nat.not_le_of_gt hz) (Nat.le_trans hm hb))

inductive Desc : Nat → Nat → Prop
  | same (n : Nat) : Desc n n
  | step {a b c : Nat} : b<a → Desc b c → Desc a c

/-- All eventual base queries of a strictly physically length-decreasing
    nested service remain under the first charged subquery cap. -/
theorem descendantLe {a b : Nat} (h : Desc a b) : b≤a := by
  induction h with
  | same n => exact Nat.le_refl n
  | step hs _ ih => exact Nat.le_trans ih (Nat.le_of_lt hs)

theorem lowerDescendant {cap child base fresh : Nat}
    (hc : child≤cap) (hf : cap<fresh) (hd : Desc child base) :
    base<fresh := by
  exact Nat.lt_of_le_of_lt (Nat.le_trans (descendantLe hd) hc) hf

#print axioms exponentBound
#print axioms shortServicePower
#print axioms descendantLe
#print axioms lowerDescendant
end R3565
