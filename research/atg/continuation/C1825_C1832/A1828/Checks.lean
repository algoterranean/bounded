import Std

namespace A1828

def weight (cap width rank : Nat) := width * (cap + 1) + rank

theorem strict_width (cap width width' rank rank' : Nat)
    (hr : rank ≤ cap) (hr' : rank' ≤ cap) (hw : width' < width) :
    weight cap width' rank' < weight cap width rank := by
  unfold weight
  have h := Nat.mul_le_mul_right (cap + 1) hw
  simp only [Nat.succ_mul] at h
  omega

theorem same_width_decrease (cap width rank rank' : Nat)
    (h : rank' < rank) :
    weight cap width rank' < weight cap width rank := by
  unfold weight
  omega

theorem reflection_decrease (cap width bound width' rank rank' : Nat)
    (hr : rank ≤ cap) (hr' : rank' ≤ cap)
    (hb : bound < width) (hw : width' ≤ bound) :
    weight cap width' rank' < weight cap width rank := by
  apply strict_width <;> omega

theorem chain_budget (xs : List Nat)
    (h : xs.Pairwise (· > ·)) : xs.length ≤ (xs.headD 0) + 1 := by
  induction xs with
  | nil => simp
  | cons x ys ih =>
    cases ys with
    | nil => simp
    | cons y zs =>
      simp only [List.pairwise_cons] at h
      have hy : x > y := h.1 y (by simp)
      have hi := ih (List.pairwise_cons.mpr h.2)
      simp only [List.headD_cons, List.length_cons] at hi ⊢
      omega

#print axioms strict_width
#print axioms reflection_decrease
#print axioms chain_budget
end A1828
