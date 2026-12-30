import Std
namespace BadRectangle3003

-- Counts on equally weighted sample/coin rows. The two valid attack
-- branches partition the accepted outcomes in the bad rectangle.
theorem rectangle_count (rect left right bad cap : Nat)
    (partition : rect ≤ left + right + bad)
    (hl : left ≤ cap) (hr : right ≤ cap) :
    rect ≤ 2*cap + bad := by omega

-- The square mass cannot be larger than the class-error cap plus
-- both conditional attack budgets. All terms are integer-scaled.
theorem rectangle_budget (b t err left right : Nat)
    (part : b*b ≤ left + right + err)
    (hl : left ≤ t*b) (hr : right ≤ t*b) :
    b*b ≤ 2*(t*b) + err := rectangle_count _ _ _ _ _ part hl hr

theorem square_escape (b t s err : Nat)
    (h : b*b ≤ 2*(t*b)+err) (he : err ≤ s*s) :
    b ≤ 2*t+s := by
  by_cases hb : b ≤ 2*t+s
  · exact hb
  · have hs : s < b := by omega
    have hsum : 2*t + (s+1) ≤ b := by omega
    have hmul := Nat.mul_le_mul_right b hsum
    have hlt : s*s < (s+1)*b := by
      have h₁ : s*s ≤ s*b := Nat.mul_le_mul_left s (Nat.le_of_lt hs)
      have h₂ : 0 < b := by omega
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [Nat.add_mul, Nat.mul_assoc] at hmul
    omega

#print axioms rectangle_count
#print axioms rectangle_budget
#print axioms square_escape
end BadRectangle3003
