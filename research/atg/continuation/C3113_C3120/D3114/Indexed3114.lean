import Std
namespace ATG.Indexed3114
def rawLen (k : Nat) := 27+12*k*k+156*k
def gateTime (k : Nat) := 36+17*k*k+200*k
def prepTime (k : Nat) := 99+17*k*k+201*k

theorem raw_step (k : Nat) :
    rawLen (k+1) = rawLen k + (24*(k+2)+120) := by
  unfold rawLen
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem gate_step (k : Nat) :
    gateTime (k+1) = gateTime k + (34*(k+2)+149) := by
  unfold gateTime
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem prep_final (k : Nat) :
    prepTime k = gateTime k+63+k := by
  unfold prepTime gateTime
  omega

theorem gate_row_time (z : Nat) :
    4*(8*z+36)+(2*z+5)=34*z+149 := by omega

theorem raw_row_len (z : Nat) :
    4*(6*z+30)=24*z+120 := by omega

-- The skipped run consists of 3 steps per real unary stroke,
-- crossing exactly one native counter cell.
theorem jump_budget (rem left : Nat) :
    3*min (rem/3) left ≤ rem := by
  have h : min (rem/3) left ≤ rem/3 := Nat.min_le_left _ _
  omega

-- Truth-table bit accepts both raw polarities with identical
-- physical transition values; this local invariance kernel is
-- independent of the actual table content.
def polarityStep (s a : Nat) : Option Nat :=
  if a=1 ∨ a=2 then some s else none
theorem ignored_polarity (s : Nat) :
    polarityStep s 1=polarityStep s 2 := by simp [polarityStep]

theorem terminal_heads (k : Nat) :
    (28+1,k+3+1) = (29,k+4) := by rfl

#print axioms raw_step
#print axioms gate_step
#print axioms prep_final
#print axioms gate_row_time
#print axioms raw_row_len
#print axioms jump_budget
#print axioms ignored_polarity
#print axioms terminal_heads
end ATG.Indexed3114
