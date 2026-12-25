import PaperIPumpingRebase1075

/-! Exact mixed-endpoint order and partition for copied context nodes
straddling the hole. A left child wholly before the hole uses the
left shift at its shared boundary; a right child wholly after it
uses the right shift. Nonnegative represented remainder shifts
preserve all strict spans. -/
namespace ATG.PaperIPumpingShiftOrder1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIPumpingContextShift1075
set_option maxHeartbeats 1000000
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem same_shift_strict (a b d:M.Num)(h:strict M a b):
    strict M (M.add a d) (M.add b d):=by
  rw [add_comm A HV ss a d,add_comm A HV ss b d]
  exact add_strict_left A HV ss a b d h

theorem shifted_strict (a b d e:M.Num)(h:strict M a b)(he:M.le d e):
    strict M (M.add a d) (M.add b e):=
  strict_le_trans A HV ss _ _ _ (same_shift_strict A HV ss _ _ _ h)
    (add_le_add_left A HV ss _ _ _ he)

theorem flank_shift_mono (v y j r:M.Num):
    M.le (M.mul j v) (shiftRight M v y j r):=A.B8 _ _

/-- Both choices of a mixed child split preserve strict left and right
spans and the exact common split point, using the same boundary shift
for both children. -/
theorem context_split_left (i s k v y j r:M.Num)
    (his:strict M i s)(hsk:strict M s k):
    strict M (M.add i (M.mul j v)) (M.add s (M.mul j v)) ∧
    strict M (M.add s (M.mul j v)) (M.add k (shiftRight M v y j r)):=by
  exact ⟨same_shift_strict A HV ss _ _ _ his,
    shifted_strict A HV ss _ _ _ _ hsk (flank_shift_mono A HV ss _ _ _ _)⟩

theorem context_split_right (i s k v y j r:M.Num)
    (his:strict M i s)(hsk:strict M s k):
    strict M (M.add i (M.mul j v)) (M.add s (shiftRight M v y j r)) ∧
    strict M (M.add s (shiftRight M v y j r)) (M.add k (shiftRight M v y j r)):=by
  exact ⟨shifted_strict A HV ss _ _ _ _ his (flank_shift_mono A HV ss _ _ _ _),
    same_shift_strict A HV ss _ _ _ hsk⟩

theorem parent_span_contains_shifted (i s k v y j r:M.Num)
    (his:M.le i s)(hsk:M.le s k):
    M.le (M.add i (M.mul j v)) (M.add s (M.mul j v)) ∧
    M.le (M.add s (M.mul j v)) (M.add s (shiftRight M v y j r)) ∧
    M.le (M.add s (shiftRight M v y j r)) (M.add k (shiftRight M v y j r)):=by
  exact ⟨add_le_add_right A HV ss _ _ _ his,
    add_le_add_left A HV ss _ _ _ (flank_shift_mono A HV ss _ _ _ _),
    add_le_add_right A HV ss _ _ _ hsk⟩

#print axioms shifted_strict
#print axioms flank_shift_mono
#print axioms context_split_left
#print axioms context_split_right
#print axioms parent_span_contains_shifted
end ATG.PaperIPumpingShiftOrder1075
