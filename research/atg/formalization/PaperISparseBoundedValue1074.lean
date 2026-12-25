import PaperISparseFront1073
import PaperIISourceNativeBounded

namespace PaperI.SparseBoundedValue1074
open PaperI.Native
open ATG.PaperII PCMKernelClosure PCMWordCompFull PCMRecordFields
open ControllerWordOps SourceNativeBounded
open CanonicalClockNative (U)
open ATG.GrammarVPVSchemes
noncomputable section
set_option maxHeartbeats 1000000

/-- The padding primitive always preserves its actual value, even when
the requested width is smaller than the shortest encoding. -/
theorem padded_value (u v:Word):beValue (PCMRankWord.padded (pairRaw u v))=u.length:=by
  unfold PCMRankWord.padded
  rw [left_pair,right_pair,PCMRankWord.beValue_append,PCMRankWord.beValue_zeros,PCMRankWord.digits_value]
  simp

def valueMatch : Word→Bool := eq (binary left right) right
theorem valueMatch_rep:BRep valueMatch:=eq_rep _ _
  (binary_rep _ _ PCMLeft.left_rep PCMRight.right_rep) PCMRight.right_rep

theorem valueMatch_exact (i:Nat)(v:Word):
    valueMatch (pairRaw (U i) v)=true↔i=beValue v:=by
  unfold valueMatch eq
  rw [PCMRecordHeadStep.eqW_exact, binary,left_pair,right_pair]
  constructor
  · intro h
    have h':=congrArg beValue h
    rw [padded_value] at h'
    simpa [U] using h'
  · intro h
    have hb:(U i).length<2^v.length:=by simpa [U,h] using beValue_bound v
    obtain ⟨hl,hv⟩:=PCMRankWord.padded_exact_value (U i) v hb
    exact PCMRankWord.value_injective_equal_width _ _ hl (by simpa [U,h] using hv)

def boundedValue (bound digits:WF):WF:=boundedLeast valueMatch bound digits
theorem boundedValue_rep (bound digits:WF)(hb:WRep bound)(hd:WRep digits):
    WRep (boundedValue bound digits):=boundedLeast_rep _ _ _ valueMatch_rep hb hd

theorem boundedValue_exact (bound digits:WF)(w:Word)(h:beValue (digits w)<(bound w).length):
    boundedValue bound digits w=U (beValue (digits w)):=by
  rw [boundedValue,boundedLeast_exact]
  have he:(fun i=>valueMatch (pairRaw (List.replicate i true) (digits w))=true)=(fun i=>i=beValue (digits w)):=by
    funext i
    exact propext (valueMatch_exact i _)
  rw [he]
  have hh:=least_spec (bound w).length (fun i=>i=beValue (digits w)) (beValue (digits w))
  have hle:least (bound w).length (fun i=>i=beValue (digits w))≤beValue (digits w):=by
    by_contra hn
    exact hh.2.2 (by omega) rfl
  have he':least (bound w).length (fun i=>i=beValue (digits w))=beValue (digits w):=
    hh.2.1 (lt_of_le_of_lt hle h)
  rw [he']
  rfl

#print axioms padded_value
#print axioms valueMatch_rep
#print axioms valueMatch_exact
#print axioms boundedValue_rep
#print axioms boundedValue_exact
end
end PaperI.SparseBoundedValue1074
