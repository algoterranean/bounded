import PaperIIPCMRankWord
import PaperIIPCMPermitTableFull
import PaperIISourceReducedClosure
set_option maxHeartbeats 300000
namespace ATG.PaperII.SourceNativeTrim
open PaperI.Native PCMKernelClosure PCMRecordSlices PCMRecordHot
open PCMRankWord ATG.CanonicalStrings
noncomputable section
def revWord:=reverseWord
theorem revWord_rep:WRep revWord:=reverseWord_rep PCMPermitTableFull.table
def revIndex (w:Word):Word:=List.replicate ((revWord w).findIdx id) true
theorem revIndex_rep:WRep revIndex:=PCMWordCompFull.wordComp (fun w=>List.replicate (w.findIdx id) true) revWord hotIndex_rep revWord_rep
def trimNative (w:Word):Word:=revWord (dropBy revIndex revWord w)
theorem trimNative_rep:WRep trimNative:=PCMWordCompFull.wordComp revWord (dropBy revIndex revWord) revWord_rep (dropBy_rep _ _ revIndex_rep revWord_rep)
theorem trim_append_false (w:Word):trim (w++[false])=trim w:=by
  induction w with
  | nil=>rfl
  | cons b w ih=>simp only [List.cons_append,trim,ih]
theorem trim_append_true (w:Word):trim (w++[true])=w++[true]:=by
  apply trim_of_canon
  exact Or.inr (by simp)
theorem trim_reverse (w:Word):
    (w.reverse.drop (w.reverse.findIdx id)).reverse=trim w:=by
  induction w using List.reverseRecOn with
  | nil=>rfl
  | append_singleton w b ih=>
    cases b
    · rw [trim_append_false,←ih]
      simp [List.reverse_append,List.findIdx_cons]
    · rw [trim_append_true]
      simp [List.reverse_append,List.findIdx_cons]
theorem trimNative_exact (w:Word):trimNative w=trim w:=by
  unfold trimNative
  rw [dropBy_exact _ _ _ (by simp [revIndex];exact List.findIdx_le_length)]
  simp only [revWord,reverseWord_exact,revIndex,List.length_replicate]
  exact trim_reverse w
#print axioms trimNative_rep
#print axioms trimNative_exact
end
end ATG.PaperII.SourceNativeTrim
