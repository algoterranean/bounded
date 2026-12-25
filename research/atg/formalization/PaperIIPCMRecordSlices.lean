import PaperIIPCMRecordCodeRow

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace ATG.PaperII.PCMRecordSlices
open PaperI.Native PCMKernelClosure

/-- Native dynamic split uses an actual unary length header and the
existing physical pair projections. If the requested prefix is longer
than the real field, both projections reject to empty. -/
def splitRaw (f g:Word→Word) (w:Word):Word:=
  List.replicate (f w).length true++[false]++g w

theorem splitRaw_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g):WRep (splitRaw f g) := by
  have hLen:=PCMWordCompFull.wordComp (fun X=>List.replicate X.length true) f ProducerBasic.unary_rep hf
  exact ProducerClockFields.append_rep _ _ (ProducerClockFields.append_rep _ _ hLen
    (ProducerBasic.const_rep [false])) hg

theorem raw_split_exact (a:Nat) (w:Word) (h:a≤w.length) :
    List.replicate a true++[false]++w=pairRaw (w.take a) (w.drop a) := by
  unfold pairRaw RawParser.pairEncode
  simp [mark,unmark,List.length_take,Nat.min_eq_left h,List.append_assoc]

def takeBy (f g:Word→Word) (w:Word):Word:=left (splitRaw f g w)
def dropBy (f g:Word→Word) (w:Word):Word:=right (splitRaw f g w)

theorem takeBy_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g):WRep (takeBy f g) :=
  PCMWordCompFull.wordComp left (splitRaw f g) PCMLeft.left_rep (splitRaw_rep _ _ hf hg)

theorem dropBy_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g):WRep (dropBy f g) :=
  PCMWordCompFull.wordComp right (splitRaw f g) PCMRight.right_rep (splitRaw_rep _ _ hf hg)

theorem takeBy_exact (f g:Word→Word) (w:Word) (h:(f w).length≤(g w).length) :
    takeBy f g w=(g w).take (f w).length := by
  rw [takeBy,splitRaw,raw_split_exact _ _ h,left_pair]

theorem dropBy_exact (f g:Word→Word) (w:Word) (h:(f w).length≤(g w).length) :
    dropBy f g w=(g w).drop (f w).length := by
  rw [dropBy,splitRaw,raw_split_exact _ _ h,right_pair]

end ATG.PaperII.PCMRecordSlices

#print axioms ATG.PaperII.PCMRecordSlices.splitRaw_rep
#print axioms ATG.PaperII.PCMRecordSlices.raw_split_exact
#print axioms ATG.PaperII.PCMRecordSlices.takeBy_rep
#print axioms ATG.PaperII.PCMRecordSlices.dropBy_rep
#print axioms ATG.PaperII.PCMRecordSlices.takeBy_exact
#print axioms ATG.PaperII.PCMRecordSlices.dropBy_exact
