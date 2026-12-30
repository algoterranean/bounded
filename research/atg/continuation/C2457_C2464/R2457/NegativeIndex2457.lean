import FixedPack2457
namespace ATG.PaperII.FixedPack2457
open BatchModel (Raw rawIndex)
open PCMKernelClosure
open PCMRecordHeadStep (eqW eqW_rep)
open PCMIndexFull (lookup lookup_rep lookup_encoded)
open SourceNativeBounded (boundedLeast boundedLeast_rep boundedMask_exact)
noncomputable section
set_option maxHeartbeats 700000

def negativeIndexCap (w:Raw):Raw:=PCMListCountFull.listLength (left w)
theorem negativeIndexCap_rep:WRep negativeIndexCap:=
  PCMWordCompFull.wordComp PCMListCountFull.listLength left PCMListCountFull.count_rep PCMLeft.left_rep

def negativeIndexTest (w:Raw):Bool:=
  eqW (fun w=>lookup (pairRaw (left w) (left (right w)))) (fun w=>right (right w)) w

theorem negativeIndexTest_rep:BRep negativeIndexTest:=
  eqW_rep _ _ addressedRow_rep
    (PCMWordCompFull.wordComp right right PCMRight.right_rep PCMRight.right_rep)

def negativeIndex (w:Raw):Raw:=boundedLeast negativeIndexTest negativeIndexCap id w
theorem negativeIndex_rep:WRep negativeIndex:=
  boundedLeast_rep _ _ _ negativeIndexTest_rep negativeIndexCap_rep PCMIdentity.identity_rep

theorem rawIndex_findIdx (L:List Raw)(F:Raw):rawIndex L F=L.findIdx (fun x=>x==F):=by
  induction L with
  | nil=>rfl
  | cons G L ih=>
    by_cases h:F=G
    · subst G
      simp [rawIndex,List.findIdx_cons]
    · have h':G≠F:=Ne.symm h
      have he:(G==F)=false:=beq_eq_false_iff_ne.mpr h'
      simp [rawIndex,List.findIdx_cons,h,he,ih,Nat.add_comm]

theorem negativeIndexTest_exact (L:List Raw)(F:Raw)(i:Nat)(hi:i<L.length):
    negativeIndexTest (pairRaw (List.replicate i true) (pairRaw (ConePack.encode L) F))=(L[i]==F):=by
  unfold negativeIndexTest eqW eqPair
  simp only [left_pair,right_pair,lookup_encoded,List.length_replicate,List.getElem?_eq_getElem hi,Option.getD_some]

theorem negativeIndex_exact (L:List Raw)(F:Raw):
    negativeIndex (pairRaw (ConePack.encode L) F)=List.replicate (rawIndex L F) true:=by
  have hc:(negativeIndexCap (pairRaw (ConePack.encode L) F)).length=L.length:=by
    simp [negativeIndexCap,PCMListCountFull.listLength,left_pair,ConePack.decode_complete]
  unfold negativeIndex SourceNativeBounded.boundedLeast
  rw [boundedMask_exact,hc,rawIndex_findIdx]
  have hmap : (List.range L.length).map
      (fun i=>negativeIndexTest (pairRaw (List.replicate i true) (id (pairRaw (ConePack.encode L) F)))) =
      L.map (fun x=>x==F) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range,id_eq]
      exact negativeIndexTest_exact _ _ _ (by simpa using hi)
  rw [hmap]
  simp
#print axioms negativeIndex_rep
#print axioms negativeIndex_exact
end
end ATG.PaperII.FixedPack2457
