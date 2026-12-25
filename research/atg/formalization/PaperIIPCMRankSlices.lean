import PaperIIPCMTracePackedSlices
import PaperIIPCMParamTable
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMRankSlices
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack
open PCMRecordSlices PCMTraceDims PCMCodecTotal

/-- Extract the literal ith static binary rank row from the actual
flat rank prefix by unary dimension product, not a trusted row list. -/
def rankOffset (w:Word):Word:=mulWord widthWord (nth 4) w
theorem rankOffset_rep:WRep rankOffset:=mulWord_rep _ _ widthWord_rep (nth_rep 4)
def rankSlice (w:Word):Word:=takeBy widthWord (dropBy rankOffset rankRaw) w
theorem rankSlice_rep:WRep rankSlice:=
  takeBy_rep _ _ widthWord_rep (dropBy_rep _ _ rankOffset_rep rankRaw_rep)

theorem rankSlice_exact (k:Kind) (q:Nat) (F:Word) (T i:Nat) (w:Word)
    (R:List Word) (Z:List WireRow) (h:unpackTrace k q F.length T w=some (R,Z)) (hi:i<q+2):
    rankSlice (data q F T w i)=R.getD i []:=by
  let x:=data q F T w i
  obtain ⟨hg,he⟩:=unpackTrace_exact.mp h
  have hR:(listCodec (bitsCodec (width q)) (q+2)).good R:=hg.1
  obtain ⟨hlen,hrows⟩:=(listCodec_good _ _ _).mp hR
  have h0:nth 0 x=List.replicate q true:=nth_encode _ _ (by simp)
  have h4:nth 4 x=List.replicate i true:=nth_encode _ _ (by simp)
  have hw:(widthWord x).length=width q:=by simpa [widthWord,h0] using ordinal_width q
  have ho:(rankOffset x).length=i*width q:=by
    rw [rankOffset,mulWord_len,hw,h4,List.length_replicate,Nat.mul_comm]
  have hr:rankRaw x=R.flatten:=by
    change rankRaw (data q F T w i)=R.flatten
    rw [he]
    exact rank_raw_exact k q F T i R Z hg
  have hflat:R.flatten=(listCodec (bitsCodec (width q)) (q+2)).encode R:=by
    rw [list_concat _ _ _ hlen];simp [bitsCodec]
  have hlen':(rankRaw x).length=(q+2)*width q:=by
    rw [hr,hflat,(listCodec (bitsCodec (width q)) (q+2)).encode_size R hR,listCodec_size];rfl
  have hO:(rankOffset x).length≤(rankRaw x).length:=by
    rw [ho,hlen']
    exact Nat.mul_le_mul_right _ (by omega)
  have hL:(widthWord x).length≤(dropBy rankOffset rankRaw x).length:=by
    rw [dropBy_exact _ _ _ hO,List.length_drop,ho,hw,hlen']
    have hm: (i+1)*width q≤(q+2)*width q:=Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega
  change rankSlice x=_
  rw [rankSlice,takeBy_exact _ _ _ hL,dropBy_exact _ _ _ hO,ho,hw,hr,hflat]
  change (((listCodec (bitsCodec (width q)) (q+2)).encode R).drop (i*(bitsCodec (width q)).size)).take (bitsCodec (width q)).size=_
  rw [list_slice _ _ _ hR i hi]
  simp [bitsCodec,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega:i<R.length)]

/-- Parameterized real supplied rank table. Input context consists of
the unchanged actual encoded trace data, while second field is dynamic
unary rank index. -/
def replaceIndex (w:Word):Word:=PCMRecordCompose.packFields
  [fun w=>nth 0 (left w),fun w=>nth 1 (left w),fun w=>nth 2 (left w),fun w=>nth 3 (left w),right] w
theorem replaceIndex_rep:WRep replaceIndex:=by
  apply PCMRecordCompose.packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact PCMWordCompFull.wordComp (nth 0) left (nth_rep 0) PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp (nth 1) left (nth_rep 1) PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp (nth 2) left (nth_rep 2) PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp (nth 3) left (nth_rep 3) PCMLeft.left_rep
  · exact PCMRight.right_rep

theorem replaceIndex_exact (q:Nat) (F:Word) (T:Nat) (w:Word) (j i:Nat):
    replaceIndex (pairRaw (data q F T w j) (List.replicate i true))=data q F T w i:=by
  let x:=data q F T w j
  have h0:nth 0 x=List.replicate q true:=nth_encode _ _ (by simp)
  have h1:nth 1 x=F:=nth_encode _ _ (by simp)
  have h2:nth 2 x=List.replicate T true:=nth_encode _ _ (by simp)
  have h3:nth 3 x=w:=nth_encode _ _ (by simp)
  change replaceIndex (pairRaw x (List.replicate i true))=_
  simp [replaceIndex,PCMRecordCompose.packFields,left_pair,right_pair,h0,h1,h2,h3,data]

def indexedRank (w:Word):Word:=rankSlice (replaceIndex w)
theorem indexedRank_rep:WRep indexedRank:=
  PCMWordCompFull.wordComp rankSlice replaceIndex rankSlice_rep replaceIndex_rep

def lastRank (w:Word):Word:=nth 0 w++[true]
theorem lastRank_rep:WRep lastRank:=
  ProducerClockFields.append_rep _ _ (nth_rep 0) (ProducerBasic.const_rep [true])
def suppliedRanks (w:Word):Word:=PCMParamFinishCore.paramTable indexedRank (pairRaw w (lastRank w))
theorem suppliedRanks_rep:WRep suppliedRanks:=
  PCMWordCompFull.wordComp (PCMParamFinishCore.paramTable indexedRank) (fun w=>pairRaw w (lastRank w)) (PCMParamTable.table indexedRank indexedRank_rep)
    (PCMPairFull.pair id lastRank PCMIdentity.identity_rep lastRank_rep)

theorem suppliedRanks_exact (k:Kind) (q:Nat) (F:Word) (T j:Nat) (w:Word)
    (R:List Word) (Z:List WireRow) (h:unpackTrace k q F.length T w=some (R,Z)):
    suppliedRanks (data q F T w j)=encode R:=by
  let x:=data q F T w j
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp h
  have hR:(listCodec (bitsCodec (width q)) (q+2)).good R:=hg.1
  have hlen:R.length=q+2:=((listCodec_good _ _ _).mp hR).1
  have h0:nth 0 x=List.replicate q true:=nth_encode _ _ (by simp)
  have hl:(lastRank x).length=q+1:=by simp [lastRank,h0]
  change suppliedRanks x=_
  unfold suppliedRanks PCMParamFinishCore.paramTable
  rw [left_pair,right_pair,hl]
  congr 1
  have H:((List.range (q+1+1)).map fun i=>indexedRank (pairRaw x (PCMTablesUnaryGrow.unary i)))=
      ((List.range (q+2)).map fun i=>R.getD i []) :=by
    apply List.map_congr_left
    intro i hi
    have hi':i<q+2:=List.mem_range.mp hi
    rw [indexedRank,PCMTablesUnaryGrow.unary,replaceIndex_exact]
    exact rankSlice_exact k q F T i w R Z h hi'
  rw [H]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hi'
    rw [List.getElem_map,List.getElem_range]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']

#print axioms rankSlice_rep
#print axioms rankSlice_exact
#print axioms replaceIndex_rep
#print axioms replaceIndex_exact
#print axioms indexedRank_rep
#print axioms suppliedRanks_rep
#print axioms suppliedRanks_exact
end ATG.PaperII.PCMRankSlices
