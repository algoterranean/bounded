import ConcreteSearch2449
import PaperIIPCMRecordCompose
import PaperIIPCMConditionalWord
import PaperIISourceNativeBounded
import PaperIIPCMRunSearchFull

namespace ATG.PaperII.FixedPack2457
open BatchRuntime2443 (produced concretePack nativeChecker sourceSeed packEncode packDecode_sound rowEncode)
open BatchPhysical2451 (guardStage)
open BatchModel (Raw Pack Row)
open PaperI.Native (mark)
open PCMKernelClosure
open PCMRecordFields (nth nth_rep nth_encode)
open PCMRecordHeadStep (eqW eqW_rep)
open PCMRecordLocal (eqConst eqConst_rep)
open PCMIndexFull (lookup lookup_rep lookup_encoded)
open SourceNativeBounded (boundedLeast boundedLeast_rep boundedMask_exact)
open PCMEnum (routineAt Routine)
open PCMClocked (searchValue)
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def source (j:Nat)(w:Raw):Raw := searchRaw (routineAt j) (left w)
theorem source_rep (j:Nat):WRep (source j) :=
  PCMWordCompFull.wordComp (searchRaw (routineAt j)) left (PCMRunSearchFull.runSearch _) PCMLeft.left_rep

def body (j:Nat)(w:Raw):Raw:=nth 0 (source j w)
def receipt (j:Nat)(w:Raw):Raw:=nth 1 (source j w)
theorem body_rep (j:Nat):WRep (body j):=
  PCMWordCompFull.wordComp (nth 0) (source j) (nth_rep _) (source_rep j)
theorem receipt_rep (j:Nat):WRep (receipt j):=
  PCMWordCompFull.wordComp (nth 1) (source j) (nth_rep _) (source_rep j)

def input (m:Nat)(F:Raw):Raw:=pairRaw (List.replicate m true) F

theorem source_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p):
    source j (input m F)=packEncode p:=by
  unfold source input searchRaw
  rw [left_pair]
  exact (packDecode_sound _ _ hp).symm

theorem body_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p):
    body j (input m F)=ConePack.encode (p.rows.map rowEncode):=by
  rw [body,source_exact _ _ _ _ hp,packEncode,nth_encode]
  · rfl
  · simp

theorem receipt_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p):
    receipt j (input m F)=p.receipt:=by
  rw [receipt,source_exact _ _ _ _ hp,packEncode,nth_encode]
  · rfl
  · simp

def ctx (j:Nat)(w:Raw):Raw:=pairRaw (body j w) (right w)
theorem ctx_rep (j:Nat):WRep (ctx j):= PCMPairFull.pair _ _ (body_rep j) PCMRight.right_rep

def addressedRow (w:Raw):Raw:=lookup (pairRaw (left w) (left (right w)))
theorem addressedRow_rep:WRep addressedRow:=
  PCMWordCompFull.wordComp lookup (fun w=>pairRaw (left w) (left (right w))) lookup_rep
    (PCMPairFull.pair _ _ PCMLeft.left_rep
      (PCMWordCompFull.wordComp left right PCMLeft.left_rep PCMRight.right_rep))

def rawAt (w:Raw):Raw:=nth 0 (addressedRow w)
def bitAt (w:Raw):Raw:=nth 1 (addressedRow w)
def witnessAt (w:Raw):Raw:=nth 2 (addressedRow w)
theorem rawAt_rep:WRep rawAt:=PCMWordCompFull.wordComp (nth 0) addressedRow (nth_rep _) addressedRow_rep
theorem bitAt_rep:WRep bitAt:=PCMWordCompFull.wordComp (nth 1) addressedRow (nth_rep _) addressedRow_rep
theorem witnessAt_rep:WRep witnessAt:=PCMWordCompFull.wordComp (nth 2) addressedRow (nth_rep _) addressedRow_rep

def test (w:Raw):Bool:=eqW rawAt (fun w=>right (right w)) w
theorem test_rep:BRep test:=eqW_rep _ _ rawAt_rep
  (PCMWordCompFull.wordComp right right PCMRight.right_rep PCMRight.right_rep)

def cap (j:Nat)(w:Raw):Raw:=PCMListCountFull.listLength (body j w)
theorem cap_rep (j:Nat):WRep (cap j):=PCMWordCompFull.wordComp PCMListCountFull.listLength (body j) PCMListCountFull.count_rep (body_rep j)

def firstIdx (j:Nat)(w:Raw):Raw:=boundedLeast test (cap j) (ctx j) w
theorem firstIdx_rep (j:Nat):WRep (firstIdx j):=boundedLeast_rep _ _ _ test_rep (cap_rep j) (ctx_rep j)

def selected (j:Nat)(w:Raw):Raw:=addressedRow (pairRaw (firstIdx j w) (ctx j w))
theorem selected_rep (j:Nat):WRep (selected j):=
  PCMWordCompFull.wordComp addressedRow (fun w=>pairRaw (firstIdx j w) (ctx j w)) addressedRow_rep
    (PCMPairFull.pair _ _ (firstIdx_rep j) (ctx_rep j))

def selectedWitness (j:Nat)(w:Raw):Raw:=nth 2 (selected j w)
theorem selectedWitness_rep (j:Nat):WRep (selectedWitness j):=
  PCMWordCompFull.wordComp (nth 2) (selected j) (nth_rep _) (selected_rep j)

def selectedBit (j:Nat)(w:Raw):Raw:=nth 1 (selected j w)
theorem selectedBit_rep (j:Nat):WRep (selectedBit j):=
  PCMWordCompFull.wordComp (nth 1) (selected j) (nth_rep _) (selected_rep j)

theorem ctx_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p):
    ctx j (input m F)=pairRaw (ConePack.encode (p.rows.map rowEncode)) F:=by
  rw [ctx,body_exact _ _ _ _ hp]
  simp [input,right_pair]

theorem addressed_exact (F:Raw)(p:Pack)(i:Nat)(hi:i<p.rows.length):
    addressedRow (pairRaw (List.replicate i true) (pairRaw (ConePack.encode (p.rows.map rowEncode)) F))=
      rowEncode p.rows[i]:=by
  rw [addressedRow,left_pair,right_pair,left_pair,lookup_encoded]
  simp [hi]

theorem test_exact (F:Raw)(p:Pack)(i:Nat)(hi:i<p.rows.length):
    test (pairRaw (List.replicate i true) (pairRaw (ConePack.encode (p.rows.map rowEncode)) F))=
      (p.rows[i].raw==F):=by
  unfold test eqW eqPair rawAt
  rw [addressed_exact _ _ _ hi]
  simp [rowEncode,nth_encode,left_pair,right_pair]

theorem cap_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p):
    (cap j (input m F)).length=p.rows.length:=by
  rw [cap,body_exact _ _ _ _ hp]
  simp [PCMListCountFull.listLength,ConePack.decode_complete]

theorem firstIdx_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p):
    (firstIdx j (input m F)).length=p.rows.findIdx (fun row=>row.raw==F):=by
  unfold firstIdx SourceNativeBounded.boundedLeast
  rw [List.length_replicate,boundedMask_exact,cap_exact _ _ _ _ hp,ctx_exact _ _ _ _ hp]
  have he : (List.range p.rows.length).map (fun i=>test (pairRaw (List.replicate i true)
      (pairRaw (ConePack.encode (p.rows.map rowEncode)) F))) =
      p.rows.map (fun row=>row.raw==F) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range]
      exact test_exact _ _ _ (by simpa using hi)
  rw [he]; simp

theorem selected_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p)
    (row:Row)(hr:p.rows.find? (fun r=>r.raw==F)=some row):
    selected j (input m F)=rowEncode row:=by
  let k:=p.rows.findIdx (fun row=>row.raw==F)
  have ht : (fun r:Row=>r.raw==F) row = true := List.find?_some (p:=fun r:Row=>r.raw==F) hr
  have hk:k<p.rows.length:=List.findIdx_lt_length.mpr ⟨row,List.mem_of_find?_eq_some hr,ht⟩
  have he:p.rows[k]=row:=by
    have H:=List.find?_eq_some_iff_getElem.mp hr
    obtain ⟨hyes0,i,hi,hir,hprev⟩:=H
    have hki:k=i:=by
      apply Nat.le_antisymm
      · by_contra h
        have hh:i<k:=by omega
        have hnot:=List.not_of_lt_findIdx (p:=fun r=>r.raw==F) (xs:=p.rows) hh
        have hyes: (p.rows[i].raw==F)=true:=by rw [hir];exact ht
        simp_all
      · by_contra h
        have hh : k < i := by omega
        have hno:=hprev k hh
        have hyes:=List.findIdx_getElem (p:=fun r:Row=>r.raw==F) (xs:=p.rows) (w:=hk)
        change (p.rows[k].raw==F)=true at hyes
        rw [hyes] at hno
        contradiction
    simpa [hki] using hir
  unfold selected addressedRow
  rw [left_pair,right_pair,ctx_exact _ _ _ _ hp,left_pair,lookup_encoded,firstIdx_exact _ _ _ _ hp]
  rw [List.getElem?_map,List.getElem?_eq_getElem hk]
  simp [he]

theorem selected_stage_fields (r:Routine)(m i j:Nat)(F:Raw)(row:Row)
    (hs:guardStage r m F (i,j)=some row):
    selectedWitness j (input m (mark F))=row.witness ∧
    selectedBit j (input m (mark F))=[row.bit] ∧
    receipt j (input m (mark F))=(concretePack j m).receipt:=by
  unfold guardStage at hs
  cases hp:produced j m with
  | none=>simp [hp] at hs
  | some p=>
    simp only [hp] at hs
    unfold BatchModel.acceptedMatch at hs
    split at hs
    · rw [selectedWitness,selectedBit,selected_exact _ _ _ _ hp _ hs,receipt_exact _ _ _ _ hp,concretePack,hp]
      simp [rowEncode,nth_encode]
    · contradiction

#print axioms source_rep
#print axioms receipt_rep
#print axioms receipt_exact
#print axioms selectedWitness_rep
#print axioms selectedBit_rep
#print axioms firstIdx_exact
#print axioms selected_exact
#print axioms selected_stage_fields
end ATG.PaperII.FixedPack2457
