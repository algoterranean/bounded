import PaperIIPCMPermitTableFull
import PaperIISourceReducedClosure
set_option maxHeartbeats 200000
namespace ATG.PaperII.SourceNativeBounded
open PaperI.Native PCMKernelClosure PCMRecordSlices PCMRecordLocal PCMRecordLengthOrder
open PCMPermitTableAlgebra
open ATG.GrammarVPVSchemes ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section

def bitAt (w:Word):Bool := eqConst [true] (takeBy (fun _=>[true]) (dropBy left right) w)
theorem bitAt_rep:BRep bitAt :=
  PCMBooleanComp.boolComp (eqConst [true]) (takeBy (fun _=>[true]) (dropBy left right)) (eqConst_rep [true])
    (takeBy_rep _ _ (ProducerBasic.const_rep [true]) (dropBy_rep _ _ PCMLeft.left_rep PCMRight.right_rep))
theorem bitAt_exact (i:Nat) (w:Word):bitAt (pairRaw (List.replicate i true) w)=w[i]?.getD false :=by
  let x:=pairRaw (List.replicate i true) w
  have hl:(left x).length=i:=by simp [x,left_pair]
  have hr:right x=w:=by simp [x,right_pair]
  have hd:dropBy left right x=w.drop i:=by
    unfold dropBy splitRaw
    rw [PCMRight.right_semantics,(RawParser.readUnaryHeader_iff _ _ _).mpr rfl,hl,hr]
    by_cases h:i≤w.length
    · simp [h]
    · have he : w.length ≤ i := by omega
      simp [h,List.drop_eq_nil_of_le he]
  change bitAt x=_
  unfold bitAt
  rw [takeBy_total,hd]
  by_cases hi:i<w.length
  · have h:1≤(w.drop i).length:=by simp [List.length_drop];omega
    have hh : 1 ≤ w.length-i := by omega
    simp [hh,List.take_one_drop_eq_of_lt_length hi,eqConst,List.getElem?_eq_getElem hi]
  · have h : w.length ≤ i := by omega
    simp [List.drop_eq_nil_of_le h,List.getElem?_eq_none h,eqConst]

def boundedMask (p:Word→Bool)(cap ctx:Word→Word)(w:Word):Word :=
  takeBy cap (maskOf p cap ctx) w
theorem boundedMask_rep (p:Word→Bool)(cap ctx:Word→Word)
    (hp:BRep p)(hc:WRep cap)(hx:WRep ctx):WRep (boundedMask p cap ctx):=
  takeBy_rep _ _ hc (maskOf_rep PCMPermitTableFull.table _ _ _ hp hc hx)
theorem boundedMask_exact (p:Word→Bool)(cap ctx:Word→Word)(w:Word):
    boundedMask p cap ctx w=(List.range (cap w).length).map
      (fun i=>p (pairRaw (List.replicate i true) (ctx w))) :=by
  unfold boundedMask
  rw [takeBy_exact _ _ _ (by rw [maskOf_exact];simp),maskOf_exact]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [List.getElem_take,List.getElem_map,List.getElem_range]

def boundedLeast (p:Word→Bool)(cap ctx:Word→Word)(w:Word):Word :=
  List.replicate ((boundedMask p cap ctx w).findIdx id) true
theorem boundedLeast_rep (p:Word→Bool)(cap ctx:Word→Word)
    (hp:BRep p)(hc:WRep cap)(hx:WRep ctx): WRep (boundedLeast p cap ctx):=
  PCMWordCompFull.wordComp (fun w=>List.replicate (w.findIdx id) true) (boundedMask p cap ctx) PCMRecordHot.hotIndex_rep (boundedMask_rep _ _ _ hp hc hx)

theorem findIdx_range_least (n:Nat) (p:Nat→Bool):
    ((List.range n).map p).findIdx id = least n (fun i=>p i=true) :=by
  let l:=(List.range n).map p
  let m:=l.findIdx id
  have hm:m≤n:=by simpa [m,l] using (List.findIdx_le_length (p:=id) (xs:=l))
  have hs:∀ i, i<n→l[i]?.getD false=p i:=by
    intro i hi
    simp [l,List.getElem?_map,List.getElem?_range,hi]
  change m=least n (fun i=>p i=true)
  apply Nat.le_antisymm
  · by_contra hn
    have hh:least n (fun i=>p i=true)<m:=by omega
    have hlt:least n (fun i=>p i=true)<n:=hh.trans_le hm
    have h1:= (least_spec n (fun i=>p i=true) 0).2.1 hlt
    have h2:=List.not_of_lt_findIdx (p:=id) (xs:=l) hh
    have hh':least n (fun i=>p i=true)<l.length:=by simp [l,hlt]
    rw [←hs _ hlt,List.getElem?_eq_getElem hh'] at h1
    simp_all
  · by_contra h
    have hlt:m<least n (fun i=>p i=true):=by omega
    have hmn:m<n:=hlt.trans_le (least_le _ _)
    have hm':m<l.length:=by simp [l,hmn]
    have h2:=List.findIdx_getElem (p:=id) (xs:=l) (w:=hm')
    have h3:p m=true:=by rw [←hs _ hmn,List.getElem?_eq_getElem hm'];exact h2
    exact (least_spec n (fun i=>p i=true) m).2.2 hlt h3

theorem boundedLeast_exact (p:Word→Bool)(cap ctx:Word→Word)(w:Word):
    boundedLeast p cap ctx w=List.replicate
      (least (cap w).length (fun i=>p (pairRaw (List.replicate i true) (ctx w))=true)) true :=by
  rw [boundedLeast,boundedMask_exact,findIdx_range_least]

def mismatch (x:Word):Bool :=
  bitAt (pairRaw (left x) (left (right x))) != bitAt (pairRaw (left x) (right (right x)))
theorem mismatch_rep:BRep mismatch :=by
  let f:=fun w=>bitAt (pairRaw (left w) (left (right w)))
  let g:=fun w=>bitAt (pairRaw (left w) (right (right w)))
  have l:=PCMWordCompFull.wordComp left right PCMLeft.left_rep PCMRight.right_rep
  have r:=PCMWordCompFull.wordComp right right PCMRight.right_rep PCMRight.right_rep
  have b1:BRep f:=PCMBooleanComp.boolComp bitAt (fun w=>pairRaw (left w) (left (right w))) bitAt_rep
    (PCMPairFull.pair _ _ PCMLeft.left_rep l)
  have b2:BRep g:=PCMBooleanComp.boolComp bitAt (fun w=>pairRaw (left w) (right (right w))) bitAt_rep
    (PCMPairFull.pair _ _ PCMLeft.left_rep r)
  have hE : BRep (fun w=>eqPair (pairRaw (asBit (f w)) (asBit (g w)))):=
    PCMBooleanComp.boolComp eqPair _ PCMEquality.eq_rep
      (PCMPairFull.pair _ _ (PCMBoolWordFull.boolWord f b1) (PCMBoolWordFull.boolWord g b2))
  have h := PCMBooleanClosure.complement _ hE
  have he:(fun w=> !eqPair (pairRaw (asBit (f w)) (asBit (g w))))=mismatch:=by
    funext w
    change (!eqPair (pairRaw (asBit (f w)) (asBit (g w))))=(f w != g w)
    cases hf:f w <;> cases hg:g w <;> simp [hf,hg,eqPair,left_pair,right_pair,asBit]
  rw [he] at h
  exact h
def fseWord : Word→Word := boundedLeast mismatch left id
theorem fseWord_rep : WRep fseWord:=boundedLeast_rep _ _ _ mismatch_rep PCMLeft.left_rep PCMIdentity.identity_rep
theorem fseWord_exact (X Y:Word):
    fseWord (pairRaw X Y)=List.replicate (least X.length (fun i=>¬(rawBit i X↔rawBit i Y))) true :=by
  rw [fseWord,boundedLeast_exact]
  simp only [left_pair,id_eq,mismatch,right_pair,bitAt_exact]
  congr 2
  funext i
  apply propext
  unfold rawBit
  cases ha:X[i]? <;> cases hb:Y[i]? <;> simp [ha,hb] <;> rename_i a b <;> cases a <;> cases b <;> simp

#print axioms bitAt_rep
#print axioms bitAt_exact
#print axioms boundedMask_rep
#print axioms boundedMask_exact
#print axioms boundedLeast_rep
#print axioms boundedLeast_exact
#print axioms fseWord_rep
#print axioms fseWord_exact
end
end ATG.PaperII.SourceNativeBounded
