import LegalOnly
import PaperIIPCMIndexFull
import PaperIIPCMRecordCompose
import PaperIIPCMListCountFull
import PaperIIPCMPermitTableFull

namespace ATG.PaperII.NativePack2462
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull ConePack PCMIndexFull PCMRecordLocal
set_option maxHeartbeats 400000
open PCMPermitTableAlgebra

def rowBit (w:Word):Bool := nth 1 w == [true]
def rowBit_rep : BRep rowBit :=
  PCMBooleanComp.boolComp (eqConst [true]) _ (eqConst_rep [true]) (nth_rep 1)

def rowValid (w:Word):Bool :=
  arity 3 w && (rowBit w || nth 1 w == [false])
theorem rowValid_rep : BRep rowValid :=
  PCMConjunctionFull.conjunction _ _ (arity_rep 3)
    (PCMBooleanClosure.disjunction _ _ rowBit_rep
      (PCMBooleanComp.boolComp (eqConst [false]) _ (eqConst_rep [false]) (nth_rep 1)))

def rowsWord (w:Word):Word := nth 0 w
def rowsCount (w:Word):Word:=PCMListCountFull.listLength (rowsWord w)
def rowAt (w:Word):Word:=lookup (pairRaw (left w) (rowsWord (right w)))
theorem rowAt_rep : WRep rowAt :=
  wordComp lookup (fun w=>pairRaw (left w) (rowsWord (right w))) lookup_rep (PCMPairFull.pair left (rowsWord ∘ right) PCMLeft.left_rep (wordComp (nth 0) right (nth_rep 0) PCMRight.right_rep))
def localOK (p:BF) (w:Word):Bool :=
  !(PCMRecordLengthOrder.lenLE (fun v=>left v++[true]) (fun v=>rowsCount (right v)) w) || p (rowAt w)
theorem localOK_rep (p:BF)(hp:BRep p):BRep (localOK p) := by
  unfold localOK
  exact PCMBooleanClosure.disjunction _ _
    (PCMBooleanClosure.complement _ (PCMRecordLengthOrder.lenLE_rep _ _
      (ProducerClockFields.append_rep _ _ PCMLeft.left_rep (ProducerBasic.const_rep [true]))
      (wordComp rowsCount right (wordComp PCMListCountFull.listLength (nth 0) PCMListCountFull.count_rep (nth_rep 0)) PCMRight.right_rep)))
    (PCMBooleanComp.boolComp _ _ hp rowAt_rep)

def rowsAll (p:BF) (w:Word):Bool:=allOf (localOK p) rowsCount id w
theorem rowsAll_rep (p:BF)(hp:BRep p):BRep (rowsAll p) :=
  allOf_rep PCMPermitTableFull.table _ _ _ (localOK_rep _ hp)
    (wordComp PCMListCountFull.listLength (nth 0) PCMListCountFull.count_rep (nth_rep 0)) PCMIdentity.identity_rep

theorem rowsAll_exact (p:BF)(ls:List Word)(receipt:Word):
    rowsAll p (encode [encode ls,receipt])=true ↔ ∀ r∈ls,p r=true := by
  rw [rowsAll,allOf_exact]
  have h0:nth 0 (encode [encode ls,receipt])=encode ls:=nth_encode _ _ (by simp)
  have hc:rowsCount (encode [encode ls,receipt])=U ls.length:=by simp [rowsCount,rowsWord,h0,PCMListCountFull.listLength,decode_complete,U]
  simp only [hc,U,List.length_replicate,id_eq]
  constructor
  · intro h r hr
    obtain ⟨i,hi,he⟩:=List.getElem_of_mem hr
    have hh:=h i (by omega)
    simp only [localOK,rowAt,left_pair,right_pair,rowsWord,h0,lookup,decode_complete,U,List.length_replicate,
      List.getElem?_eq_getElem hi,Option.getD_some,he] at hh
    have hle:PCMRecordLengthOrder.lenLE (fun v=>left v++[true]) (fun v=>rowsCount (right v))
        (pairRaw (List.replicate i true) (encode [encode ls,receipt]))=true:=by
      rw [PCMRecordLengthOrder.lenLE_exact]
      simp [left_pair,right_pair,hc,U]
      omega
    rw [hle] at hh
    simpa using hh
  · intro h i hi
    unfold localOK
    by_cases hlt:i<ls.length
    · have he:p (rowAt (pairRaw (List.replicate i true) (encode [encode ls,receipt])))=true:=by
        simp only [rowAt,left_pair,right_pair,rowsWord,h0,lookup,decode_complete,List.length_replicate,
          List.getElem?_eq_getElem hlt,Option.getD_some]
        exact h _ (List.getElem_mem _)
      simp [he]
    · have hle:PCMRecordLengthOrder.lenLE (fun v=>left v++[true]) (fun v=>rowsCount (right v))
          (pairRaw (List.replicate i true) (encode [encode ls,receipt]))=false:=by
        apply Bool.eq_false_of_not_eq_true
        rw [PCMRecordLengthOrder.lenLE_exact]
        simp [left_pair,right_pair,hc,U]
        omega
      simp [hle]

def packValid (w:Word):Bool :=
  arity 2 w && (decode (nth 0 w)).isSome && rowsAll rowValid w
theorem packValid_rep : BRep packValid :=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _ (arity_rep 2)
      (PCMBooleanComp.boolComp (fun v=>(decode v).isSome) _ PCMListSemantics.listOK_rep (nth_rep 0)))
    (rowsAll_rep _ rowValid_rep)

#print axioms rowsAll_rep
#print axioms rowsAll_exact
#print axioms packValid_rep
end ATG.PaperII.NativePack2462
