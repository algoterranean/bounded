import PaperIIDynamicStepEmit
import PaperIICanonicalOneHotNative
import PaperIICanonicalTraceCropExact
/-! The actual variable-code bounded simulator initializer: produce the
true all-blank origin configuration in physical wire fields for arbitrary
legal code/header, input length and unary horizon. -/
set_option maxHeartbeats 400000
namespace ATG.PaperII.DynamicStepEmit
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMWordCompFull PCMRecordTapeCells PCMWireFields ConePack
open CanonicalClockNative (U oneHotWord oneHotWord_rep oneHotWord_exact)
open Loader (Legal markedCode serialize_exact)

def zeroHot (w:Word):Word:=oneHotWord (pairRaw (U w.length) [])
theorem zeroHot_rep:WRep zeroHot:=
  wordComp oneHotWord _ oneHotWord_rep (PCMPairFull.pair _ _ ProducerBasic.unary_rep (ProducerBasic.const_rep []))
theorem zeroHot_exact (w:Word):zeroHot w=oneHot (w.length+1) 0:=oneHotWord_exact _ 0

def initQ (w:Word):Word:=PCMCodeShape.qWord (nth 0 w)++[true]
theorem initQ_rep:WRep initQ:=
  ProducerClockFields.append_rep _ _ (wordComp PCMCodeShape.qWord (nth 0) PCMCodeShape.qWord_rep (nth_rep 0))
    (ProducerBasic.const_rep [true])
def initN (w:Word):Word:=nth 1 w++[true]
theorem initN_rep:WRep initN:=ProducerClockFields.append_rep _ _ (nth_rep 1) (ProducerBasic.const_rep _)
def initState (w:Word):Word:=zeroHot (initQ w)
theorem initState_rep:WRep initState:=wordComp zeroHot initQ zeroHot_rep initQ_rep
def initInput (w:Word):Word:=zeroHot (initN w)
theorem initInput_rep:WRep initInput:=wordComp zeroHot initN zeroHot_rep initN_rep
def initHead (w:Word):Word:=zeroHot (nth 2 w)
theorem initHead_rep:WRep initHead:=wordComp zeroHot (nth 2) zeroHot_rep (nth_rep 2)
def initCellsLen (w:Word):Word:=nth 2 w++[true]++nth 2 w++[true]
theorem initCellsLen_rep : WRep initCellsLen:=
  ProducerClockFields.append_rep _ _ (ProducerClockFields.append_rep _ _
    (ProducerClockFields.append_rep _ _ (nth_rep 2) (ProducerBasic.const_rep _)) (nth_rep 2)) (ProducerBasic.const_rep _)
def initTape (w:Word):Word:=List.replicate (initCellsLen w).length false
theorem initTape_rep:WRep initTape:=wordComp _ initCellsLen ProducerClockFields.zeros_rep initCellsLen_rep
def initFields : List (Word→Word):=
  [initState,initInput]++List.replicate 5 initHead++List.replicate 5 initTape++[fun _=>[],fun _=>[]]
def initialRow : Word→Word:=packFields initFields
theorem initialRow_rep:WRep initialRow:=by
  apply packFields_rep
  intro f hf
  simp only [initFields,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_replicate] at hf
  rcases hf with (((rfl|rfl)|⟨_,rfl⟩)|⟨_,rfl⟩)|(rfl|rfl)
  · exact initState_rep
  · exact initInput_rep
  · exact initHead_rep
  · exact initTape_rep
  · exact ProducerBasic.const_rep []
  · exact ProducerBasic.const_rep []

theorem initialRow_exact (A:Code) (F:Word) (T:Nat) (hA:Legal .decision A):
    initialRow (encode [markedCode .decision A,F,U T])=
      encode (physicalFields (encodeWire .decision A.q F.length T (initial .decision (some A) T))) :=by
  let w:=encode [markedCode .decision A,F,U T]
  have h0:nth 0 w=markedCode .decision A:=nth_encode _ _ (by simp)
  have h1:nth 1 w=F:=nth_encode _ _ (by simp)
  have h2:nth 2 w=U T:=nth_encode _ _ (by simp)
  have hp:=serialize_exact .decision A hA
  obtain ⟨D,hE,hq,hD,hrows,hall⟩:=parseMarked_exact hp
  have hQ:PCMCodeShape.qWord (markedCode .decision A)=List.replicate A.q true:=by
    have hsc:0<scans .decision:=by decide
    have hrw:0<rowWidth .decision A.q:=by unfold rowWidth width;omega
    have hc:A.q≤D.length:=by rw [hD];exact (Nat.le_mul_of_pos_right _ hsc).trans (Nat.le_mul_of_pos_right _ hrw)
    rw [hE]
    simpa [List.append_assoc] using PCMCodeShape.qWord_literal A.q D hc
  have hs:initState w=oneHot (A.q+2) 0:=by
    rw [initState,zeroHot_exact,initQ,h0,hQ]
    simp [show A.q+1+1=A.q+2 by omega]
  have hi:initInput w=oneHot (F.length+2) 0:=by
    rw [initInput,zeroHot_exact,initN,h1]
    simp
  have hh:initHead w=oneHot (T+1) 0:=by rw [initHead,zeroHot_exact,h2];simp [U]
  have ht:initTape w=flatTrit (List.replicate (T+1) 0):=by
    have he (k:Nat):flatTrit (List.replicate k 0)=List.replicate (2*k) false:=by
      induction k with
      | zero=>rfl
      | succ k ih=>
        change (beBits 2 0++flatTrit (List.replicate k 0))=_
        rw [ih]
        change List.replicate 2 false++List.replicate (2*k) false=_
        rw [←List.replicate_add]
        apply congrArg (fun n=>List.replicate n false)
        omega
    have hL:(initCellsLen w).length=2*(T+1):=by
      rw [initCellsLen,h2]
      simp [U]
      omega
    rw [initTape,hL,he]
  have hne:A.rows≠[]:=by
    intro h
    have hl:=hA.2.1
    simp [h,scans] at hl
    omega
  change initialRow w=_
  unfold initialRow packFields initFields
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_replicate,hs,hi,hh,ht]
  apply congrArg encode
  simp [physicalFields,encodeWire,initial,tapes,hne,List.map_replicate,flatTrit,List.flatMap_def]

#print axioms zeroHot_exact
#print axioms initialRow_rep
#print axioms initialRow_exact
end ATG.PaperII.DynamicStepEmit
