import FormedHeader3558
import PaperIHardRankAcquire
import PaperIIIGenericScanStep

namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVCompare ATG.BinaryPVGrammarBits
open ATG.BinaryPVSharpSearch1071 ATG.BinaryPVBoundedInduction ATG.BinaryPVIteration
open ATG.BinaryPVCNCompiler ATG.NonstandardStrings ATG.CanonicalStrings ATG.BinaryPVCut
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.HardNative PaperI.AdviceGrant
open ATGPaperIIIGenericScanStep
noncomputable section
set_option maxHeartbeats 4000000

def rankArea:Term 2:=mul (add (len (.var 0)) two) (len (.var 1))
def rankAreaClock:Term 2:=clockTerm (.plus (.times (.plus (.input 0) (.plus .one .one)) (.input 1)) .one)
def rankRow:Term 3:=divTerm (.var 0) (len (.var 2))
def rankCol:Term 3:=modTerm (.var 0) (len (.var 2))
def rankBitIndex:Term 3:=subTerm (subTerm (len (.var 2)) one) rankCol
def rankPred:Sharp 3:=.openF (.or (.eq (.var 0) (weaken rankArea))
  (.eq (.app bitCode ![rankRow,rankBitIndex]) one))
def rankEmit:Term 2:=collect rankPred rankAreaClock

theorem rankAreaClock_exact (x:Args 2):(evalTerm rankAreaClock x).size=
    ((x 0).size+2)*(x 1).size+1:=by
  rw [rankAreaClock,clock_exact];rfl

theorem rawBit_testBit_exact (x k:Nat):rawBit k x.bits↔x.testBit k=true:=by
  rw [rawBit_numeric,Nat.testBit_eq_decide_div_mod_eq]
  simp [msp]

theorem rankPred_exact (x:Args 2)(k:Nat):
    standardEval (push k x) (OTest rankPred)↔k=((x 0).size+2)*(x 1).size ∨
      (k/(x 1).size).testBit ((x 1).size-1-k%(x 1).size)=true:=by
  rw [test_standard]
  change Holds standardStructure (push k x) (embedOpen (.or (.eq (.var 0) (weaken rankArea))
    (.eq (.app bitCode ![rankRow,rankBitIndex]) one)))↔_
  rw [standard_open]
  change (k=evalTerm (weaken rankArea) (push k x)∨
    evalCode bitCode (fun j=>evalTerm (![rankRow,rankBitIndex] j) (push k x))=1)↔_
  rw [eval_vec2,bitCode_exact]
  have he:evalTerm (weaken rankArea) (push k x)=((x 0).size+2)*(x 1).size:=by
    rw [←standard_value,show push k x=extend k x from rfl,value_weaken,standard_value];rfl
  rw [he,rankRow,rankBitIndex,subTerm_exact,subTerm_exact,rankCol,divTerm_exact,modTerm_exact]
  change (k=((x 0).size+2)*(x 1).size∨
    msp (k/(x 1).size) ((x 1).size-1-k%(x 1).size)%2=1)↔_
  rw [←rawBit_numeric,rawBit_testBit_exact]

theorem rankEmit_bit (x:Args 2)(k:Nat):
    rawBit k (evalTerm rankEmit x).bits↔k<((x 0).size+2)*(x 1).size+1∧
      (k=((x 0).size+2)*(x 1).size∨
        (k/(x 1).size).testBit ((x 1).size-1-k%(x 1).size)=true):=by
  rw [rankEmit,collect_bit_standard,rankAreaClock_exact,rankPred_exact]

theorem rankEmit_exact (x:Args 2)(q:Nat)(hq:(x 0).size=q)(hb:(x 1).size=width q):
    (evalTerm rankEmit x).bits=mark (rankWord q (width q) (rankRows q)):=by
  let b:=width q
  let L:=rankWord q b (rankRows q)
  have hlen:L.length=(q+2)*b:=by
    unfold L rankWord
    rw [(listCodec _ _).encode_size _ (rankWord_good (rankRows_ok q)),listCodec_size]
    rfl
  apply canon_ext (bits_canon _) (PaperI.AdviceGrant.marked_canon _)
  intro k
  rw [rankEmit_bit,hq,hb]
  change (k<(q+2)*b+1∧(k=(q+2)*b∨(k/b).testBit (b-1-k%b)=true))↔rawBit k (mark L)
  by_cases h:k<(q+2)*b
  · have hbpos:0<b:=by unfold b width;omega
    have hrow:k/b<q+2:=by exact (Nat.div_lt_iff_lt_mul hbpos).mpr h
    have hcol:k%b<b:=Nat.mod_lt _ hbpos
    have hsplit:k/b*b+k%b=k:=by have hh:=Nat.mod_add_div k b;rw [Nat.mul_comm] at hh;omega
    have hraw:rawBit k (mark L)↔rawBit k L:=by
      unfold rawBit mark
      rw [List.getElem?_append_left (by rw [hlen];exact h)]
    rw [hraw]
    have hr:rawBit k L↔(k/b).testBit (b-1-k%b)=true:=by
      have hbit:=rankWord_bit (rankRows_ok q) (z:=k/b) (j:=k%b) (by omega) hcol
      change L.getD (k/b*b+k%b) false=((rankRows q).getD (k/b) []).getD (k%b) false at hbit
      rw [hsplit] at hbit
      have hroweq:(rankRows q).getD (k/b) []=beBits b (k/b):=by
        simp [rankRows,b,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hrow]
      have hrowBound:k/b<2^b:=Nat.lt_of_le_of_lt (show k/b≤q+1 by omega) (width_bound q)
      rw [hroweq,beBits_testBit b _ _ hrowBound hcol] at hbit
      unfold rawBit
      rw [←List.getD_eq_getElem?_getD,hbit]
    rw [hr]
    simp [show k<(q+2)*b+1 from by omega,Nat.ne_of_lt h]
  · by_cases hk:k=(q+2)*b
    · subst k
      have hmarker:rawBit ((q+2)*b) (mark L):=by
        unfold rawBit mark
        rw [List.getElem?_append_right (by omega)]
        rw [hlen];simp
      simp [hmarker]
    · have hgt: (q+2)*b+1≤k:=by omega
      have hnot:¬rawBit k (mark L):=by
        intro hh
        have ht:=rawBit_lt hh
        simp [mark,hlen] at ht
        omega
      simp [show ¬k<(q+2)*b+1 from by omega,hnot]

theorem rankEmit_prefix (x:Args 2)(q:Nat)(hq:(x 0).size=q)(hb:(x 1).size=width q):
    rankPrefix q (width q) (evalTerm rankEmit x).bits=some (rankRows q):=by
  rw [rankEmit_exact x q hq hb]
  have hlen:(rankWord q (width q) (rankRows q)).length=(q+2)*width q:=by
    unfold rankWord
    rw [(listCodec _ _).encode_size _ (rankWord_good (rankRows_ok q)),listCodec_size]
    rfl
  unfold rankPrefix mark
  rw [List.take_append_of_le_length (by omega)]
  exact rankPrefix_rankWord q

#print axioms rankAreaClock_exact
#print axioms rawBit_testBit_exact
#print axioms rankPred_exact
#print axioms rankEmit_bit
#print axioms rankEmit_exact
#print axioms rankEmit_prefix
end
end G3510
