import PaperISparseEnumeration1072
import PaperIIControllerWordOps

namespace PaperI.SparseFront1073
open PaperI.Native SparseEnumeration1072
open ATG.PaperII PCMKernelClosure PCMWordCompFull PCMRecordHeadStep PCMRecordFields
open ControllerWordOps PCMEnum
open CanonicalClockNative (U)
noncomputable section
set_option maxHeartbeats 500000

def tailDigits : WF := fun w=>wordAt (predWord w).length
theorem tailDigits_rep:WRep tailDigits:=wordComp (fun w=>wordAt w.length) predWord PCMOrdinalFull.wordAt_rep predWord_rep

theorem tailDigits_length (w:Word)(hn:0<w.length):(tailDigits w).length=w.length.log2:=by
  unfold tailDigits
  rw [predWord_tail,List.length_tail]
  have h:=PCMTraceDims.ordinal_width (w.length-1)
  unfold width at h
  rw [show w.length-1+1=w.length by omega] at h
  omega

theorem payload_from_digits (j:Nat)(hj:0<j):
    payload j=(wordAt (j-1)).reverse := by
  have hl:=PCMTraceDims.ordinal_width (j-1)
  unfold width at hl
  rw [show j-1+1=j by omega] at hl
  have hlen:(wordAt (j-1)).length=j.log2:=by omega
  unfold payload
  apply PCMCodeTable.beValue_inj_width
  · rw [beBits_length,List.length_reverse,hlen]
  · have h:=PCMRankWord.ordinal_binary (wordAt (j-1))
    rw [wordAt_inverse] at h
    simp only [beValue,bitNat,if_true,Nat.one_mul,List.length_reverse,hlen] at h
    have hb:=((Nat.log2_eq_iff (by omega:j≠0)).mp rfl).2
    rw [Nat.pow_succ] at hb
    rw [beBits_value _ _ (by omega)]
    omega

def jWord : WF:=fun w=>predWord (predWord (PCMTraceDims.unaryOf tailDigits w))
theorem jWord_rep:WRep jWord:=wordComp predWord _ predWord_rep (wordComp predWord _ predWord_rep (PCMTraceDims.unaryOf_rep _ tailDigits_rep))

theorem jWord_exact (w:Word)(hn:0<w.length):jWord w=U (sparseIndex w):=by
  unfold jWord PCMTraceDims.unaryOf
  rw [tailDigits_length _ hn,predWord_unary,predWord_unary]
  rfl

def zeroWord : WF:=fun w=>List.replicate w.length false
def isZero : Word→Bool:=eq id zeroWord
theorem isZero_rep:BRep isZero:=eq_rep _ _ PCMIdentity.identity_rep ProducerClockFields.zeros_rep
theorem isZero_exact (w:Word):isZero w=true↔w=List.replicate w.length false:=eqW_exact _ _ _
def isPositive : Word→Bool:=fun w=>!eq id (fun _=>[]) w
theorem isPositive_rep:BRep isPositive:=PCMBooleanClosure.complement _ (eq_rep _ _ PCMIdentity.identity_rep (ProducerBasic.const_rep []))
def sparseTest (w:Word):Bool:=isZero w && isPositive (jWord w) && isZero (tailDigits w)
theorem sparseTest_rep:BRep sparseTest:=PCMConjunctionFull.conjunction _ _
  (PCMConjunctionFull.conjunction _ _ isZero_rep (PCMBooleanComp.boolComp _ _ isPositive_rep jWord_rep))
  (PCMBooleanComp.boolComp _ _ isZero_rep tailDigits_rep)

#print axioms tailDigits_rep
#print axioms payload_from_digits
#print axioms jWord_exact
#print axioms sparseTest_rep
end
end PaperI.SparseFront1073
