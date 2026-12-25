import PaperIIControllerUnaryDivision
import PaperIIControllerRelocateRow
import PaperIIPCMCodeCap
set_option maxHeartbeats 500000
namespace ATG.PaperII.ControllerWordOps
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PCMTraceDims PCMRecordHeadStep PCMRecordLengthOrder
open CanonicalClockNative (U)
open ControllerUnaryDivision
open ConePack Loader
noncomputable section
abbrev WF := Word→Word

def num (n:Nat):WF:=fun _=>U n
theorem num_rep (n:Nat):WRep (num n):=ProducerBasic.const_rep _
def plus (f g:WF):WF:=fun w=>f w++g w
theorem plus_rep (f g:WF)(hf:WRep f)(hg:WRep g):WRep (plus f g):=
  ProducerClockFields.append_rep f g hf hg
theorem plus_U (f g:WF) (w:Word) (a b:Nat) (hf:f w=U a) (hg:g w=U b):plus f g w=U (a+b):=by
  rw [plus,hf,hg];exact (List.replicate_add _ _ _).symm
def times (f g:WF):WF:=mulWord f g
theorem times_rep (f g:WF)(hf:WRep f)(hg:WRep g):WRep (times f g):=mulWord_rep _ _ hf hg
theorem times_U (f g:WF) (w:Word):times f g w=U ((f w).length*(g w).length):=by
  unfold times mulWord unaryOf PCMUnaryProduct.unaryProduct
  rw [(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]
  simp [U]
def div (d:Nat) (f:WF):WF:=fun w=>divConst d (f w)
theorem div_rep (d:Nat)(f:WF)(hf:WRep f):WRep (div d f):=wordComp (divConst d) f (divConst_rep d) hf
def mod (d:Nat) (f:WF):WF:=fun w=>modConst d (f w)
theorem mod_rep (d:Nat)(f:WF)(hf:WRep f):WRep (mod d f):=wordComp (modConst d) f (modConst_rep d) hf
def dec (f:WF):WF:=fun w=>predWord (f w)
theorem dec_rep (f:WF)(hf:WRep f):WRep (dec f):=wordComp predWord f predWord_rep hf
def minU (f g:WF):WF:=fun w=>if lenLE f g w then f w else g w
theorem minU_rep (f g:WF)(hf:WRep f)(hg:WRep g):WRep (minU f g):=
  PCMConditionalWord.ifWord_rep _ _ _ (lenLE_rep _ _ hf hg) hf hg
theorem minU_exact (f g:WF) (w:Word) (a b:Nat)(hf:f w=U a)(hg:g w=U b):
    minU f g w=U (min a b):=by
  unfold minU
  by_cases h:a≤b
  · have h':lenLE f g w=true:=(lenLE_exact _ _ _).mpr (by simp [hf,hg,U,h])
    simp [h',hf,Nat.min_eq_left h]
  · have h':lenLE f g w=false:=Bool.eq_false_iff.mpr (fun e=>h (by simpa [hf,hg,U] using (lenLE_exact _ _ _).mp e))
    simp [h',hg,Nat.min_eq_right (by omega:b≤a)]

def eq (f g:WF):Word→Bool:=eqW f g
theorem eq_rep (f g:WF)(hf:WRep f)(hg:WRep g):BRep (eq f g):=eqW_rep _ _ hf hg
def lt (f g:WF):Word→Bool:=PCMNativeUnpair1065.less f g
theorem lt_rep (f g:WF)(hf:WRep f)(hg:WRep g):BRep (lt f g):=PCMNativeUnpair1065.less_rep _ _ hf hg
def sel (p:Word→Bool) (f g:WF):WF:=fun w=>if p w then f w else g w
theorem sel_rep (p:Word→Bool)(f g:WF)(hp:BRep p)(hf:WRep f)(hg:WRep g):WRep (sel p f g):=
  PCMConditionalWord.ifWord_rep _ _ _ hp hf hg

def widthOf (f:WF):WF:=fun w=>PCMEnum.wordAt (f w).length++[true]
theorem widthOf_rep (f:WF)(hf:WRep f):WRep (widthOf f):=
  ProducerClockFields.append_rep _ _ (wordComp (fun w=>PCMEnum.wordAt w.length) f PCMOrdinalFull.wordAt_rep hf) (ProducerBasic.const_rep _)
theorem widthOf_len (f:WF) (w:Word):(widthOf f w).length=width (f w).length:=by
  simp [widthOf,ordinal_width]
def binary (v b:WF):WF:=fun w=>PCMRankWord.padded (pairRaw (v w) (b w))
theorem binary_rep (v b:WF)(hv:WRep v)(hb:WRep b):WRep (binary v b):=
  wordComp PCMRankWord.padded (fun w=>pairRaw (v w) (b w)) (PCMRankWord.padded_rep PCMPermitTableFull.table)
    (PCMPairFull.pair v b hv hb)
theorem binary_exact (v b:WF)(w:Word)(h:(v w).length<2^(b w).length):
    binary v b w=beBits (b w).length (v w).length:=PCMRankWord.padded_beBits _ _ h

def readDest (q r:WF):WF:=fun w=>ControllerRelocateRow.dest (packFields [q,num 0,num 0,num 0,num 0,r] w)
theorem readDest_rep (q r:WF)(hq:WRep q)(hr:WRep r):WRep (readDest q r):=by
  have h:WRep (packFields [q,num 0,num 0,num 0,num 0,r]):=by
    apply packFields_rep
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact num_rep _
  exact wordComp ControllerRelocateRow.dest (packFields [q,num 0,num 0,num 0,num 0,r]) ControllerRelocateRow.dest_rep h
theorem readDest_exact (q r:WF)(w:Word)(Q:Nat)(R:Row)(hq:q w=U Q)(hr:r w=PCMRecordCanonical.codeRecord Q R)
    (hd:R.dest≤Q+1): readDest q r w=U R.dest:=by
  unfold readDest packFields
  simp only [List.map_cons,List.map_nil,hq,hr,num]
  exact ControllerRelocateRow.dest_exact Q 0 0 0 0 R hd

theorem qSearch_exact (C:Code) (hc:Legal .search C):PCMCodeShape.qWord (markedCode .search C)=U C.q:=by
  obtain ⟨D,hE,hq,hD,hR,hall⟩:=parseMarked_exact (serialize_exact .search C hc)
  have hsc:0<scans .search:=by decide
  have hrw:0<rowWidth .search C.q:=by unfold rowWidth width;omega
  have hCap:C.q≤D.length:=by rw [hD];exact (Nat.le_mul_of_pos_right _ hsc).trans (Nat.le_mul_of_pos_right _ hrw)
  rw [hE]
  simpa [U,List.append_assoc] using PCMCodeShape.qWord_literal C.q D hCap

#print axioms times_U
#print axioms minU_exact
#print axioms widthOf_len
#print axioms binary_exact
#print axioms readDest_rep
#print axioms readDest_exact
#print axioms qSearch_exact
end
end ATG.PaperII.ControllerWordOps
