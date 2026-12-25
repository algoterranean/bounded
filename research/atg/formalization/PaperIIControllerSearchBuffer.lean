import PaperIIControllerStripCode
import PaperIIPCMSourceNormalization
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerSearchBuffer
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerUnaryDivision
open CanonicalClockNative (U)
open ConePack Loader PCMPermitTableAlgebra PCMRecordTransition
open ControllerStripNative (flattenFields flattenFields_rep flattenFields_exact value value_rep)
noncomputable section

def input (C:Code)(j:Nat):Word:=pairRaw (U j) (markedCode .search C)
def ordinal:WF:=div 27 left
theorem ordinal_rep:WRep ordinal:=div_rep _ _ PCMLeft.left_rep
def rowTable:WF:=fun w=>PCMCodeTable.rows .search (right w)
theorem rowTable_rep:WRep rowTable:=wordComp (PCMCodeTable.rows .search) right (PCMCodeTable.rows_rep .search) PCMRight.right_rep
def oldRow:WF:=fun w=>PCMIndexFull.lookup (pairRaw (ordinal w) (rowTable w))
theorem oldRow_rep:WRep oldRow:=wordComp PCMIndexFull.lookup (fun w=>pairRaw (ordinal w) (rowTable w))
  PCMIndexFull.lookup_rep (PCMPairFull.pair _ _ ordinal_rep rowTable_rep)
def destBits:WF:=fun w=>nth 0 (oldRow w)
theorem destBits_rep:WRep destBits:=wordComp (nth 0) oldRow (nth_rep 0) oldRow_rep
def act (i:Nat):WF:=fun w=>nth (i+1) (oldRow w)
theorem act_rep (i:Nat):WRep (act i):=wordComp (nth (i+1)) oldRow (nth_rep _) oldRow_rep
def xVal:WF:=div 9 (mod 27 left)
theorem xVal_rep:WRep xVal:=div_rep _ _ (mod_rep _ _ PCMLeft.left_rep)
def xBits:WF:=binary xVal (num 2)
theorem xBits_rep:WRep xBits:=binary_rep _ _ xVal_rep (num_rep 2)
def noOut:Word→Bool:=eq (act 5) (value 0)
theorem noOut_rep:BRep noOut:=eq_rep _ _ (act_rep _) (value_rep _)
def write3:WF:=sel noOut xBits (act 5)
theorem write3_rep:WRep write3:=sel_rep _ _ _ noOut_rep xBits_rep (act_rep _)
def move3:WF:=sel noOut (value 1) (value 2)
theorem move3_rep:WRep move3:=sel_rep _ _ _ noOut_rep (value_rep _) (value_rep _)
def rowBitsNative:WF:=flattenFields [destBits,act 0,act 1,write3,value 0,value 0,
  act 2,act 3,act 4,move3,value 1,value 1]
theorem rowBitsNative_rep:WRep rowBitsNative:=by
  apply flattenFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact destBits_rep
  exact act_rep 0
  exact act_rep 1
  exact write3_rep
  exact value_rep 0
  exact value_rep 0
  exact act_rep 2
  exact act_rep 3
  exact act_rep 4
  exact move3_rep
  exact value_rep 1
  exact value_rep 1

def sourceRow (C:Code)(j:Nat):Row:=C.rows.getD (j/27) ⟨0,[]⟩
theorem sourceRow_mem (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*972):
    sourceRow C j∈C.rows:=by
  apply getD_mem
  rw [hc.2.1,search_scans]
  omega

theorem oldRow_exact (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*972):
    oldRow (input C j)=PCMRecordCanonical.codeRecord C.q (sourceRow C j):=by
  let w:=input C j
  have ho:ordinal w=U (j/27):=by unfold ordinal div w input;rw [left_pair,divConst_exact _ _ (by decide)];simp [U]
  have hR:rowTable w=encode (C.rows.map (PCMRecordCanonical.codeRecord C.q)):=by
    unfold rowTable w input
    rw [right_pair,PCMCodeTable.rows_exact _ _ _ (serialize_exact _ _ hc)]
  have hi:j/27<C.rows.length:=by rw [hc.2.1,search_scans];omega
  change PCMIndexFull.lookup (pairRaw (ordinal w) (rowTable w))=_
  rw [ho,hR,PCMIndexFull.lookup_encoded]
  simp [U,List.getElem?_map,List.getElem?_eq_getElem hi,sourceRow,List.getD_eq_getElem?_getD]

theorem act_exact (C:Code)(j i:Nat)(hc:Legal .search C)(hj:j<C.q*972)(hi:i<6):
    act i (input C j)=beBits 2 ((sourceRow C j).actions.getD i 0):=by
  have hgood:rowOK .search C.q (sourceRow C j)=true:=hc.2.2 _ (sourceRow_mem C j hc hj)
  have hlen:(sourceRow C j).actions.length=6:=(rowOK_iff _ _ _).mp hgood |>.2.1
  rw [act,oldRow_exact _ _ hc hj,PCMRecordCanonical.action_nth _ _ _ (by omega:i<(sourceRow C j).actions.length)]

theorem xBits_exact (C:Code)(j:Nat):xBits (input C j)=beBits 2 (j%27/9):=by
  let w:=input C j
  have hm:mod 27 left w=U (j%27):=by unfold mod w input;rw [left_pair,modConst_exact _ _ (by decide)];simp [U]
  have hx:xVal w=U (j%27/9):=by rw [xVal,div,hm,divConst_exact _ _ (by decide)];simp [U]
  change xBits w=_
  rw [xBits,binary_exact _ _ _ (by rw [hx];simp [num,U];omega),hx]
  simp [num,U]

theorem noOut_exact (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*972):
    noOut (input C j)=true ↔ (sourceRow C j).actions.getD 5 0=0:=by
  let w:=input C j
  let a:=(sourceRow C j).actions.getD 5 0
  have ha:a<3:=act_bound _ _ _ (hc.2.2 _ (sourceRow_mem _ _ hc hj)) _
  have hp:act 5 w=beBits 2 a:=act_exact _ _ _ hc hj (by decide)
  change noOut w=true↔a=0
  unfold noOut eq PCMRecordHeadStep.eqW eqPair
  rw [left_pair,right_pair,hp]
  unfold value
  have h:a=0∨a=1∨a=2:=by omega
  rcases h with h|h|h <;> rw [h] <;> decide

theorem rowBits_exact (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*972):
    rowBitsNative (input C j)=rowBits .decision C.q
      (PCMDecisionFull.row (PCMSearchBuffer.spec (PCMSearchDecode.decode C hc)) (j/972)
        (j%972/243) (j%243/81) (j%81/27) (j%27/9) (j%9/3) (j%3)):=by
  let w:=input C j
  let r:=sourceRow C j
  have hR:rowOK .search C.q r=true:=hc.2.2 _ (sourceRow_mem _ _ hc hj)
  have hLen:r.actions.length=6:=(rowOK_iff _ _ _).mp hR |>.2.1
  have hOld:PCMSearchDecode.rawRow C (j/972) (j%972/243) (j%243/81) (j%81/27)=r:=by
    unfold PCMSearchDecode.rawRow r sourceRow
    rw [show j/972*36+(j%972/243*9+j%243/81*3+j%81/27)=j/27 by omega]
  have hD:destBits w=beBits (width C.q) r.dest:=by
    rw [destBits,oldRow_exact _ _ hc hj,PCMRecordCanonical.dest_nth]
  have hAct (i:Nat)(hi:i<6):act i w=beBits 2 (r.actions.getD i 0):=act_exact _ _ _ hc hj hi
  have hX:xBits w=beBits 2 (j%27/9):=xBits_exact C j
  have hNo:noOut w=true ↔ r.actions.getD 5 0=0:=noOut_exact _ _ hc hj
  have hW:write3 w=beBits 2 (if r.actions.getD 5 0=0 then j%27/9 else r.actions.getD 5 0):=by
    unfold write3 sel
    by_cases h:r.actions.getD 5 0=0
    · rw [if_pos (hNo.mpr h),if_pos h,hX]
    · rw [if_neg (fun e=>h (hNo.mp e)),if_neg h,hAct 5 (by decide)]
  have hM:move3 w=beBits 2 (if r.actions.getD 5 0=0 then 1 else 2):=by
    unfold move3 sel
    by_cases h:r.actions.getD 5 0=0
    · rw [if_pos (hNo.mpr h),if_pos h];rfl
    · rw [if_neg (fun e=>h (hNo.mp e)),if_neg h];rfl
  change rowBitsNative w=_
  rw [rowBitsNative,flattenFields_exact]
  simp only [List.map_cons,List.map_nil,hD,hAct 0 (by decide),hAct 1 (by decide),hAct 2 (by decide),
    hAct 3 (by decide),hAct 4 (by decide),hW,hM,value]
  simp only [PCMDecisionFull.row,PCMSearchBuffer.spec,PCMSearchBuffer.action,PCMSearchDecode.decode,PCMSearchDecode.act]
  simp only [hOld]
  rfl

def rowBound (w:Word):Word:=dec (times PCMCodeShape.qWord (num 972)) w
theorem rowBound_rep:WRep rowBound:=dec_rep _ (times_rep _ _ PCMCodeShape.qWord_rep (num_rep _))
def body (w:Word):Word:=PCMFlattenFull.flatten (tableOf rowBitsNative rowBound id w)
theorem body_rep:WRep body:=wordComp PCMFlattenFull.flatten (tableOf rowBitsNative rowBound id) PCMFlattenFull.flatten_rep
  (tableOf_rep PCMPermitTableFull.table _ _ _ rowBitsNative_rep rowBound_rep PCMIdentity.identity_rep)
def header (w:Word):Word:=PCMCodeShape.qWord w++[false]
theorem header_rep:WRep header:=ProducerClockFields.append_rep PCMCodeShape.qWord (fun _=>[false])
  PCMCodeShape.qWord_rep (ProducerBasic.const_rep _)
def serialize (w:Word):Word:=mark (header w++body w)
theorem serialize_rep:WRep serialize:=wordComp mark (fun w=>header w++body w) PCMMarker.marker_rep
  (ProducerClockFields.append_rep header body header_rep body_rep)

theorem rowBound_exact (C:Code)(hc:Legal .search C):(rowBound (markedCode .search C)).length+1=C.q*972:=by
  rw [rowBound,dec,times_U,qSearch_exact _ hc]
  simp only [num,U,List.length_replicate,PCMRecordHeadStep.predWord_unary]
  have h:=hc.1
  omega

theorem body_exact (C:Code)(hc:Legal .search C):
    body (markedCode .search C)=bodyBits .decision C.q
      (PCMDecisionFull.code (PCMSearchBuffer.spec (PCMSearchDecode.decode C hc))).rows:=by
  rw [body,tableOf_exact,rowBound_exact _ hc,PCMFlattenFull.flatten_encoded]
  unfold bodyBits blocks PCMDecisionFull.code
  simp only [PCMSearchBuffer.spec,PCMSearchDecode.decode,List.map_map,id_eq,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  exact rowBits_exact _ _ hc (List.mem_range.mp hj)

theorem serialize_exact (C:Code)(hc:Legal .search C):
    serialize (markedCode .search C)=markedCode .decision
      (PCMDecisionFull.code (PCMSearchBuffer.spec (PCMSearchDecode.decode C hc))):=by
  rw [serialize,header,qSearch_exact _ hc,body_exact _ hc]
  change mark (U C.q++[false]++bodyBits .decision C.q
    (PCMDecisionFull.code (PCMSearchBuffer.spec (PCMSearchDecode.decode C hc))).rows)=
    mark (U C.q++false::bodyBits .decision C.q
    (PCMDecisionFull.code (PCMSearchBuffer.spec (PCMSearchDecode.decode C hc))).rows)
  simp [List.append_assoc]

#print axioms rowBitsNative_rep
#print axioms oldRow_exact
#print axioms noOut_exact
#print axioms rowBits_exact
#print axioms serialize_rep
#print axioms rowBound_exact
#print axioms body_exact
#print axioms serialize_exact
end
end ATG.PaperII.ControllerSearchBuffer
