import PaperIIDynamicTraceInitial
import PaperIIPCMCodeCap
import PaperIIPCMRankWord
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerRelocateRow
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PCMRecordHeadStep PCMRecordLocal PCMRankWord PCMEnum
open CanonicalClockNative (U)
open ConePack
open Loader
noncomputable section

/-- Context = [old state count,total state count,live-state offset,
absolute success destination,absolute failure destination,old row].
All counts are literal unary bounded words; binary fields are decoded
only by a scan over the actual old state range. -/
def oldWidth (w:Word):Word:=nth 0 w++[true]
theorem oldWidth_rep:WRep oldWidth:=
  ProducerClockFields.append_rep _ _ (nth_rep 0) (ProducerBasic.const_rep _)
def oldHot (w:Word):Word:=DynamicStepEmit.zeroHot (oldWidth w)
theorem oldHot_rep:WRep oldHot:=wordComp DynamicStepEmit.zeroHot oldWidth DynamicStepEmit.zeroHot_rep oldWidth_rep
def destBits (w:Word):Word:=nth 0 (nth 5 w)
theorem destBits_rep:WRep destBits:=compose_nth_rep _ _
def decodedHot (w:Word):Word:=DynamicRowEmit.stateEmit (pairRaw (oldHot w) (destBits w))
theorem decodedHot_rep:WRep decodedHot:=wordComp DynamicRowEmit.stateEmit (fun w=>pairRaw (oldHot w) (destBits w)) DynamicRowEmit.stateEmit_rep
  (PCMPairFull.pair oldHot destBits oldHot_rep destBits_rep)
def dest (w:Word):Word:=U ((decodedHot w).findIdx id)
theorem dest_rep:WRep dest:=wordComp (fun w=>U (w.findIdx id)) decodedHot PCMRecordHot.hotIndex_rep decodedHot_rep

def oldPlus (w:Word):Word:=nth 0 w++[true]
theorem oldPlus_rep:WRep oldPlus:=oldWidth_rep
def isYes (w:Word):Bool:=eqW dest (nth 0) w
theorem isYes_rep:BRep isYes:=eqW_rep _ _ dest_rep (nth_rep 0)
def isNo (w:Word):Bool:=eqW dest oldPlus w
theorem isNo_rep:BRep isNo:=eqW_rep _ _ dest_rep oldPlus_rep
def shifted (w:Word):Word:=nth 2 w++dest w
theorem shifted_rep:WRep shifted:=ProducerClockFields.append_rep _ _ (nth_rep 2) dest_rep
def target (w:Word):Word:=if isYes w then nth 3 w else if isNo w then nth 4 w else shifted w
theorem target_rep:WRep target:=PCMConditionalWord.ifWord_rep _ _ _ isYes_rep (nth_rep 3)
  (PCMConditionalWord.ifWord_rep _ _ _ isNo_rep (nth_rep 4) shifted_rep)
def totalWidth (w:Word):Word:=wordAt (nth 1 w).length++[true]
theorem totalWidth_rep:WRep totalWidth:=
  ProducerClockFields.append_rep _ _
    (wordComp (fun u=>wordAt u.length) (nth 1) PCMOrdinalFull.wordAt_rep (nth_rep 1))
    (ProducerBasic.const_rep _)
def targetBits (w:Word):Word:=padded (pairRaw (target w) (totalWidth w))
theorem targetBits_rep:WRep targetBits:=wordComp padded (fun w=>pairRaw (target w) (totalWidth w)) (padded_rep PCMPermitTableFull.table)
  (PCMPairFull.pair target totalWidth target_rep totalWidth_rep)
def actionFields (w:Word):Word:=PCMRecordFields.tail (nth 5 w)
theorem actionFields_rep:WRep actionFields:=wordComp PCMRecordFields.tail (nth 5) tail_rep (nth_rep 5)
def actions (w:Word):Word:=PCMFlattenFull.flatten (actionFields w)
theorem actions_rep:WRep actions:=wordComp PCMFlattenFull.flatten actionFields PCMFlattenFull.flatten_rep actionFields_rep
def relocateRow (w:Word):Word:=targetBits w++actions w
theorem relocateRow_rep:WRep relocateRow:=ProducerClockFields.append_rep _ _ targetBits_rep actions_rep

def input (q Q o yes no:Nat) (r:Row):Word:=encode [U q,U Q,U o,U yes,U no,PCMRecordCanonical.codeRecord q r]
def mappedDest (q o yes no s:Nat):Nat:=if s=q then yes else if s=q+1 then no else o+s

theorem dest_exact (q Q o yes no:Nat) (r:Row) (hr:r.dest≤q+1):
    dest (input q Q o yes no r)=U r.dest:=by
  let w:=input q Q o yes no r
  have h0:nth 0 w=U q:=nth_encode _ _ (by simp)
  have h5:nth 5 w=PCMRecordCanonical.codeRecord q r:=nth_encode _ _ (by simp)
  have hOld:oldHot w=oneHot (q+2) 0:=by
    rw [oldHot,DynamicStepEmit.zeroHot_exact,oldWidth,h0]
    simp [U,show q+1+1=q+2 by omega]
  have hBits:destBits w=beBits (width q) r.dest:=by
    rw [destBits,h5,PCMRecordCanonical.dest_nth]
  change U ((decodedHot w).findIdx id)=_
  rw [decodedHot,hOld,hBits,DynamicRowEmit.stateEmit_exact _ _ _ hr,oneHot_findIdx (by omega: r.dest<q+2)]

theorem target_exact (q Q o yes no:Nat) (r:Row) (hr:r.dest≤q+1):
    target (input q Q o yes no r)=U (mappedDest q o yes no r.dest):=by
  let w:=input q Q o yes no r
  have hd:dest w=U r.dest:=dest_exact _ _ _ _ _ _ hr
  have h0:nth 0 w=U q:=nth_encode _ _ (by simp)
  have h2:nth 2 w=U o:=nth_encode _ _ (by simp)
  have h3:nth 3 w=U yes:=nth_encode _ _ (by simp)
  have h4:nth 4 w=U no:=nth_encode _ _ (by simp)
  have hP:oldPlus w=U (q+1):=by
    rw [oldPlus,h0]
    simp [U,List.replicate_succ']
  have hy:isYes w=decide (r.dest=q):=by
    simp only [isYes,eqW,eqPair,left_pair,right_pair,hd,h0]
    exact CanonicalClockNative.unary_eq _ _
  have hn:isNo w=decide (r.dest=q+1):=by
    simp only [isNo,eqW,eqPair,left_pair,right_pair,hd,hP]
    exact CanonicalClockNative.unary_eq _ _
  have hS:shifted w=U (o+r.dest):=by rw [shifted,h2,hd];exact (List.replicate_add _ _ _).symm
  unfold target mappedDest
  change (if isYes w then nth 3 w else if isNo w then nth 4 w else shifted w)=_
  rw [hy,hn,h3,h4,hS]
  by_cases h:r.dest=q <;> by_cases h':r.dest=q+1 <;> simp [h,h']

theorem width_exact (q Q o yes no:Nat) (r:Row):
    (totalWidth (input q Q o yes no r)).length=width Q:=by
  unfold totalWidth
  rw [show nth 1 (input q Q o yes no r)=U Q from nth_encode _ _ (by simp)]
  simp [U,PCMTraceDims.ordinal_width]

theorem actions_exact (q Q o yes no:Nat) (r:Row):
    actions (input q Q o yes no r)=blocks (beBits 2) r.actions:=by
  unfold actions actionFields
  rw [show nth 5 (input q Q o yes no r)=PCMRecordCanonical.codeRecord q r from nth_encode _ _ (by simp)]
  unfold PCMRecordCanonical.codeRecord
  rw [show tail (encode (beBits (width q) r.dest::r.actions.map (beBits 2)))=encode (r.actions.map (beBits 2)) from
    tail_pairEncode _ _]
  rw [PCMFlattenFull.flatten_encoded]
  rfl

/-- Exact relocated physical row. Destination width is the new
literal code width; action bits remain those of the original row. -/
theorem relocateRow_exact (q Q o yes no:Nat) (r:Row) (hr:r.dest≤q+1)
    (ht:mappedDest q o yes no r.dest≤Q+1):
    relocateRow (input q Q o yes no r)=
      rowBits .decision Q ⟨mappedDest q o yes no r.dest,r.actions⟩:=by
  unfold relocateRow targetBits
  rw [target_exact _ _ _ _ _ _ hr]
  have hw:=width_exact q Q o yes no r
  have hh: (U (mappedDest q o yes no r.dest)).length<2^(totalWidth (input q Q o yes no r)).length:=by
    rw [hw]
    simp only [U,List.length_replicate]
    exact ht.trans_lt (width_bound Q)
  rw [padded_beBits _ _ hh,hw,actions_exact]
  simp [rowBits,U]

#print axioms dest_rep
#print axioms target_rep
#print axioms targetBits_rep
#print axioms relocateRow_rep
#print axioms dest_exact
#print axioms target_exact
#print axioms width_exact
#print axioms actions_exact
#print axioms relocateRow_exact
end
end ATG.PaperII.ControllerRelocateRow
