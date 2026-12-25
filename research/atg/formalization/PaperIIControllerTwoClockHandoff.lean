import PaperIIControllerTwoClockRelocate
import PaperIIControllerPolynomialClockTable

/-! Actual singular timer→packed-machine handoff row, including the
real role-dependent physical head move and unchanged scanned payload. -/
set_option maxHeartbeats 400000
namespace ATG.PaperII.ControllerTwoClockHandoff
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerUnaryDivision PCMRecordHeadStep ConePack
open CanonicalClockNative (U)
open ControllerStripNative (flattenFields flattenFields_rep flattenFields_exact value value_rep)

def input (Q d w v:Nat):Word:=encode [U Q,U d,U w,U v]
def dest:WF:=plus (times (nth 1) (num 5)) (num 4)
theorem dest_rep:WRep dest:=plus_rep _ _ (times_rep _ _ (nth_rep _) (num_rep _)) (num_rep _)
def sw:Word→Bool:=eq (mod 2 (nth 1)) (num 0)
theorem sw_rep:BRep sw:=eq_rep _ _ (mod_rep _ _ (nth_rep _)) (num_rep _)
def destBits:WF:=binary dest (widthOf (nth 0))
theorem destBits_rep:WRep destBits:=binary_rep _ _ dest_rep (widthOf_rep _ (nth_rep 0))
def work (i:Nat):WF:=binary (nth i) (num 2)
theorem work_rep (i:Nat):WRep (work i):=binary_rep _ _ (nth_rep i) (num_rep 2)
def m1:WF:=sel sw (value 1) (value 0)
theorem m1_rep:WRep m1:=sel_rep _ _ _ sw_rep (value_rep _) (value_rep _)
def m2:WF:=sel sw (value 0) (value 1)
theorem m2_rep:WRep m2:=sel_rep _ _ _ sw_rep (value_rep _) (value_rep _)
def emit:WF:=flattenFields [destBits,work 2,work 3,value 0,value 0,value 0,value 1,m1,m2,value 1,value 1,value 1]
theorem emit_rep:WRep emit:=by
  apply flattenFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact destBits_rep
  · exact work_rep 2
  · exact work_rep 3
  · exact value_rep 0
  · exact value_rep 0
  · exact value_rep 0
  · exact value_rep 1
  · exact m1_rep
  · exact m2_rep
  · exact value_rep 1
  · exact value_rep 1
  · exact value_rep 1

theorem emit_exact (P:PCMTwoClockWrapper.Source)(d a w v:Nat)(hw:w<3)(hv:v<3):
    emit (input (PCMTwoClockWrapper.q P d) d w v)=
      rowBits .decision (PCMTwoClockWrapper.q P d)
        (PCMDecisionTwin.row (PCMTwoClockWrapper.spec P d) (PCMTwoClockWrapper.timerEnd d) a w v):=by
  let Q:=PCMTwoClockWrapper.q P d
  let z:=input Q d w v
  have h0:nth 0 z=U Q:=nth_encode _ _ (by simp)
  have hD:nth 1 z=U d:=nth_encode _ _ (by simp)
  have hW:nth 2 z=U w:=nth_encode _ _ (by simp)
  have hV:nth 3 z=U v:=nth_encode _ _ (by simp)
  have hDest:dest z=U (PCMTwoClockWrapper.initO d+1):=by
    rw [dest,plus,times_U,hD]
    simp only [num,U,List.length_replicate,←List.replicate_add]
    have hNum:d*5+4=PCMTwoClockWrapper.initO d+1:=by
      change d*5+4=(2+5*d+0)+1+1
      omega
    rw [hNum]
  have hWidth:(widthOf (nth 0) z).length=width Q:=by rw [widthOf_len,h0];simp [U]
  have hBound:PCMTwoClockWrapper.initO d+1≤Q+1:=by
    apply Nat.succ_le_succ
    exact (Nat.le_add_right (PCMTwoClockWrapper.initO d) PCMInitPacked.spec.q).trans
      ((Nat.le_add_right (PCMTwoClockWrapper.backO d) PCMRewindTwin.spec.q).trans
      (Nat.le_add_right (PCMTwoClockWrapper.simO d) (PCMTimedSimulator.spec P).q))
  have hDB:destBits z=beBits (width Q) (PCMTwoClockWrapper.initO d+1):=by
    rw [destBits,binary_exact _ _ _ (by rw [hDest,hWidth];simp only [U,List.length_replicate];exact hBound.trans_lt (width_bound Q)),hDest,hWidth]
    simp [U]
  have hAct (i n:Nat)(h:nth i z=U n)(hn:n<3):work i z=beBits 2 n:=by
    rw [work,binary_exact _ _ _ (by rw [h];simp [num,U];omega),h];simp [num,U]
  have hSwap:sw z=PCMTwoClockWrapper.swap d:=by
    unfold sw PCMTwoClockWrapper.swap
    apply ControllerPolynomialClockRows.test_exact
    rw [mod,hD,modConst_exact _ _ (by decide)]
    simp [U]
  change emit z=_
  rw [emit,flattenFields_exact]
  simp only [List.map_cons,List.map_nil,hDB,hAct 2 w hW hw,hAct 3 v hV hv,m1,m2,sel,hSwap,value,
    PCMDecisionTwin.row,PCMTwoClockWrapper.spec,PCMTwoClockWrapper.action,Nat.lt_irrefl,if_false,if_true]
  cases hs:PCMTwoClockWrapper.swap d <;> simp [hs,rowBits,blocks,Q]

#print axioms dest_rep
#print axioms sw_rep
#print axioms emit_rep
#print axioms emit_exact
end ATG.PaperII.ControllerTwoClockHandoff
