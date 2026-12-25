import PaperIIControllerTwoClockPhaseArgs

/-! Full literal two-clock decision wrapper serializer. Each row of the
actual original controller is emitted by its native timer, handoff, or
one of three genuine source donor phases; the ordinary degree and
exact code size determine the physical table. -/
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
namespace ATG.PaperII.ControllerTwoClockTable
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerTwoClockAddress ControllerTwoClockPhaseArgs
open CanonicalClockNative (U)
open ConePack PCMPermitTableAlgebra PCMRecordHeadStep

abbrev ctx:=ControllerTwoClockAddress.ctx

def timerRow:WF:=fun w=>ControllerPolynomialClockTable.emit (timerArg w)
theorem timerRow_rep:WRep timerRow:=wordComp ControllerPolynomialClockTable.emit timerArg
  ControllerPolynomialClockTable.emit_rep timerArg_rep
def handoffRow:WF:=fun w=>ControllerTwoClockHandoff.emit (handoffArg w)
theorem handoffRow_rep:WRep handoffRow:=wordComp ControllerTwoClockHandoff.emit handoffArg
  ControllerTwoClockHandoff.emit_rep handoffArg_rep
def initD:WF:=fun _=>markedCode .decision (PCMDecisionTwin.code PCMInitPacked.spec)
theorem initD_rep:WRep initD:=ProducerBasic.const_rep _
def backD:WF:=fun _=>markedCode .decision (PCMDecisionTwin.code PCMRewindTwin.spec)
theorem backD_rep:WRep backD:=ProducerBasic.const_rep _
def phaseRow (D o:WF):WF:=fun w=>ControllerTwoClockRelocate.emit (phaseArg D o w)
theorem phaseRow_rep (D o:WF)(hD:WRep D)(ho:WRep o):WRep (phaseRow D o):=
  wordComp ControllerTwoClockRelocate.emit (phaseArg D o) ControllerTwoClockRelocate.emit_rep (phaseArg_rep _ _ hD ho)
def row:WF:=sel timerTest timerRow (sel handoffTest handoffRow
  (sel initTest (phaseRow initD initO)
    (sel backTest (phaseRow backD backO) (phaseRow donor simO))))
theorem row_rep:WRep row:=sel_rep _ _ _ timerTest_rep timerRow_rep
  (sel_rep _ _ _ handoffTest_rep handoffRow_rep
    (sel_rep _ _ _ initTest_rep (phaseRow_rep _ _ initD_rep initO_rep)
      (sel_rep _ _ _ backTest_rep (phaseRow_rep _ _ backD_rep backO_rep) (phaseRow_rep _ _ donor_rep simO_rep))))

theorem timerRow_exact (P:Source)(d i:Nat)(h:i / 972 < PCMTwoClockWrapper.timerEnd d):
    timerRow (input P d i)=rowBits .decision (PCMTwoClockWrapper.q P d)
      (PCMDecisionTwin.row (PCMTwoClockWrapper.spec P d) (i / 972) (i%972/243) (i%243/81) (i%81/27)):=by
  rw [timerRow,timerArg_exact]
  obtain ⟨ha,hw,hv⟩:=scan_bounds i
  exact ControllerPolynomialClockTable.timerRow_exact _ _ _ _ _ _ h ha hw hv

theorem handoffRow_exact (P:Source)(d i:Nat)(h:i / 972 = PCMTwoClockWrapper.timerEnd d):
    handoffRow (input P d i)=rowBits .decision (PCMTwoClockWrapper.q P d)
      (PCMDecisionTwin.row (PCMTwoClockWrapper.spec P d) (i / 972) (i%972/243) (i%243/81) (i%81/27)):=by
  rw [handoffRow,handoffArg_exact,h]
  obtain ⟨_,hw,hv⟩:=scan_bounds i
  exact ControllerTwoClockHandoff.emit_exact _ _ _ _ _ hw hv

theorem phaseRow_exact (P:Source)(d i o:Nat)(D off:WF)(S:PCMDecisionTwin.Spec)
    (hD:D (input P d i)=markedCode .decision (PCMDecisionTwin.code S))
    (ho:off (input P d i)=U o)(hs:o ≤ i / 972)(hL:i / 972 - o<S.q)(hQ:o+S.q≤PCMTwoClockWrapper.q P d):
    phaseRow D off (input P d i)=rowBits .decision (PCMTwoClockWrapper.q P d)
      (let r:=PCMTwoClockWrapper.phase (PCMTwoClockWrapper.swap d) S o (i / 972 - o)
        (i%972/243) (i%243/81) (i%81/27)
       ⟨r.dest,[r.write,r.write2,0,0,0,r.inputMove,r.workMove,r.workMove2,1,1,1]⟩):=by
  rw [phaseRow,phaseArg_exact _ _ _ _ _ _ _ hD ho hs]
  obtain ⟨ha,hw,hv⟩:=scan_bounds i
  exact ControllerTwoClockRelocate.emit_exact _ _ _ _ _ _ _ _ hL ha hw hv hQ

theorem initRow_exact (P:Source)(d i:Nat)
    (hT:PCMTwoClockWrapper.timerEnd d < i / 972)(hB:i / 972 < PCMTwoClockWrapper.backO d):
    phaseRow initD initO (input P d i)=rowBits .decision (PCMTwoClockWrapper.q P d)
      (PCMDecisionTwin.row (PCMTwoClockWrapper.spec P d) (i / 972) (i%972/243) (i%243/81) (i%81/27)):=by
  obtain ⟨ho,hs,hq⟩:=init_bounds P d (i / 972) hB hT
  rw [phaseRow_exact P d i (PCMTwoClockWrapper.initO d) initD initO PCMInitPacked.spec rfl (initO_exact ..) ho hs hq]
  simp only [PCMDecisionTwin.row,PCMTwoClockWrapper.spec,PCMTwoClockWrapper.action,
    if_neg (by omega : ¬i / 972 < PCMTwoClockWrapper.timerEnd d),
    if_neg (by omega : ¬i / 972 = PCMTwoClockWrapper.timerEnd d),if_pos hB]

theorem backRow_exact (P:Source)(d i:Nat)
    (hT:PCMTwoClockWrapper.timerEnd d < i / 972)(hB:PCMTwoClockWrapper.backO d ≤ i / 972)
    (hS:i / 972 < PCMTwoClockWrapper.simO d):
    phaseRow backD backO (input P d i)=rowBits .decision (PCMTwoClockWrapper.q P d)
      (PCMDecisionTwin.row (PCMTwoClockWrapper.spec P d) (i / 972) (i%972/243) (i%243/81) (i%81/27)):=by
  obtain ⟨ho,hs,hq⟩:=back_bounds P d (i / 972) hS hB
  rw [phaseRow_exact P d i (PCMTwoClockWrapper.backO d) backD backO PCMRewindTwin.spec rfl (backO_exact ..) ho hs hq]
  simp only [PCMDecisionTwin.row,PCMTwoClockWrapper.spec,PCMTwoClockWrapper.action,
    if_neg (by omega : ¬i / 972 < PCMTwoClockWrapper.timerEnd d),
    if_neg (by omega : ¬i / 972 = PCMTwoClockWrapper.timerEnd d),
    if_neg (by omega : ¬i / 972 < PCMTwoClockWrapper.backO d),if_pos hS]

theorem simRow_exact (P:Source)(d i:Nat)
    (hT:PCMTwoClockWrapper.timerEnd d < i / 972)(hB:PCMTwoClockWrapper.backO d ≤ i / 972)
    (hS:PCMTwoClockWrapper.simO d ≤ i / 972)(hQ:i / 972 < PCMTwoClockWrapper.q P d):
    phaseRow donor simO (input P d i)=rowBits .decision (PCMTwoClockWrapper.q P d)
      (PCMDecisionTwin.row (PCMTwoClockWrapper.spec P d) (i / 972) (i%972/243) (i%243/81) (i%81/27)):=by
  obtain ⟨ho,hs,hq⟩:=sim_bounds P d (i / 972) hQ hS
  rw [phaseRow_exact P d i (PCMTwoClockWrapper.simO d) donor simO (PCMTimedSimulator.spec P)
    (donor_exact ..) (simO_exact ..) ho hs hq]
  simp only [PCMDecisionTwin.row,PCMTwoClockWrapper.spec,PCMTwoClockWrapper.action,
    if_neg (by omega : ¬i / 972 < PCMTwoClockWrapper.timerEnd d),
    if_neg (by omega : ¬i / 972 = PCMTwoClockWrapper.timerEnd d),
    if_neg (by omega : ¬i / 972 < PCMTwoClockWrapper.backO d),
    if_neg (by omega : ¬i / 972 < PCMTwoClockWrapper.simO d)]

theorem row_exact (P:Source)(d i:Nat)(hi:i<PCMTwoClockWrapper.q P d*972):
    row (input P d i)=rowBits .decision (PCMTwoClockWrapper.q P d)
      (PCMDecisionTwin.row (PCMTwoClockWrapper.spec P d) (i / 972) (i%972/243) ((i%972)%243/81) (i%81/27)):=by
  have hm:(i%972)%243/81=i%243/81:=by omega
  rw [hm]
  unfold row sel
  by_cases hT:i / 972 < PCMTwoClockWrapper.timerEnd d
  · rw [if_pos ((timerTest_exact _ _ _).mpr hT)]
    exact timerRow_exact P d i hT
  · rw [if_neg (fun h=>hT ((timerTest_exact _ _ _).mp h))]
    by_cases hH:i / 972 = PCMTwoClockWrapper.timerEnd d
    · rw [if_pos ((handoffTest_exact _ _ _).mpr hH)]
      exact handoffRow_exact P d i hH
    · rw [if_neg (fun h=>hH ((handoffTest_exact _ _ _).mp h))]
      have hOrd:PCMTwoClockWrapper.timerEnd d < i / 972:=by omega
      by_cases hB:i / 972 < PCMTwoClockWrapper.backO d
      · rw [if_pos ((initTest_exact _ _ _).mpr hB)]
        exact initRow_exact _ _ _ hOrd hB
      · rw [if_neg (fun h=>hB ((initTest_exact _ _ _).mp h))]
        by_cases hS:i / 972 < PCMTwoClockWrapper.simO d
        · rw [if_pos ((backTest_exact _ _ _).mpr hS)]
          exact backRow_exact _ _ _ hOrd (by omega) hS
        · rw [if_neg (fun h=>hS ((backTest_exact _ _ _).mp h))]
          exact simRow_exact _ _ _ hOrd (by omega) (by omega) (by omega)

def contextArg:WF:=fun w=>pairRaw [] w
theorem contextArg_rep:WRep contextArg:=PCMPairFull.pair _ _ (ProducerBasic.const_rep []) PCMIdentity.identity_rep
def contextQ:WF:=fun w=>newQ (contextArg w)
theorem contextQ_rep:WRep contextQ:=wordComp newQ contextArg newQ_rep contextArg_rep
theorem contextQ_exact (P:Source)(d:Nat):contextQ (ctx P d)=U (PCMTwoClockWrapper.q P d):=newQ_exact P d 0
def rowCount:WF:=times contextQ (num 972)
theorem rowCount_rep:WRep rowCount:=times_rep _ _ contextQ_rep (num_rep _)
def cap:WF:=dec rowCount
theorem cap_rep:WRep cap:=dec_rep _ rowCount_rep
theorem cap_exact (P:Source)(d:Nat):(cap (ctx P d)).length+1=PCMTwoClockWrapper.q P d*972:=by
  rw [cap,dec,rowCount,times_U,contextQ_exact]
  simp only [num,U,List.length_replicate,predWord_unary]
  have hp:0<PCMTwoClockWrapper.q P d:=(PCMTwoClockWrapper.spec P d).pos
  omega
def body:WF:=fun w=>PCMFlattenFull.flatten (tableOf row cap id w)
theorem body_rep:WRep body:=wordComp PCMFlattenFull.flatten (tableOf row cap id)
  PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _ row_rep cap_rep PCMIdentity.identity_rep)
theorem body_exact (P:Source)(d:Nat):body (ctx P d)=bodyBits .decision (PCMTwoClockWrapper.q P d)
    (PCMDecisionTwin.code (PCMTwoClockWrapper.spec P d)).rows:=by
  rw [body,tableOf_exact,cap_exact,PCMFlattenFull.flatten_encoded]
  unfold bodyBits blocks PCMDecisionTwin.code
  simp only [List.map_map,id_eq]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  exact row_exact P d i (List.mem_range.mp hi)
def header:WF:=plus contextQ (fun _=>[false])
theorem header_rep:WRep header:=plus_rep _ _ contextQ_rep (ProducerBasic.const_rep _)
def serialize:WF:=fun w=>mark (header w++body w)
theorem serialize_rep:WRep serialize:=
  wordComp mark (plus header body) PCMMarker.marker_rep (plus_rep _ _ header_rep body_rep)
theorem serialize_exact (P:Source)(d:Nat):
    serialize (ctx P d)=markedCode .decision (PCMDecisionTwin.code (PCMTwoClockWrapper.spec P d)):=by
  unfold serialize header plus markedCode
  rw [contextQ_exact,body_exact]
  simp only [U,PCMDecisionTwin.code,List.append_assoc,List.singleton_append]
  rfl

#print axioms row_rep
#print axioms timerRow_exact
#print axioms handoffRow_exact
#print axioms phaseRow_exact
#print axioms initRow_exact
#print axioms backRow_exact
#print axioms simRow_exact
#print axioms row_exact
#print axioms contextQ_exact
#print axioms cap_exact
#print axioms body_exact
#print axioms serialize_rep
#print axioms serialize_exact
end ATG.PaperII.ControllerTwoClockTable
