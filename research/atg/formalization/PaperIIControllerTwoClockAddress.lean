import PaperIIControllerTwoClockHandoff
import PaperIIControllerRelocateBlock
import PaperIIPCMRecordSlices

/-! True bounded controller-state and scan-address decomposition of the
two-clock wrapper. Context carries the actual legal timed donor code
and the supplied unary ordinary exponent. No runtime is evaluated. -/
set_option maxHeartbeats 450000
namespace ATG.PaperII.ControllerTwoClockAddress
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerUnaryDivision PCMRecordHeadStep ConePack PCMRecordSlices
open CanonicalClockNative (U)
abbrev Source := PCMTwoClockWrapper.Source

def timedCode (P:Source):Code:=PCMDecisionTwin.code (PCMTimedSimulator.spec P)
def ctx (P:Source)(d:Nat):Word:=encode [markedCode .decision (timedCode P),U d]
def input (P:Source)(d i:Nat):Word:=pairRaw (U i) (ctx P d)
def donor:WF:=fun w=>nth 0 (right w)
theorem donor_rep:WRep donor:=wordComp (nth 0) right (nth_rep _) PCMRight.right_rep
def degree:WF:=fun w=>nth 1 (right w)
theorem degree_rep:WRep degree:=wordComp (nth 1) right (nth_rep _) PCMRight.right_rep
def timedQ:WF:=fun w=>PCMCodeShape.qWord (donor w)
theorem timedQ_rep:WRep timedQ:=wordComp PCMCodeShape.qWord donor PCMCodeShape.qWord_rep donor_rep
def timer:WF:=plus (num 2) (times (num 5) degree)
theorem timer_rep:WRep timer:=plus_rep _ _ (num_rep _) (times_rep _ _ (num_rep _) degree_rep)
def initO:WF:=plus timer (num 1)
theorem initO_rep:WRep initO:=plus_rep _ _ timer_rep (num_rep _)
def backO:WF:=plus initO (num PCMInitPacked.spec.q)
theorem backO_rep:WRep backO:=plus_rep _ _ initO_rep (num_rep _)
def simO:WF:=plus backO (num PCMRewindTwin.spec.q)
theorem simO_rep:WRep simO:=plus_rep _ _ backO_rep (num_rep _)
def newQ:WF:=plus simO timedQ
theorem newQ_rep:WRep newQ:=plus_rep _ _ simO_rep timedQ_rep
def state:WF:=div 972 left
theorem state_rep:WRep state:=div_rep _ _ PCMLeft.left_rep
def scanA:WF:=div 243 (mod 972 left)
def scanW:WF:=div 81 (mod 243 left)
def scanV:WF:=div 27 (mod 81 left)
theorem scanA_rep:WRep scanA:=div_rep _ _ (mod_rep _ _ PCMLeft.left_rep)
theorem scanW_rep:WRep scanW:=div_rep _ _ (mod_rep _ _ PCMLeft.left_rep)
theorem scanV_rep:WRep scanV:=div_rep _ _ (mod_rep _ _ PCMLeft.left_rep)
def swapTest:Word→Bool:=eq (mod 2 degree) (num 0)
theorem swapTest_rep:BRep swapTest:=eq_rep _ _ (mod_rep _ _ degree_rep) (num_rep _)
def swapFlag:WF:=sel swapTest (num 1) (num 0)
theorem swapFlag_rep:WRep swapFlag:=sel_rep _ _ _ swapTest_rep (num_rep _) (num_rep _)
def timerTest:Word→Bool:=lt state timer
theorem timerTest_rep:BRep timerTest:=lt_rep _ _ state_rep timer_rep
def handoffTest:Word→Bool:=eq state timer
theorem handoffTest_rep:BRep handoffTest:=eq_rep _ _ state_rep timer_rep
def initTest:Word→Bool:=lt state backO
theorem initTest_rep:BRep initTest:=lt_rep _ _ state_rep backO_rep
def backTest:Word→Bool:=lt state simO
theorem backTest_rep:BRep backTest:=lt_rep _ _ state_rep simO_rep
def localState (offset:WF):WF:=dropBy offset state
theorem localState_rep (offset:WF)(h:WRep offset):WRep (localState offset):=dropBy_rep _ _ h state_rep

theorem donor_exact (P:Source)(d i:Nat):donor (input P d i)=markedCode .decision (timedCode P):=by
  rw [donor,input,right_pair]
  exact nth_encode _ _ (by simp)
theorem degree_exact (P:Source)(d i:Nat):degree (input P d i)=U d:=by
  rw [degree,input,right_pair]
  exact nth_encode _ _ (by simp)
theorem timedQ_exact (P:Source)(d i:Nat):timedQ (input P d i)=U (PCMTimedSimulator.spec P).q:=by
  rw [timedQ,donor_exact]
  exact ControllerRelocateBlock.qWord_exact _ (PCMDecisionTwin.code_legal _)
theorem timer_exact (P:Source)(d i:Nat):timer (input P d i)=U (PCMTwoClockWrapper.timerEnd d):=by
  unfold timer
  change plus (num 2) (times (num 5) degree) (input P d i)=U (2+5*d+0)
  rw [Nat.add_zero]
  exact plus_U _ _ _ 2 (5*d) rfl (by rw [times_U,degree_exact];simp [num,U])
theorem initO_exact (P:Source)(d i:Nat):initO (input P d i)=U (PCMTwoClockWrapper.initO d):=
  plus_U _ _ _ _ _ (timer_exact ..) rfl
theorem backO_exact (P:Source)(d i:Nat):backO (input P d i)=U (PCMTwoClockWrapper.backO d):=
  plus_U _ _ _ _ _ (initO_exact ..) rfl
theorem simO_exact (P:Source)(d i:Nat):simO (input P d i)=U (PCMTwoClockWrapper.simO d):=
  plus_U _ _ _ _ _ (backO_exact ..) rfl
theorem newQ_exact (P:Source)(d i:Nat):newQ (input P d i)=U (PCMTwoClockWrapper.q P d):=
  plus_U _ _ _ _ _ (simO_exact ..) (timedQ_exact ..)
theorem state_exact (P:Source)(d i:Nat):state (input P d i)=U (i/972):=by
  rw [state,div,input,left_pair,divConst_exact _ _ (by decide)]
  simp [U]
theorem scanA_exact (P:Source)(d i:Nat):scanA (input P d i)=U (i%972/243):=by
  rw [scanA,div,mod,input,left_pair,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem scanW_exact (P:Source)(d i:Nat):scanW (input P d i)=U (i%243/81):=by
  rw [scanW,div,mod,input,left_pair,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem scanV_exact (P:Source)(d i:Nat):scanV (input P d i)=U (i%81/27):=by
  rw [scanV,div,mod,input,left_pair,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem swapTest_exact (P:Source)(d i:Nat):swapTest (input P d i)=PCMTwoClockWrapper.swap d:=by
  unfold swapTest PCMTwoClockWrapper.swap
  apply ControllerPolynomialClockRows.test_exact
  rw [mod,degree_exact,modConst_exact _ _ (by decide)]
  simp [U]
theorem swapFlag_exact (P:Source)(d i:Nat):swapFlag (input P d i)=U (if PCMTwoClockWrapper.swap d then 1 else 0):=by
  rw [swapFlag,sel,swapTest_exact]
  cases PCMTwoClockWrapper.swap d <;> rfl
theorem timerTest_exact (P:Source)(d i:Nat):timerTest (input P d i)=true↔i/972<PCMTwoClockWrapper.timerEnd d:=by
  rw [timerTest,lt,PCMNativeUnpair1065.less_exact,state_exact,timer_exact]
  simp [U]
theorem handoffTest_exact (P:Source)(d i:Nat):handoffTest (input P d i)=true↔i/972=PCMTwoClockWrapper.timerEnd d:=by
  rw [handoffTest,eq,PCMRecordHeadStep.eqW_exact,state_exact,timer_exact]
  simp [U]
theorem initTest_exact (P:Source)(d i:Nat):initTest (input P d i)=true↔i/972<PCMTwoClockWrapper.backO d:=by
  rw [initTest,lt,PCMNativeUnpair1065.less_exact,state_exact,backO_exact]
  simp [U]
theorem backTest_exact (P:Source)(d i:Nat):backTest (input P d i)=true↔i/972<PCMTwoClockWrapper.simO d:=by
  rw [backTest,lt,PCMNativeUnpair1065.less_exact,state_exact,simO_exact]
  simp [U]
theorem localState_exact (P:Source)(d i o:Nat)(offset:WF)(ho:offset (input P d i)=U o)(h : o ≤ i / 972):
    localState offset (input P d i)=U (i/972-o):=by
  rw [localState,dropBy_exact _ _ _ (by rw [ho,state_exact];simpa [U] using h),ho,state_exact]
  simp [U,List.drop_replicate]

theorem scan_bounds (i:Nat):i%972/243<4∧i%243/81<3∧i%81/27<3:=by omega
theorem init_bounds (P:Source)(d s:Nat)(h:s<PCMTwoClockWrapper.backO d)
    (h0:PCMTwoClockWrapper.timerEnd d<s):
    PCMTwoClockWrapper.initO d≤s∧s-PCMTwoClockWrapper.initO d<PCMInitPacked.spec.q∧
    PCMTwoClockWrapper.initO d+PCMInitPacked.spec.q≤PCMTwoClockWrapper.q P d:=by
  have he:PCMTwoClockWrapper.initO d=PCMTwoClockWrapper.timerEnd d+1:=rfl
  have hb:PCMTwoClockWrapper.backO d=PCMTwoClockWrapper.initO d+PCMInitPacked.spec.q:=rfl
  have hq:PCMTwoClockWrapper.backO d≤PCMTwoClockWrapper.q P d:=
    (Nat.le_add_right (PCMTwoClockWrapper.backO d) PCMRewindTwin.spec.q).trans
      (Nat.le_add_right (PCMTwoClockWrapper.simO d) (PCMTimedSimulator.spec P).q)
  omega
theorem back_bounds (P:Source)(d s:Nat)(h:s<PCMTwoClockWrapper.simO d)
    (h0:PCMTwoClockWrapper.backO d≤s):
    PCMTwoClockWrapper.backO d≤s∧s-PCMTwoClockWrapper.backO d<PCMRewindTwin.spec.q∧
    PCMTwoClockWrapper.backO d+PCMRewindTwin.spec.q≤PCMTwoClockWrapper.q P d:=by
  have he:PCMTwoClockWrapper.simO d=PCMTwoClockWrapper.backO d+PCMRewindTwin.spec.q:=rfl
  have hq:PCMTwoClockWrapper.simO d≤PCMTwoClockWrapper.q P d:=
    Nat.le_add_right _ _
  omega
theorem sim_bounds (P:Source)(d s:Nat)(h:s<PCMTwoClockWrapper.q P d)
    (h0:PCMTwoClockWrapper.simO d≤s):
    PCMTwoClockWrapper.simO d≤s∧s-PCMTwoClockWrapper.simO d<(PCMTimedSimulator.spec P).q∧
    PCMTwoClockWrapper.simO d+(PCMTimedSimulator.spec P).q≤PCMTwoClockWrapper.q P d:=by
  have he:PCMTwoClockWrapper.q P d=PCMTwoClockWrapper.simO d+(PCMTimedSimulator.spec P).q:=rfl
  omega

#print axioms donor_rep
#print axioms newQ_rep
#print axioms state_rep
#print axioms scanA_rep
#print axioms scanW_rep
#print axioms scanV_rep
#print axioms swapFlag_rep
#print axioms timerTest_rep
#print axioms handoffTest_rep
#print axioms initTest_rep
#print axioms backTest_rep
#print axioms localState_rep
#print axioms donor_exact
#print axioms degree_exact
#print axioms timedQ_exact
#print axioms timer_exact
#print axioms initO_exact
#print axioms backO_exact
#print axioms simO_exact
#print axioms newQ_exact
#print axioms state_exact
#print axioms scanA_exact
#print axioms scanW_exact
#print axioms scanV_exact
#print axioms swapTest_exact
#print axioms swapFlag_exact
#print axioms timerTest_exact
#print axioms handoffTest_exact
#print axioms initTest_exact
#print axioms backTest_exact
#print axioms localState_exact
#print axioms scan_bounds
#print axioms init_bounds
#print axioms back_bounds
#print axioms sim_bounds
end ATG.PaperII.ControllerTwoClockAddress
