import PaperIIControllerTwoClockAddress

/-! Exact actual native argument assembly for the bounded two-clock code
constructor's timer, handoff and three relocated phase row emitters. -/
set_option maxHeartbeats 400000
namespace ATG.PaperII.ControllerTwoClockPhaseArgs
open PaperI.Native Loader PCMKernelClosure PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerTwoClockAddress ConePack
open CanonicalClockNative (U)

def timerArg : WF := packFields [newQ,state,scanA,scanW,scanV]
theorem timerArg_rep : WRep timerArg := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact newQ_rep
  · exact state_rep
  · exact scanA_rep
  · exact scanW_rep
  · exact scanV_rep

theorem timerArg_exact (P:Source)(d i:Nat) :
    timerArg (input P d i) =
      ControllerPolynomialClockTable.input (PCMTwoClockWrapper.q P d) (i/972) (i%972/243) (i%243/81) (i%81/27) := by
  simp only [timerArg,packFields,List.map_cons,List.map_nil,newQ_exact,state_exact,scanA_exact,scanW_exact,scanV_exact]
  rfl

def handoffArg : WF := packFields [newQ,degree,scanW,scanV]
theorem handoffArg_rep : WRep handoffArg := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact newQ_rep
  · exact degree_rep
  · exact scanW_rep
  · exact scanV_rep

theorem handoffArg_exact (P:Source)(d i:Nat) :
    handoffArg (input P d i) =
      ControllerTwoClockHandoff.input (PCMTwoClockWrapper.q P d) d (i%243/81) (i%81/27) := by
  simp only [handoffArg,packFields,List.map_cons,List.map_nil,newQ_exact,degree_exact,scanW_exact,scanV_exact]
  rfl

def phaseArg (D o:WF) : WF := packFields [D,newQ,o,localState o,scanA,scanW,scanV,swapFlag]
theorem phaseArg_rep (D o:WF)(hD:WRep D)(ho:WRep o) : WRep (phaseArg D o) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hD
  · exact newQ_rep
  · exact ho
  · exact localState_rep _ ho
  · exact scanA_rep
  · exact scanW_rep
  · exact scanV_rep
  · exact swapFlag_rep

theorem phaseArg_exact (P:Source)(d i o:Nat)(D off:WF)(C:Code)
    (hD:D (input P d i)=markedCode .decision C)
    (ho:off (input P d i)=U o)(hs : o ≤ i / 972) :
    phaseArg D off (input P d i)=
      ControllerTwoClockRelocate.input C (PCMTwoClockWrapper.q P d) o (i/972-o)
        (i%972/243) (i%243/81) (i%81/27) (PCMTwoClockWrapper.swap d) := by
  simp only [phaseArg,packFields,List.map_cons,List.map_nil,hD,newQ_exact,ho,
    localState_exact P d i o off ho hs,scanA_exact,scanW_exact,scanV_exact,swapFlag_exact]
  rfl

#print axioms timerArg_rep
#print axioms timerArg_exact
#print axioms handoffArg_rep
#print axioms handoffArg_exact
#print axioms phaseArg_rep
#print axioms phaseArg_exact
end ATG.PaperII.ControllerTwoClockPhaseArgs
