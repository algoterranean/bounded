import PaperIIPCMFullDecode
import PaperIRawFirstTerminal
namespace PaperI.RawSearchDecisionCompiler
open ATG.PaperII PaperI.Native
open PCMKernelClosure PCMClocked PCMEnum
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
theorem sourceDecisionBit (P : PCMDecisionFull.Spec) (e : Nat) (F : Bits) :
    decisionValue (PCMFullClockWrapper.routine P e) (mark F)=
      ((PCMSimulatedPrefix.srcRun P F ((F.length+2)^(e+1)) ((F.length+2)^(e+1))).state==P.q) := by
  have hp:=ATG.PaperII.Loader.serialize_exact .decision (PCMDecisionFull.code P) (PCMDecisionFull.code_legal P)
  unfold decisionValue actualLast PCMFullClockWrapper.routine Routine.degree
  rw [hp]
  simp only [List.length_replicate,unmark_mark,Bind.bind,Option.bind]
  unfold PCMSimulatedPrefix.srcRun
  rw [PCMCutoff.iter_chain]
  rfl

/-- Every clocked Boolean routine can be turned into a *genuine always
terminating* native code of a fixed polynomial degree. It returns YES
exactly when the old inclusive routine returned true, otherwise NO. -/
theorem total_decision_of_routine (r : Routine) :
    ∃ E : Bits,∃ C : Code,∃ d : Nat,0<d ∧ parseMarked .decision E=some C ∧
      ∀ F : Bits,∃ t cs,t≤(F.length+2)^d ∧ firstTerminalRows .decision C F t cs ∧
        (cs.getD t (initial .decision (some C) t)).state=
          (if decisionValue r (mark F) then C.q else C.q+1) := by
  obtain ⟨P,e,hP⟩:=PCMFullDecode.routine_wrapper r
  let d:=e+1
  let Q:=PCMFullClockWrapper.spec P d
  let C:=PCMDecisionFull.code Q
  let R:=PCMFullClockWrapper.routine Q (2*d+12)
  have hparse:parseMarked .decision R.code=some C :=
    ATG.PaperII.Loader.serialize_exact _ _ (PCMDecisionFull.code_legal Q)
  refine ⟨R.code,C,2*d+13,by omega,hparse,?_⟩
  intro F
  let b:=F.length+2
  let L:=b^d
  let T:=b^(2*d+13)
  obtain ⟨hcap,hbound⟩:=PCMFullClockWrapper.wrapper_bound b d (by dsimp [b];omega)
  obtain ⟨t,c,ht,hr,hv⟩:=PCMFullClockWrapper.full_run P d F T hcap
  let v:=((PCMSimulatedPrefix.srcRun P F L L).state==P.q)
  have hterm:c.state=(if v then C.q else C.q+1):=hv
  have htT:t≤T:=ht.trans hbound
  have hval:decisionValue (PCMFullClockWrapper.routine P e) (mark F)=v := sourceDecisionBit P e F
  have hvr:decisionValue r (mark F)=v:=(hP F).symm.trans ((PCMFullClockWrapper.clock_preserving P e F).trans hval)
  obtain ⟨j,cs,hj,hfirst,hfinal⟩:=extractFirst C R.code F T t v hparse htT (by have he : PCMCutoff.iter (step .decision (some C) F) (initial .decision (some C) T) t=c:=hr;rw [he];exact hterm)
  exact ⟨j,cs,hj.trans htT,hfirst,by rw [hvr];exact hfinal⟩

#print axioms sourceDecisionBit
#print axioms total_decision_of_routine
end
end PaperI.RawSearchDecisionCompiler
