import PNP.TM.FramedSourceLoop
import PNP.TM.CleanTransducer

/-! The physical counted source loop when body contracts identify complete
tapes up to trailing blanks. Every continuation executes on the actual tape;
canonical tapes are only used to transfer proved runs by tape equivalence. -/
namespace PNP.TM.FramedSourceLoopEquiv

open SegmentScan FramedOutput FramedFor RemoteUnaryAppend FramedSourceLoop Tape

/-- Transfer a segment with arbitrary starting and ending control states. -/
theorem transfer (M : TM n) (state finalState : MachineState n) {input canonical output : Tape}
    {k : Nat} (he : TapeEquiv input canonical)
    (hr : steps M ⟨state,canonical⟩ k=⟨finalState,output⟩) :
    ∃ actual, steps M ⟨state,input⟩ k=⟨finalState,actual⟩ ∧ TapeEquiv actual output := by
  have ht := steps_TapeEquiv M state he k
  rw [hr] at ht
  refine ⟨_,?_,ht.2⟩
  have hs : (steps M ⟨state,input⟩ k).state=finalState := ht.1
  rw [← hs]

theorem loop_run (M : TM n) (data : Nat → List Symbol) (used count budget : Nat) (left : List Symbol)
    (hbody : ∀ i, i<count → ∀ frame,
      ∃ k, k+2*count+4≤budget ∧ ∃ actual,
        steps M ⟨.running M.start,marked (data i) frame⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (marked (data (i+1)) frame)) :
    ∃ k, k≤count*budget+1 ∧ ∃ actual,
      steps (controller M) ⟨.running (control 0),FramedSourceLoop.cursorTape used count (data 0) left⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (marked (data count) (innerFrame (used+count) left)) := by
  induction count generalizing used data with
  | zero =>
    refine ⟨1,by simp,marked (data 0) (innerFrame used left),?_,?_⟩
    · simp [steps,step,FramedSourceLoop.cursorTape,marked,controller_control_transition,fromRight,Tape.read,Tape.write,applyMove]
    · simpa only [Nat.add_zero] using TapeEquiv.refl (marked (data 0) (innerFrame used left))
  | succ count ih =>
    obtain ⟨a,ha,bodyOut,ht,heq⟩ := hbody 0 (by omega) (holeFrame used count left)
    obtain ⟨b,hb,hu⟩ := Subroutine.bounded_run M (controller M) embed resume
      (controller_embedded_transition M) _ _ _ .accept ht
    obtain ⟨restored,hrestore,hrestEq⟩ := transfer (controller M) (.running (control 2)) (.running (control 0)) heq
      (FramedSourceLoop.restore M used count (data 1) left)
    have hfirst := FramedOutput.chain (FramedOutput.chain (FramedSourceLoop.enter M used count (data 0) left) hu) hrestore
    obtain ⟨c,hc,canonicalOut,hv,hout⟩ := ih (fun i => data (i+1)) (used+1) (by
      intro i hi frame
      obtain ⟨k,hk,actual,hr,he⟩ := hbody (i+1) (by omega) frame
      exact ⟨k,by omega,actual,hr,he⟩)
    obtain ⟨actual,hactual,hphysical⟩ := transfer (controller M) (.running (control 0)) (.halted .accept) hrestEq hv
    refine ⟨count+2+b+(count+2)+c,?_,actual,?_,?_⟩
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · exact FramedOutput.chain hfirst hactual
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hphysical.trans hout

theorem run (M : TM n) (data : Nat → List Symbol) (count bodyBudget : Nat) (left : List Symbol)
    (hbody : ∀ i, i<count → ∀ frame,
      ∃ k, k≤bodyBudget ∧ ∃ actual,
        steps M ⟨.running M.start,marked (data i) frame⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (marked (data (i+1)) frame)) :
    ∃ k, k≤count*(bodyBudget+2*count+4)+2 ∧ ∃ actual,
      steps (controller M) ⟨.running (controller M).start,FramedSourceLoop.inputTape count (data 0) left⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (marked (data count) (innerFrame count left)) := by
  have hs : steps (controller M) ⟨.running (controller M).start,FramedSourceLoop.inputTape count (data 0) left⟩ 1=
      ⟨.running (control 0),FramedSourceLoop.cursorTape 0 count (data 0) left⟩ := by
    exact step_right (controller M) (control 4) .mark .mark (.running (control 0)) left
      (List.replicate count .one++ .mark::data 0) (by rw [controller_control_transition])
  obtain ⟨k,hk,actual,ht,heq⟩ := loop_run M data 0 count (bodyBudget+2*count+4) left (by
    intro i hi frame
    obtain ⟨j,hj,out,hr,he⟩ := hbody i hi frame
    exact ⟨j,by omega,out,hr,he⟩)
  exact ⟨1+k,by omega,actual,FramedOutput.chain hs ht,by simpa only [Nat.zero_add] using heq⟩

end PNP.TM.FramedSourceLoopEquiv
