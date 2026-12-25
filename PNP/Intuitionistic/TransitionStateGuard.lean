import PNP.Intuitionistic.TransitionActionAdvance
import PNP.TM.UnaryFieldSubtract
import PNP.TM.FramedReset
import PNP.TM.WithCleanup

/-! A strict state-bound check on the retained context. Copy states into the
zero accumulator, subtract oldState, test positivity, then clear the scratch
and return to the master cursor on both outcomes. All capacity is restored. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionStateGuard

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open SegmentScan MarkedFieldOutput FixedFrameScan

def positive : TM 2 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,.mark,.right⟩
    | 1,.one => ⟨.halted .accept,.one,.left⟩
    | 1,.mark => ⟨.halted .reject,.mark,.left⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

theorem positive_run (index : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) :
    steps positive ⟨.running positive.start,FramedOutput.layout index word capacity left right⟩ 2 =
      ⟨.halted (if 0<index then .accept else .reject),FramedOutput.layout index word capacity left right⟩ := by
  cases index <;> rfl

def preceding (r : Registers) (master : BitString) (gap : Nat) :=
  [TransitionIndexSetup.span master gap]++unary (TransitionDecodedCycle.context r)
def contextTape (r : Registers) (master word : BitString) (gap capacity action index : Nat) (right : List Symbol) :=
  UnaryFieldOutput.tape (TransitionDecodedCycle.context r) index word capacity
    (frame [TransitionIndexSetup.span master gap] []) (TransitionIndexSetup.persistent action right)
def accumulatorTape (r : Registers) (master word : BitString) (gap capacity action index : Nat) (right : List Symbol) :=
  FramedOutput.layout index word capacity (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)

theorem context_length (r : Registers) : (TransitionDecodedCycle.context r).length=7 := rfl
theorem preceding_length (r : Registers) (master : BitString) (gap : Nat) : (preceding r master gap).length=8 := by
  simp only [preceding,List.length_append,List.length_cons,List.length_nil,unary_length,context_length]
theorem preceding_volume (r : Registers) (master : BitString) (gap : Nat) :
    volume (preceding r master gap)=master.length+gap+(TransitionDecodedCycle.context r).sum := by
  simp only [preceding,volume_append,volume_cons,unary_volume,TransitionIndexSetup.span,List.length_append,
    List.length_map,List.length_replicate,show volume []=0 by rfl,Nat.add_zero]
theorem preceding_clean (r : Registers) (master : BitString) (gap : Nat) : Clean (preceding r master gap) := by
  apply clean_append
  · intro f hf; have he := List.mem_singleton.mp hf; subst f; exact TransitionIndexSetup.span_clean master gap
  · exact unary_clean _

def loadStates : TM 41 := UnaryFieldArithmetic.access 7 ⟨2,by decide⟩
def subtractState : TM 42 := UnaryFieldSubtract.access 7 ⟨5,by decide⟩
def test : TM 10 := seq (rightMachine 7) positive
def subtractTest : TM 52 := seq subtractState test
def arithmetic : TM 93 := seq loadStates subtractTest
def atContext : TM 95 := seq (rightMachine 1) arithmetic
def source : TM 96 := seq TransitionActionAdvance.enter atContext
def returning : TM 18 := seq (backward 8) ThreeIndexSetup.exit
def cleanup : TM 32 := seq FramedReset.machine returning
def machine : TM 160 := WithCleanup.machine source cleanup

def sourceRuntime (r : Registers) (master word : BitString) (gap : Nat) :=
  UnaryFieldArithmetic.accessRuntime (TransitionDecodedCycle.context r) 2 0 word.length+
    UnaryFieldSubtract.accessRuntime (TransitionDecodedCycle.context r) 5 r.states word.length+
    master.length+gap+(TransitionDecodedCycle.context r).sum+13

theorem source_run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : r.states+1≤capacity) :
    ∃ k, k ≤ sourceRuntime r master word gap ∧
      steps source ⟨.running source.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted (if r.oldState<r.states then .accept else .reject),
          accumulatorTape r master word gap (capacity-(r.states-r.oldState)) action (r.states-r.oldState) right⟩ := by
  have hn : ∃ first later, TransitionIndexSetup.source r master word gap capacity action right=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hs⟩ := hn
  have hdata : data [TransitionIndexSetup.span master gap]
      (UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity (TransitionIndexSetup.persistent action right)) =
      TransitionIndexSetup.source r master word gap capacity action right := rfl
  have h0 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r master word gap capacity action right⟩ 1 =
      ⟨.halted .accept,tape [TransitionIndexSetup.span master gap]
        (UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity (TransitionIndexSetup.persistent action right)) []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,tape,hdata,hs] using
      TransitionActionAdvance.enter_run first later []
  have h1 := inward_run (TransitionIndexSetup.span master gap)
    (UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity (TransitionIndexSetup.persistent action right)) []
    (TransitionIndexSetup.span_clean master gap)
  obtain ⟨a,ha,h2⟩ := UnaryFieldArithmetic.access_run (TransitionDecodedCycle.context r) (⟨2,by decide⟩ : Fin 7) 0 word
    (capacity-r.states-1) (frame [TransitionIndexSetup.span master gap] []) (TransitionIndexSetup.persistent action right) (context_length r)
  have hstates : UnaryFieldArithmetic.lookup (TransitionDecodedCycle.context r) 2=r.states := rfl
  rw [hstates,Nat.zero_add,show r.states+(capacity-r.states-1)+1=capacity by omega,
    show capacity-r.states-1+1=capacity-r.states by omega] at h2
  obtain ⟨b,hb,h3⟩ := UnaryFieldSubtract.access_run (TransitionDecodedCycle.context r) (⟨5,by decide⟩ : Fin 7) r.states word
    (capacity-r.states-1) (frame [TransitionIndexSetup.span master gap] []) (TransitionIndexSetup.persistent action right) (context_length r)
  have hstate : UnaryFieldArithmetic.lookup (TransitionDecodedCycle.context r) 5=r.oldState := rfl
  rw [hstate,show capacity-r.states-1+1=capacity-r.states by omega,
    show capacity-r.states-1+min r.states r.oldState+1=capacity-(r.states-r.oldState) by omega] at h3
  have h4 := forward_run (unary (TransitionDecodedCycle.context r))
    (RemoteAdd.suffix (r.states-r.oldState) word (capacity-(r.states-r.oldState)) (TransitionIndexSetup.persistent action right))
    (frame [TransitionIndexSetup.span master gap] []) (unary_clean _)
  rw [unary_length,context_length,unary_volume,unary_tape,← MarkedTailIncrement.frame_append] at h4
  have h5 := positive_run (r.states-r.oldState) word (capacity-(r.states-r.oldState))
    (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)
  have hd : (0<r.states-r.oldState) = (r.oldState<r.states) := propext (by omega)
  simp only [hd] at h5
  obtain ⟨c,hcc,h45⟩ := seq_bounded_runs (rightMachine 7) positive _ _ _ ((TransitionDecodedCycle.context r).sum+7+1) 2
    (if r.oldState<r.states then .accept else .reject) h4 h5
  obtain ⟨d,hd',h345⟩ := seq_bounded_runs subtractState test _ _ _ b c _ h3 h45
  obtain ⟨e,he,h2345⟩ := seq_bounded_runs loadStates subtractTest _ _ _ a d _ h2 h345
  obtain ⟨f,hf,h12345⟩ := seq_bounded_runs (rightMachine 1) arithmetic _ _ _ ((TransitionIndexSetup.span master gap).length+2) e _ h1 h2345
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter atContext _ _ _ 1 f _ h0 h12345
  refine ⟨k,?_,hr⟩
  simp only [sourceRuntime,TransitionIndexSetup.span,List.length_append,List.length_map,List.length_replicate] at *
  omega

def cleanupRuntime (r : Registers) (master word : BitString) (gap index : Nat) :=
  FramedReset.runtime index word.length+master.length+gap+(TransitionDecodedCycle.context r).sum+18

theorem cleanup_run (r : Registers) (master word : BitString) (gap capacity action index : Nat) (right : List Symbol)
    (hc : index+1≤capacity) :
    ∃ k, k ≤ cleanupRuntime r master word gap index ∧
      steps cleanup ⟨.running cleanup.start,accumulatorTape r master word gap (capacity-index) action index right⟩ k =
        ⟨.halted .accept,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ := by
  obtain ⟨a,ha,h0⟩ := FramedReset.run index word (capacity-index-1)
    (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)
  rw [show capacity-index-1+1=capacity-index by omega,
    show capacity-index-1+index+1=capacity by omega] at h0
  obtain ⟨b,hb,h1⟩ := backward_run (preceding r master gap)
    (RemoteAdd.suffix 0 word capacity (TransitionIndexSetup.persistent action right)) [] (preceding_clean r master gap)
  rw [preceding_length] at h1
  have hd : data (preceding r master gap) (RemoteAdd.suffix 0 word capacity (TransitionIndexSetup.persistent action right)) =
      TransitionIndexSetup.source r master word gap capacity action right := by
    simp only [preceding,data_append,data,unary_data,TransitionIndexSetup.source]
  have h2 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      tape (preceding r master gap) (RemoteAdd.suffix 0 word capacity (TransitionIndexSetup.persistent action right)) []⟩ 1 =
      ⟨.halted .accept,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ := by
    simpa only [tape,hd,TransitionIndexSetup.inputTape] using
      ThreeIndexSetup.exit_run (TransitionIndexSetup.source r master word gap capacity action right) []
  obtain ⟨c,hcc,h12⟩ := seq_bounded_runs (backward 8) ThreeIndexSetup.exit _ _ _ b 1 .accept h1 h2
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs FramedReset.machine returning _ _ _ a c .accept h0 h12
  refine ⟨k,?_,hr⟩
  simp only [preceding_length,preceding_volume] at hb
  simp only [cleanupRuntime]
  omega

def runtime (r : Registers) (master word : BitString) (gap : Nat) :=
  sourceRuntime r master word gap+cleanupRuntime r master word gap (r.states-r.oldState)

theorem run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : r.states+1≤capacity) :
    ∃ k, k ≤ runtime r master word gap ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted (if r.oldState<r.states then .accept else .reject),
          TransitionIndexSetup.inputTape r master word gap capacity action right⟩ := by
  obtain ⟨a,ha,ht⟩ := source_run r master word gap capacity action right hc
  obtain ⟨b,hb,hu⟩ := cleanup_run r master word gap capacity action (r.states-r.oldState) right (by omega)
  obtain ⟨k,hk,hr⟩ := WithCleanup.run source cleanup _ _ _ a b (if r.oldState<r.states then .accept else .reject) ht hu
  exact ⟨k,by simp only [runtime]; omega,hr⟩

def polynomial : Polynomial := Polynomial.add UnaryFieldArithmetic.polynomial
  (Polynomial.add UnaryFieldSubtract.polynomial (Polynomial.add FramedReset.polynomial [31,2]))

theorem runtime_le (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : master.length+gap+2*(TransitionDecodedCycle.context r).sum+word.length+7≤limit) :
    runtime r master word gap ≤ polynomial.eval limit := by
  have hstates : r.states ≤ (TransitionDecodedCycle.context r).sum := by
    simp only [TransitionDecodedCycle.context,List.sum_cons,List.sum_nil]; omega
  have ha := UnaryFieldArithmetic.accessRuntime_le (TransitionDecodedCycle.context r) 2 0 word.length limit
    (by rw [context_length]; omega) (by rw [context_length]; omega)
  have hs := UnaryFieldSubtract.accessRuntime_le (TransitionDecodedCycle.context r) 5 r.states word.length limit
    (by rw [context_length]; omega) (by rw [context_length]; omega)
  have hr := FramedReset.runtime_le (r.states-r.oldState) word.length limit (by omega)
  have hlinear : Polynomial.eval [31,2] limit=31+2*limit := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_comm]
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_add,hlinear]
  simp only [runtime,sourceRuntime,cleanupRuntime]
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionStateGuard
