import PNP.Intuitionistic.TransitionStateGuard

/-! Strict head < width guard on the retained context. The arithmetic copies
width and subtracts head. The proved state-guard cleanup restores the exact
input tape on either result, including both reservations and all counters. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionHeadGuard

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open SegmentScan MarkedFieldOutput FixedFrameScan
open TransitionStateGuard (positive positive_run preceding context_length accumulatorTape
  cleanup cleanup_run cleanupRuntime)

def loadWidth : TM 41 := UnaryFieldArithmetic.access 7 ⟨3,by decide⟩
def subtractHead : TM 42 := UnaryFieldSubtract.access 7 ⟨4,by decide⟩
def test : TM 10 := seq (rightMachine 7) positive
def subtractTest : TM 52 := seq subtractHead test
def arithmetic : TM 93 := seq loadWidth subtractTest
def atContext : TM 95 := seq (rightMachine 1) arithmetic
def source : TM 96 := seq TransitionActionAdvance.enter atContext
def machine : TM 160 := WithCleanup.machine source cleanup

def sourceRuntime (r : Registers) (master word : BitString) (gap : Nat) :=
  UnaryFieldArithmetic.accessRuntime (TransitionDecodedCycle.context r) 3 0 word.length+
    UnaryFieldSubtract.accessRuntime (TransitionDecodedCycle.context r) 4 r.width word.length+
    master.length+gap+(TransitionDecodedCycle.context r).sum+13

theorem source_run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : r.width+1≤capacity) :
    ∃ k, k ≤ sourceRuntime r master word gap ∧
      steps source ⟨.running source.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted (if r.head<r.width then .accept else .reject),
          accumulatorTape r master word gap (capacity-(r.width-r.head)) action (r.width-r.head) right⟩ := by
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
  obtain ⟨a,ha,h2⟩ := UnaryFieldArithmetic.access_run (TransitionDecodedCycle.context r) (⟨3,by decide⟩ : Fin 7) 0 word
    (capacity-r.width-1) (frame [TransitionIndexSetup.span master gap] []) (TransitionIndexSetup.persistent action right) (context_length r)
  have hwidth : UnaryFieldArithmetic.lookup (TransitionDecodedCycle.context r) 3=r.width := rfl
  rw [hwidth,Nat.zero_add,show r.width+(capacity-r.width-1)+1=capacity by omega,
    show capacity-r.width-1+1=capacity-r.width by omega] at h2
  obtain ⟨b,hb,h3⟩ := UnaryFieldSubtract.access_run (TransitionDecodedCycle.context r) (⟨4,by decide⟩ : Fin 7) r.width word
    (capacity-r.width-1) (frame [TransitionIndexSetup.span master gap] []) (TransitionIndexSetup.persistent action right) (context_length r)
  have hhead : UnaryFieldArithmetic.lookup (TransitionDecodedCycle.context r) 4=r.head := rfl
  rw [hhead,show capacity-r.width-1+1=capacity-r.width by omega,
    show capacity-r.width-1+min r.width r.head+1=capacity-(r.width-r.head) by omega] at h3
  have h4 := forward_run (unary (TransitionDecodedCycle.context r))
    (RemoteAdd.suffix (r.width-r.head) word (capacity-(r.width-r.head)) (TransitionIndexSetup.persistent action right))
    (frame [TransitionIndexSetup.span master gap] []) (unary_clean _)
  rw [unary_length,context_length,unary_volume,unary_tape,← MarkedTailIncrement.frame_append] at h4
  have h5 := positive_run (r.width-r.head) word (capacity-(r.width-r.head))
    (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)
  have hd : (0<r.width-r.head) = (r.head<r.width) := propext (by omega)
  simp only [hd] at h5
  obtain ⟨c,hcc,h45⟩ := seq_bounded_runs (rightMachine 7) positive _ _ _ ((TransitionDecodedCycle.context r).sum+7+1) 2
    (if r.head<r.width then .accept else .reject) h4 h5
  obtain ⟨d,hd',h345⟩ := seq_bounded_runs subtractHead test _ _ _ b c _ h3 h45
  obtain ⟨e,he,h2345⟩ := seq_bounded_runs loadWidth subtractTest _ _ _ a d _ h2 h345
  obtain ⟨f,hf,h12345⟩ := seq_bounded_runs (rightMachine 1) arithmetic _ _ _ ((TransitionIndexSetup.span master gap).length+2) e _ h1 h2345
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter atContext _ _ _ 1 f _ h0 h12345
  refine ⟨k,?_,hr⟩
  simp only [sourceRuntime,TransitionIndexSetup.span,List.length_append,List.length_map,List.length_replicate] at *
  omega

def runtime (r : Registers) (master word : BitString) (gap : Nat) :=
  sourceRuntime r master word gap+cleanupRuntime r master word gap (r.width-r.head)

theorem run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : r.width+1≤capacity) :
    ∃ k, k ≤ runtime r master word gap ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted (if r.head<r.width then .accept else .reject),
          TransitionIndexSetup.inputTape r master word gap capacity action right⟩ := by
  obtain ⟨a,ha,ht⟩ := source_run r master word gap capacity action right hc
  obtain ⟨b,hb,hu⟩ := cleanup_run r master word gap capacity action (r.width-r.head) right (by omega)
  obtain ⟨k,hk,hr⟩ := WithCleanup.run source cleanup _ _ _ a b (if r.head<r.width then .accept else .reject) ht hu
  exact ⟨k,by simp only [runtime]; omega,hr⟩

def polynomial : Polynomial := Polynomial.add UnaryFieldArithmetic.polynomial
  (Polynomial.add UnaryFieldSubtract.polynomial (Polynomial.add FramedReset.polynomial [31,2]))

theorem runtime_le (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : master.length+gap+2*(TransitionDecodedCycle.context r).sum+word.length+7≤limit) :
    runtime r master word gap ≤ polynomial.eval limit := by
  have hwidth : r.width ≤ (TransitionDecodedCycle.context r).sum := by
    simp only [TransitionDecodedCycle.context,List.sum_cons,List.sum_nil]; omega
  have ha := UnaryFieldArithmetic.accessRuntime_le (TransitionDecodedCycle.context r) 3 0 word.length limit
    (by rw [context_length]; omega) (by rw [context_length]; omega)
  have hs := UnaryFieldSubtract.accessRuntime_le (TransitionDecodedCycle.context r) 4 r.width word.length limit
    (by rw [context_length]; omega) (by rw [context_length]; omega)
  have hr := FramedReset.runtime_le (r.width-r.head) word.length limit (by omega)
  have hlinear : Polynomial.eval [31,2] limit=31+2*limit := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_comm]
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_add,hlinear]
  simp only [runtime,sourceRuntime,cleanupRuntime]
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionHeadGuard
