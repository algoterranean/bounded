import PNP.Intuitionistic.TransitionActionAdvance
import PNP.TM.FramedOuterIncrement
import PNP.TM.FramedOuterReset

/-! Advance and reset the retained read-symbol register by physical tape
operations. The machine table, other context fields, action counter and
binary output are preserved. Symbol increments borrow one output cell. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionSymbolRegister

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open SegmentScan MarkedFieldOutput FixedFrameScan

def firstSix (r : Registers) := [r.old,r.next,r.states,r.width,r.head,r.oldState]
def preceding (r : Registers) (master : BitString) (gap : Nat) :=
  [TransitionIndexSetup.span master gap]++unary (firstSix r)
def setSymbol (r : Registers) (value : Nat) := {r with readSymbol := value}
def payload (symbol : Nat) (word : BitString) (capacity action : Nat) (right : List Symbol) :=
  UnaryFieldOutput.data [symbol] 0 word capacity (TransitionIndexSetup.persistent action right)

theorem preceding_length (r : Registers) (master : BitString) (gap : Nat) :
    (preceding r master gap).length=7 := by
  simp only [preceding,unary_length,firstSix,List.length_append,List.length_cons,List.length_nil]

theorem preceding_volume (r : Registers) (master : BitString) (gap : Nat) :
    volume (preceding r master gap)=master.length+gap+(firstSix r).sum := by
  simp only [preceding,volume_append,volume_cons,unary_volume,TransitionIndexSetup.span,List.length_append,
    List.length_map,List.length_replicate,show volume []=0 by rfl,Nat.add_zero]

theorem preceding_clean (r : Registers) (master : BitString) (gap : Nat) : Clean (preceding r master gap) := by
  apply clean_append
  · intro f hf; have he := List.mem_singleton.mp hf; subst f; exact TransitionIndexSetup.span_clean master gap
  · exact unary_clean _

theorem data_eq (r : Registers) (master word : BitString) (gap capacity action value : Nat) (right : List Symbol) :
    data (preceding r master gap) (payload value word capacity action right)=
      TransitionIndexSetup.source (setSymbol r value) master word gap capacity action right := by
  simp only [preceding,data_append,data,firstSix,unary,List.map_cons,List.map_nil,payload,setSymbol,
    TransitionIndexSetup.source,TransitionDecodedCycle.context,UnaryFieldOutput.data]

def invoke (M : TM m) := seq TransitionActionAdvance.enter
  (seq (through M 7) ThreeIndexSetup.exit)

theorem invoke_run (M : TM m) (r : Registers) (master word : BitString) (gap capacity action value newCapacity k : Nat)
    (right : List Symbol)
    (h : steps M ⟨.running M.start,
        FramedFor.inputTape r.readSymbol 0 word capacity (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)⟩ k =
      ⟨.halted .accept,FramedFor.inputTape value 0 word newCapacity (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)⟩) :
    ∃ j, j ≤ k+2*volume (preceding r master gap)+30 ∧
      steps (invoke M) ⟨.running (invoke M).start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ j =
        ⟨.halted .accept,TransitionIndexSetup.inputTape (setSymbol r value) master word gap newCapacity action right⟩ := by
  have hid : setSymbol r r.readSymbol=r := by cases r; rfl
  have hn : ∃ first later, TransitionIndexSetup.source r master word gap capacity action right=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hs⟩ := hn
  have h0 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r master word gap capacity action right⟩ 1 =
      ⟨.halted .accept,tape (preceding r master gap) (payload r.readSymbol word capacity action right) []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,tape,data_eq,hid,hs] using TransitionActionAdvance.enter_run first later []
  obtain ⟨a,ha,h1⟩ := through_run M (preceding r master gap) (payload r.readSymbol word capacity action right)
    (payload value word newCapacity action right) [] k (preceding_clean r master gap) h
  rw [preceding_length] at h1
  have h2 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      tape (preceding r master gap) (payload value word newCapacity action right) []⟩ 1 =
      ⟨.halted .accept,TransitionIndexSetup.inputTape (setSymbol r value) master word gap newCapacity action right⟩ := by
    simpa only [tape,data_eq,TransitionIndexSetup.inputTape] using
      ThreeIndexSetup.exit_run (TransitionIndexSetup.source (setSymbol r value) master word gap newCapacity action right) []
  obtain ⟨b,hb,ht⟩ := seq_bounded_runs (through M 7) ThreeIndexSetup.exit _ _ _ a 1 .accept h1 h2
  obtain ⟨j,hj,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter (seq (through M 7) ThreeIndexSetup.exit) _ _ _ 1 b .accept h0 ht
  exact ⟨j,by rw [preceding_length] at ha; omega,hr⟩

def advance : TM 55 := invoke FramedOuterIncrement.machine
def reset : TM 64 := invoke FramedOuterReset.machine
def advanceRuntime (r : Registers) (master word : BitString) (gap : Nat) :=
  FramedOuterIncrement.runtime r.readSymbol 0 word.length+2*volume (preceding r master gap)+30
def resetRuntime (r : Registers) (master word : BitString) (gap : Nat) :=
  FramedOuterReset.runtime r.readSymbol 0 word.length+2*volume (preceding r master gap)+30

theorem advance_run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : 1 ≤ capacity) :
    ∃ k, k ≤ advanceRuntime r master word gap ∧
      steps advance ⟨.running advance.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted .accept,TransitionIndexSetup.inputTape (setSymbol r (r.readSymbol+1)) master word gap (capacity-1) action right⟩ := by
  obtain ⟨a,ha,ht⟩ := FramedOuterIncrement.run r.readSymbol 0 word (capacity-1)
    (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)
  rw [show capacity-1+1=capacity by omega] at ht
  obtain ⟨k,hk,hr⟩ := invoke_run FramedOuterIncrement.machine r master word gap capacity action (r.readSymbol+1) (capacity-1) a right ht
  exact ⟨k,by simp only [advanceRuntime]; omega,hr⟩

theorem reset_run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : 1 ≤ capacity) :
    ∃ k, k ≤ resetRuntime r master word gap ∧
      steps reset ⟨.running reset.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted .accept,TransitionIndexSetup.inputTape (setSymbol r 0) master word gap (capacity+r.readSymbol) action right⟩ := by
  obtain ⟨a,ha,ht⟩ := FramedOuterReset.run r.readSymbol 0 word (capacity-1)
    (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)
  rw [show capacity-1+1=capacity by omega,show capacity-1+r.readSymbol+1=capacity+r.readSymbol by omega] at ht
  obtain ⟨k,hk,hr⟩ := invoke_run FramedOuterReset.machine r master word gap capacity action 0 (capacity+r.readSymbol) a right ht
  exact ⟨k,by simp only [resetRuntime]; omega,hr⟩

def advancePolynomial : Polynomial := [44,4]
def resetPolynomial : Polynomial := Polynomial.add FramedOuterReset.polynomial [30,2]

theorem advanceRuntime_le (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : master.length+gap+(firstSix r).sum+r.readSymbol+word.length ≤ limit) :
    advanceRuntime r master word gap ≤ advancePolynomial.eval limit := by
  simp only [advanceRuntime,FramedOuterIncrement.runtime,preceding_volume,advancePolynomial,Polynomial.eval]
  omega

theorem resetRuntime_le (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : master.length+gap+(firstSix r).sum+r.readSymbol+word.length ≤ limit) :
    resetRuntime r master word gap ≤ resetPolynomial.eval limit := by
  have h := FramedOuterReset.runtime_le r.readSymbol 0 word.length limit (by omega)
  simp only [resetRuntime,preceding_volume,resetPolynomial,Polynomial.eval_add,Polynomial.eval]
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionSymbolRegister
