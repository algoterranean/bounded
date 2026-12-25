import PNP.Intuitionistic.TransitionActionAdvance
import PNP.TM.FourRegisterIncrement

/-! Increment the retained head field while preserving state, symbol and
accumulator. The fixed four-register increment borrows one output cell and
the wrapper returns to the original master cursor. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionHeadAdvance

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open SegmentScan MarkedFieldOutput FixedFrameScan

def firstFour (r : Registers) := [r.old,r.next,r.states,r.width]

def preceding (r : Registers) (master : BitString) (gap : Nat) :=
  [TransitionIndexSetup.span master gap]++unary (firstFour r)
def setHead (r : Registers) := {r with head := r.head+1}
def payload (r : Registers) (word : BitString) (capacity action : Nat) (right : List Symbol) :=
  UnaryFieldOutput.data [r.head,r.oldState,r.readSymbol] 0 word capacity (TransitionIndexSetup.persistent action right)

theorem preceding_length (r : Registers) (master : BitString) (gap : Nat) : (preceding r master gap).length=5 := by
  simp only [preceding,unary_length,firstFour,List.length_append,List.length_cons,List.length_nil]

theorem preceding_volume (r : Registers) (master : BitString) (gap : Nat) :
    volume (preceding r master gap)=master.length+gap+(firstFour r).sum := by
  simp only [preceding,volume_append,volume_cons,unary_volume,TransitionIndexSetup.span,List.length_append,
    List.length_map,List.length_replicate,show volume []=0 by rfl,Nat.add_zero]

theorem preceding_clean (r : Registers) (master : BitString) (gap : Nat) : Clean (preceding r master gap) := by
  apply clean_append
  · intro f hf; have he := List.mem_singleton.mp hf; subst f; exact TransitionIndexSetup.span_clean master gap
  · exact unary_clean _

theorem data_eq (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol) :
    data (preceding r master gap) (payload r word capacity action right)=
      TransitionIndexSetup.source r master word gap capacity action right := by
  simp only [preceding,data_append,data,firstFour,unary,List.map_cons,List.map_nil,payload,
    TransitionIndexSetup.source,TransitionDecodedCycle.context,UnaryFieldOutput.data]

def core : TM 59 := through FourRegisterIncrement.machine 5
def tail : TM 60 := seq core ThreeIndexSetup.exit
def machine : TM 61 := seq TransitionActionAdvance.enter tail
def runtime (r : Registers) (master word : BitString) (gap : Nat) :=
  2*(master.length+gap+(firstFour r).sum)+2*r.head+4*r.oldState+4*r.readSymbol+4*word.length+44

theorem run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : 1≤capacity) :
    ∃ k, k ≤ runtime r master word gap ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted .accept,TransitionIndexSetup.inputTape (setHead r) master word gap (capacity-1) action right⟩ := by
  have hn : ∃ first later, TransitionIndexSetup.source r master word gap capacity action right=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hs⟩ := hn
  have h0 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r master word gap capacity action right⟩ 1 =
      ⟨.halted .accept,tape (preceding r master gap) (payload r word capacity action right) []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,tape,data_eq,hs] using TransitionActionAdvance.enter_run first later []
  obtain ⟨a,ha,ht⟩ := FourRegisterIncrement.run r.head r.oldState r.readSymbol 0 word (capacity-1)
    (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)
  rw [show capacity-1+1=capacity by omega] at ht
  obtain ⟨b,hb,h1⟩ := through_run FourRegisterIncrement.machine (preceding r master gap)
    (payload r word capacity action right) (payload (setHead r) word (capacity-1) action right) [] a (preceding_clean r master gap) ht
  rw [preceding_length] at h1
  have hpre : preceding r master gap=preceding (setHead r) master gap := rfl
  have h2 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      tape (preceding r master gap) (payload (setHead r) word (capacity-1) action right) []⟩ 1 =
      ⟨.halted .accept,TransitionIndexSetup.inputTape (setHead r) master word gap (capacity-1) action right⟩ := by
    simpa only [hpre,tape,data_eq,TransitionIndexSetup.inputTape] using
      ThreeIndexSetup.exit_run (TransitionIndexSetup.source (setHead r) master word gap (capacity-1) action right) []
  obtain ⟨c,hcc,h2'⟩ := seq_bounded_runs core ThreeIndexSetup.exit _ _ _ b 1 .accept h1 h2
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter tail _ _ _ 1 c .accept h0 h2'
  refine ⟨k,?_,hr⟩
  simp only [FourRegisterIncrement.runtime] at ha
  simp only [preceding_volume,preceding_length] at hb
  simp only [runtime]
  omega

def polynomial : Polynomial := [44,4]
theorem runtime_le (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : master.length+gap+(TransitionDecodedCycle.context r).sum+word.length ≤ limit) :
    runtime r master word gap ≤ polynomial.eval limit := by
  simp only [TransitionDecodedCycle.context,List.sum_cons,List.sum_nil] at hn
  simp only [runtime,firstFour,List.sum_cons,List.sum_nil,polynomial,Polynomial.eval]
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionHeadAdvance
