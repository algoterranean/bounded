import PNP.Intuitionistic.TransitionActionAdvance
import PNP.TM.MarkedTailReset

/-! Reset the retained action index after a complete list, restoring all of
its cells to output capacity. The cursor and seven context fields survive. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionActionReset

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open SegmentScan MarkedFieldOutput
open TransitionActionAdvance (before rest)

def core : TM 35 := MarkedTailReset.machine 9
def tail : TM 36 := seq core ThreeIndexSetup.exit
def machine : TM 37 := seq TransitionActionAdvance.enter tail
def runtime (r : Registers) (master word : BitString) (gap capacity action : Nat) :=
  2*(master.length+gap+(TransitionDecodedCycle.context r).sum+word.length+capacity+action)+37

theorem run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol) :
    ∃ k, k ≤ runtime r master word gap capacity action ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted .accept,TransitionIndexSetup.inputTape r master word gap (capacity+action) 0 right⟩ := by
  have hn : ∃ first later, TransitionIndexSetup.source r master word gap capacity action right=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hs⟩ := hn
  have h0 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r master word gap capacity action right⟩ 1 =
      ⟨.halted .accept,tape (MarkedTailIncrement.fields (before r master gap) word capacity) (rest action right) []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,tape,TransitionActionAdvance.data_eq,hs] using
      TransitionActionAdvance.enter_run first later []
  obtain ⟨a,ha,h1⟩ := MarkedTailReset.run (before r master gap) word capacity action [] right
    (TransitionActionAdvance.before_clean r master gap)
  rw [TransitionActionAdvance.before_length] at h1
  have h2 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      tape (MarkedTailIncrement.fields (before r master gap) word (capacity+action)) (rest 0 right) []⟩ 1 =
      ⟨.halted .accept,TransitionIndexSetup.inputTape r master word gap (capacity+action) 0 right⟩ := by
    simpa only [tape,TransitionActionAdvance.data_eq,TransitionIndexSetup.inputTape] using
      ThreeIndexSetup.exit_run (TransitionIndexSetup.source r master word gap (capacity+action) 0 right) []
  obtain ⟨b,hb,hb'⟩ := seq_bounded_runs core ThreeIndexSetup.exit _ _ _ a 1 .accept h1 h2
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs TransitionActionAdvance.enter tail _ _ _ 1 b .accept h0 hb'
  refine ⟨k,?_,ht⟩
  simp only [MarkedTailReset.runtime,TransitionActionAdvance.before_volume,TransitionActionAdvance.before_length] at ha
  simp only [runtime]
  omega

def polynomial : Polynomial := [37,2]
theorem runtime_le (r : Registers) (master word : BitString) (gap capacity action n : Nat)
    (h : master.length+gap+(TransitionDecodedCycle.context r).sum+word.length+capacity+action ≤ n) :
    runtime r master word gap capacity action ≤ polynomial.eval n := by
  change 2*(_)+37 ≤ 37+n*(2+n*0)
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionActionReset
