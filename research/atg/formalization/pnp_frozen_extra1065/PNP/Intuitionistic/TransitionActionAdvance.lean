import PNP.Intuitionistic.TransitionIndexSetup
import PNP.TM.MarkedTailIncrement

/-! Increment the persistent action field beyond the source output, consuming
one reserved blank and returning to the original master cursor. No output
bits or retained context fields move. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionActionAdvance

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open SegmentScan MarkedFieldOutput FixedFrameScan

def before (r : Registers) (master : BitString) (gap : Nat) :=
  [TransitionIndexSetup.span master gap]++unary (TransitionDecodedCycle.context r)++[[]]
def rest (action : Nat) (right : List Symbol) := List.replicate action Symbol.one++ .mark::right

def enter : TM 1 where
  start := 0
  transition := fun _ s => ⟨.halted .accept,s,.left⟩
def core : TM 34 := MarkedTailIncrement.machine 9
def tail : TM 35 := seq core ThreeIndexSetup.exit
def machine : TM 36 := seq enter tail

theorem before_length (r : Registers) (master : BitString) (gap : Nat) : (before r master gap).length=9 := by
  simp only [before,unary_length,TransitionDecodedCycle.context,List.length_append,List.length_cons,List.length_nil]

theorem before_volume (r : Registers) (master : BitString) (gap : Nat) :
    volume (before r master gap)=master.length+gap+(TransitionDecodedCycle.context r).sum := by
  simp only [before,volume_append,volume_cons,unary_volume,TransitionIndexSetup.span,List.length_append,
    List.length_map,List.length_replicate,show volume []=0 by rfl,List.length_nil,Nat.add_zero]

theorem before_clean (r : Registers) (master : BitString) (gap : Nat) : Clean (before r master gap) := by
  apply clean_append
  · apply clean_append
    · intro f hf; have he := List.mem_singleton.mp hf; subst f; exact TransitionIndexSetup.span_clean master gap
    · exact unary_clean _
  · intro f hf s hs; have he := List.mem_singleton.mp hf; subst f; cases hs

theorem data_eq (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol) :
    data (MarkedTailIncrement.fields (before r master gap) word capacity) (rest action right) =
      TransitionIndexSetup.source r master word gap capacity action right := by
  simp only [MarkedTailIncrement.fields,before,data_append,data,unary,TransitionDecodedCycle.context,
    List.map_cons,List.map_nil,MarkedTailIncrement.field,rest,TransitionIndexSetup.source,
    TransitionIndexSetup.persistent,UnaryFieldOutput.data,RemoteAdd.suffix,List.replicate_zero,
    List.map_nil,List.nil_append,List.append_assoc]

theorem enter_run (first : Symbol) (later left : List Symbol) :
    steps enter ⟨.running enter.start,fromRight (.mark::left) (first::later)⟩ 1 =
      ⟨.halted .accept,FramedSourceLoop.marked (first::later) left⟩ := rfl

def runtime (r : Registers) (master word : BitString) (gap capacity : Nat) :=
  2*(master.length+gap+(TransitionDecodedCycle.context r).sum+word.length+capacity)+37

theorem run (r : Registers) (master word : BitString) (gap spare action : Nat) (right : List Symbol) :
    ∃ k, k ≤ runtime r master word gap (spare+1) ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap (spare+1) action right⟩ k =
        ⟨.halted .accept,TransitionIndexSetup.inputTape r master word gap spare (action+1) right⟩ := by
  have hn : ∃ first later, TransitionIndexSetup.source r master word gap (spare+1) action right = first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hs⟩ := hn
  have h0 : steps enter ⟨.running enter.start,TransitionIndexSetup.inputTape r master word gap (spare+1) action right⟩ 1 =
      ⟨.halted .accept,tape (MarkedTailIncrement.fields (before r master gap) word (spare+1)) (rest action right) []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,tape,data_eq,hs] using enter_run first later []
  obtain ⟨a,ha,h1⟩ := MarkedTailIncrement.run (before r master gap) word spare [] (rest action right) (before_clean r master gap)
  rw [before_length] at h1
  have hr : Symbol.one::rest action right=rest (action+1) right := by simp only [rest,List.replicate_succ,List.cons_append]
  rw [hr] at h1
  have h2 := ThreeIndexSetup.exit_run (TransitionIndexSetup.source r master word gap spare (action+1) right) []
  have h2' : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      tape (MarkedTailIncrement.fields (before r master gap) word spare) (rest (action+1) right) []⟩ 1 =
      ⟨.halted .accept,TransitionIndexSetup.inputTape r master word gap spare (action+1) right⟩ := by
    simpa only [tape,data_eq,TransitionIndexSetup.inputTape] using h2
  obtain ⟨b,hb,hb'⟩ := seq_bounded_runs core ThreeIndexSetup.exit _ _ _ a 1 .accept h1 h2'
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs enter tail _ _ _ 1 b .accept h0 hb'
  refine ⟨k,?_,ht⟩
  simp only [MarkedTailIncrement.runtime,before_volume,before_length] at ha
  simp only [runtime]
  omega

theorem run_capacity (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (h : 1 ≤ capacity) :
    ∃ k, k ≤ runtime r master word gap capacity ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted .accept,TransitionIndexSetup.inputTape r master word gap (capacity-1) (action+1) right⟩ := by
  have hr := run r master word gap (capacity-1) action right
  simpa only [show capacity-1+1=capacity by omega] using hr

def polynomial : Polynomial := [37,2]

theorem runtime_le (r : Registers) (master word : BitString) (gap capacity n : Nat)
    (h : master.length+gap+(TransitionDecodedCycle.context r).sum+word.length+capacity ≤ n) :
    runtime r master word gap capacity ≤ polynomial.eval n := by
  change 2*(_)+37 ≤ 37+n*(2+n*0)
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionActionAdvance
