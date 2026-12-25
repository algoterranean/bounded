import PNP.Intuitionistic.TransitionIndexSource

/-! From prepared transition counters to the selected term fragment: construct
all six indices, test the physical window boundary, and emit exactly the
matching tableau alternative. Original counters and computed indices remain
on tape; the surrounding enumeration must reclaim the index workspace. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionPreparedSource

set_option maxRecDepth 10000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.Problems
open UnaryFieldOutput TransitionIndexSource

def outerSources (r : Registers) : List Nat :=
  [r.old,r.next,r.states,r.width,r.head,r.oldState,r.nextState,r.readSymbol,r.writeSymbol,r.nextHead]

def bits (r : Registers) : BitString :=
  TransitionChoiceSource.bits r.code r.leftRoom r.rightRoom
    (r.old+r.oldState) (r.old+r.states+2+r.head)
    (r.old+r.states+2+r.width+4*r.head+r.readSymbol) (r.next+r.nextState)
    (r.next+r.states+2+r.nextHead) (lastIndex r)

def branch : TM 374 := through TransitionChoiceSource.machine 10
def machine := seq TransitionIndexSource.machine branch
def branchRuntime (r : Registers) (written : Nat) : Nat :=
  TransitionChoiceSource.runtime r.code r.leftRoom r.rightRoom
    (r.old+r.oldState) (r.old+r.states+2+r.head)
    (r.old+r.states+2+r.width+4*r.head+r.readSymbol) (r.next+r.nextState)
    (r.next+r.states+2+r.nextHead) (lastIndex r) written+2*(outerSources r).sum+40
def runtime (r : Registers) (written : Nat) := TransitionIndexSource.runtime r written+branchRuntime r written
def space (r : Registers) := TransitionIndexSource.space r+(bits r).length

theorem branch_run (r : Registers) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ branchRuntime r word.length ∧
      steps branch ⟨.running branch.start,
        tape (sources r ++ indices r) (lastIndex r) word ((bits r).length+spare) left right⟩ k =
        ⟨.halted .accept,tape (sources r ++ indices r) (lastIndex r) (word ++ bits r) spare left right⟩ := by
  obtain ⟨a, ha, ht⟩ := TransitionChoiceSource.run r.code r.leftRoom r.rightRoom
    (r.old+r.oldState) (r.old+r.states+2+r.head)
    (r.old+r.states+2+r.width+4*r.head+r.readSymbol) (r.next+r.nextState)
    (r.next+r.states+2+r.nextHead) (lastIndex r) word spare (frame (outerSources r) left) right
  obtain ⟨k, hk, hr⟩ := through_fields_run TransitionChoiceSource.machine (outerSources r)
    ([r.code,r.leftRoom,r.rightRoom] ++ indices r) (lastIndex r) word (word ++ bits r)
    ((bits r).length+spare) spare left right a ht
  refine ⟨k, ?_, hr⟩
  have hl : (outerSources r).length = 10 := rfl
  simp only [hl] at hk
  simp only [branchRuntime]
  omega

theorem run (r : Registers) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (sources r) 0 word (space r+spare+1) left right⟩ k =
        ⟨.halted .accept,tape (sources r ++ indices r) (lastIndex r) (word ++ bits r) (spare+1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := TransitionIndexSource.run r word ((bits r).length+spare) left right
  obtain ⟨b, hb, hu⟩ := branch_run r word (spare+1) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs TransitionIndexSource.machine branch _ _ _ a b .accept ht (by
    simpa only [Nat.add_assoc] using hu)
  exact ⟨k, by simp only [runtime]; omega, by simpa only [space, Nat.add_assoc] using hr⟩

theorem bits_length_le (r : Registers) : (bits r).length ≤ 9*(sources r).sum+28 := by
  have hb := TransitionChoiceSource.bits_length_le r.code r.leftRoom r.rightRoom
    (r.old+r.oldState) (r.old+r.states+2+r.head)
    (r.old+r.states+2+r.width+4*r.head+r.readSymbol) (r.next+r.nextState)
    (r.next+r.states+2+r.nextHead) (lastIndex r)
  have hi := indices_le r
  simp only [indices, List.sum_cons, List.sum_nil] at hi
  exact Nat.le_trans hb (by omega)

def polynomial : Polynomial := Polynomial.add TransitionIndexSource.polynomial
  (Polynomial.add (Polynomial.compose TransitionChoiceSource.polynomial [8,10]) [40,2])
def spacePolynomial : Polynomial := [41,18]

theorem bounds (r : Registers) (written n : Nat) (h : (sources r).sum+13+written ≤ n) :
    runtime r written ≤ polynomial.eval n ∧ space r ≤ spacePolynomial.eval n := by
  have ht := (TransitionIndexSource.bounds r written n h).1
  have hi := indices_le r
  have ho : (outerSources r).sum ≤ (sources r).sum := by
    simp only [outerSources, sources, List.sum_cons, List.sum_nil]
    omega
  have hc : r.code+r.leftRoom+r.rightRoom ≤ (sources r).sum := by
    simp only [sources, List.sum_cons, List.sum_nil]
    omega
  have hb := TransitionChoiceSource.runtime_le r.code r.leftRoom r.rightRoom
    (r.old+r.oldState) (r.old+r.states+2+r.head)
    (r.old+r.states+2+r.width+4*r.head+r.readSymbol) (r.next+r.nextState)
    (r.next+r.states+2+r.nextHead) (lastIndex r) written (8+10*n) (by
      simp only [indices, List.sum_cons, List.sum_nil] at hi
      omega)
  have hs := TransitionIndexSource.space_eq r
  have hl := bits_length_le r
  constructor
  · simp only [runtime, branchRuntime, polynomial, Polynomial.eval_add, Polynomial.eval_compose,
      Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.mul_comm n 10]
    omega
  · simp only [space, spacePolynomial, Polynomial.eval]
    omega

theorem run_blank_tail (r : Registers) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape (sources r) 0 word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (sources r ++ indices r) (lastIndex r) (word ++ bits r) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run r word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (tape_blank_tail (sources r) 0 word (space r+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (tape_blank_tail _ _ _ _ left)⟩

theorem source_cons (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (rest : LocalConstraints.Constraint) :
    bits (ofTransition old next width q head s tr) ++ CNFEncoding.clauses rest =
      CNFEncoding.clauses ((([tr].filter (fun t => TableauStep.fits width head t.move)).map
        (TableauStep.term old next width q head s)) ++ rest) := by
  exact TransitionChoiceSource.source_cons old next width q head s tr rest

end PNP.Intuitionistic.SATArithmetic.TransitionPreparedSource
