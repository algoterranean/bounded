import PNP.Intuitionistic.TransitionPreparedSource
import PNP.TM.UnaryBankClear

/-! Generate one selected transition alternative and reclaim the six temporary
indices. The original source bank and zero accumulator are restored exactly,
so the surrounding transition loop can reuse its tape layout. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionSourceCycle

set_option maxRecDepth 10000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.Problems
open UnaryFieldOutput TransitionIndexSource

def cleanup : TM 221 := through (UnaryBankClear.machine 5) 13
def machine : TM 3289 := seq TransitionPreparedSource.machine cleanup
def bits := TransitionPreparedSource.bits
def space := TransitionPreparedSource.space
def cleanupRuntime (r : Registers) (written : Nat) :=
  UnaryBankClear.runtime (indices r) (lastIndex r) written+2*(sources r).sum+52
def runtime (r : Registers) (written : Nat) :=
  TransitionPreparedSource.runtime r written+cleanupRuntime r (written+(bits r).length)

theorem cleanup_run (r : Registers) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ cleanupRuntime r word.length ∧
      steps cleanup ⟨.running cleanup.start,tape (sources r ++ indices r) (lastIndex r) word (spare+1) left right⟩ k =
        ⟨.halted .accept,tape (sources r) 0 word (spare+TransitionIndexSource.space r+1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := UnaryBankClear.run (indices r) (lastIndex r) word spare (frame (sources r) left) right
  obtain ⟨k, hk, hr⟩ := through_transform_run (UnaryBankClear.machine 5) (sources r) (indices r) []
    (lastIndex r) 0 word word (spare+1) (spare+UnaryBankClear.freed (indices r) (lastIndex r)+1) left right a ht
  have hf : UnaryBankClear.freed (indices r) (lastIndex r) = TransitionIndexSource.space r := by
    have hi : (indices r).length = 5 := rfl
    rw [TransitionIndexSource.space_eq, UnaryBankClear.freed, hi]
    omega
  have hl : (sources r).length = 13 := rfl
  refine ⟨k, ?_, ?_⟩
  · simp only [hl] at hk
    simp only [cleanupRuntime]
    omega
  · simpa only [List.append_nil, hf] using hr

theorem run (r : Registers) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (sources r) 0 word (space r+spare+1) left right⟩ k =
        ⟨.halted .accept,tape (sources r) 0 (word ++ bits r) (spare+TransitionIndexSource.space r+1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := TransitionPreparedSource.run r word spare left right
  obtain ⟨b, hb, hu⟩ := cleanup_run r (word ++ bits r) spare left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs TransitionPreparedSource.machine cleanup _ _ _ a b .accept ht hu
  exact ⟨k, by simp only [runtime, List.length_append] at *; omega, hr⟩

/-- An arbitrary sufficient reservation loses exactly the emitted bits; all
temporary index cells become blank capacity again. -/
theorem run_capacity (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (h : space r+1 ≤ capacity) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (sources r) 0 word capacity left right⟩ k =
        ⟨.halted .accept,tape (sources r) 0 (word ++ bits r) (capacity-(bits r).length) left right⟩ := by
  obtain ⟨k, hk, ht⟩ := run r word (capacity-(space r+1)) left right
  have hi : space r+(capacity-(space r+1))+1 = capacity := by omega
  have ho : capacity-(space r+1)+TransitionIndexSource.space r+1 = capacity-(bits r).length := by
    dsimp [space, TransitionPreparedSource.space, bits] at *
    omega
  exact ⟨k,hk,by simpa only [hi,ho] using ht⟩

def polynomial : Polynomial := Polynomial.add TransitionPreparedSource.polynomial
  (Polynomial.add (Polynomial.compose (UnaryBankClear.polynomial 5) [41,18]) [52,2])
def spacePolynomial := TransitionPreparedSource.spacePolynomial

theorem bounds (r : Registers) (written n : Nat) (h : (sources r).sum+13+written ≤ n) :
    runtime r written ≤ polynomial.eval n ∧ space r ≤ spacePolynomial.eval n := by
  obtain ⟨ht, hs⟩ := TransitionPreparedSource.bounds r written n h
  have hi := indices_le r
  have hb := TransitionPreparedSource.bits_length_le r
  have hl : (indices r).length = 5 := rfl
  have hc := UnaryBankClear.runtime_le (indices r) (lastIndex r) (written+(bits r).length) (41+18*n) (by
    rw [hl]
    change _ ≤ 41+18*n
    dsimp [bits]
    omega)
  constructor
  · simp only [hl] at hc
    simp only [runtime, cleanupRuntime, polynomial, Polynomial.eval_add, Polynomial.eval_compose,
      Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.mul_comm n 18]
    omega
  · exact hs

theorem run_blank_tail (r : Registers) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape (sources r) 0 word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (tape (sources r) 0 (word ++ bits r) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run r word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine (tape_blank_tail (sources r) 0 word (space r+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (tape_blank_tail _ _ _ _ left)⟩

theorem source_cons (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (rest : LocalConstraints.Constraint) :
    bits (ofTransition old next width q head s tr) ++ CNFEncoding.clauses rest =
      CNFEncoding.clauses ((([tr].filter (fun t => TableauStep.fits width head t.move)).map
        (TableauStep.term old next width q head s)) ++ rest) :=
  TransitionPreparedSource.source_cons old next width q head s tr rest

end PNP.Intuitionistic.SATArithmetic.TransitionSourceCycle
