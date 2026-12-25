import PNP.Intuitionistic.ConstraintCount

/-! Count and compile one encoded local constraint. The fixed 417-state
machine takes an empty count register, computes the actual alternative count
from source tags, and emits the compiler's selector clause and all guards.
Generating the source and computing the selector base remain outside this
component; the alternative count is no longer supplied as input data. -/

namespace PNP.Intuitionistic.SATArithmetic.CountedConstraintWriter

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.Problems

def machine : TM 417 := seq ConstraintCount.machine ConstraintWriter.machine

def runtime (base : Nat) (c : LocalConstraints.Constraint) (remaining written : Nat) : Nat :=
  ConstraintCount.runtime 0 base c remaining written + ConstraintWriter.runtime base c remaining written

def space (base : Nat) (c : LocalConstraints.Constraint) : Nat := c.length + ConstraintWriter.space base c

theorem run (c : LocalConstraints.Constraint) (unread : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base c unread.length word.length ∧
      steps machine ⟨.running machine.start,
        ConstraintWriter.inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread) 0 base word
          (space base c + spare + 2) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor ([true, true] ++ unread ++ ConstraintWriter.padding c.length) (base + c.length) 0
          (word ++ CNFEncoding.clauses (LocalConstraints.encode base c))
          (spare + c.length + ConstraintGuard.freed 0 c + 1)
          (((CNFEncoding.clauses c).map bitToSymbol).reverse ++ .mark :: left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := ConstraintCount.run c unread 0 base word (ConstraintWriter.space base c + spare + 1) left right
  obtain ⟨b, hb, hu⟩ := ConstraintWriter.run c unread base word spare left right
  have hcap : ConstraintWriter.space base c + spare + 1 + 1 = ConstraintWriter.space base c + spare + 2 := by omega
  rw [hcap, Nat.zero_add] at ht
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs ConstraintCount.machine ConstraintWriter.machine _ _ _ a b .accept ht hu
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [space, ConstraintWriter.output_encode, Nat.add_assoc] using hr

def polynomial : Polynomial := Polynomial.add ConstraintCount.polynomial ConstraintWriter.polynomial

theorem runtime_le (base : Nat) (c : LocalConstraints.Constraint) (remaining written n : Nat)
    (h : ConstraintGuard.sourceLength c + remaining + base + written + 2 ≤ n) :
    runtime base c remaining written ≤ polynomial.eval n := by
  have hc := ConstraintCount.runtime_le 0 base c remaining written n (by simpa using h)
  have hw := ConstraintWriter.runtime_le base c remaining written n h
  simp only [runtime, polynomial, Polynomial.eval_add]
  omega

theorem run_blank_tail (c : LocalConstraints.Constraint) (unread : BitString) (base n : Nat)
    (word : BitString) (left : List Symbol)
    (h : ConstraintGuard.sourceLength c + unread.length + base + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        ConstraintWriter.inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread) 0 base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (StreamGuard.cursor ([true, true] ++ unread ++ ConstraintWriter.padding c.length) (base + c.length) 0
          (word ++ CNFEncoding.clauses (LocalConstraints.encode base c)) 0
          (((CNFEncoding.clauses c).map bitToSymbol).reverse ++ .mark :: left) []) := by
  obtain ⟨k, hk, ht⟩ := run c unread base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (ConstraintWriter.input_blank_tail _ _ _ _ (space base c + 0 + 2) left).symm ht
  exact ⟨k, Nat.le_trans hk (runtime_le base c unread.length word.length n h), actual, ha,
    he.trans (StreamGuard.cursor_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.CountedConstraintWriter
