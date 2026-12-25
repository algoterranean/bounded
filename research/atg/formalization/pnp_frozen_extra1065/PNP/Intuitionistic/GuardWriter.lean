import PNP.Intuitionistic.RemoteLiteralWriter
import PNP.Problems.LocalConstraints

/-!
# Write one selector guard from two separate tape-stored indices

For either fixed literal sign, this 63-state machine appends the clause
`not selector or literal`. It reads the selector from the outer register and
the source literal's index from the inner register. Both values and both
exterior frames are preserved. The accepting exit restores the outer anchor.
-/

namespace PNP.Intuitionistic.SATArithmetic.GuardWriter

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Problems PNP.Complexity PNP.TM.Tape

def tail (positive : Bool) : TM 34 := seq (LiteralWriter.machine positive) (seq (pair false false) outward)
def machine (positive : Bool) : TM 63 := seq (RemoteLiteralWriter.machine false) (tail positive)

def clause (selector index : Nat) (positive : Bool) : BitString :=
  CNFEncoding.clauses [[⟨selector, false⟩, ⟨index, positive⟩]]

theorem clause_length (selector index : Nat) (positive : Bool) :
    (clause selector index positive).length = selector + index + 8 := by
  simp [clause, CNFEncoding.clauses, CNFEncoding.literals, CNFEncoding.literal_length]
  omega

theorem clause_guard (selector : Nat) (l : CNF.Literal) :
    clause selector l.index l.positive = CNFEncoding.clauses (LocalConstraints.guards selector [[l]]) := by
  cases l
  simp [clause, LocalConstraints.guards]

def runtime (selector index written : Nat) : Nat :=
  RemoteLiteralWriter.runtime selector index written + LiteralWriter.runtime index (written + selector + 3) +
    8 * index + 4 * written + 5 * selector + 38

theorem run (positive : Bool) (selector index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime selector index word.length ∧
      steps (machine positive)
        ⟨.running (machine positive).start, FramedFor.inputTape selector index word
          (selector + index + 8 + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape selector index (word ++ clause selector index positive)
          (spare + 1) leftFrame rightFrame⟩ := by
  let first := word ++ CNFEncoding.literal ⟨selector, false⟩
  let second := first ++ CNFEncoding.literal ⟨index, positive⟩
  obtain ⟨a, ha, ht⟩ := RemoteLiteralWriter.run false selector index word (index + 5 + spare) leftFrame rightFrame
  obtain ⟨b, hb, hu⟩ := LiteralWriter.run positive index first (spare + 3) (innerFrame selector leftFrame) rightFrame
  obtain ⟨c, hc, hv⟩ := pair_run false false index second (spare + 1) (innerFrame selector leftFrame) rightFrame
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs (pair false false) outward _ _ _ c (selector + 2) .accept hv
    (outward_run selector index (second ++ [false, false]) (spare + 1) leftFrame rightFrame)
  obtain ⟨e, he, hx⟩ := seq_bounded_runs (LiteralWriter.machine positive) (seq (pair false false) outward)
    _ _ _ b d .accept hu hw
  have hmiddle : index + 5 + spare + 1 = index + 3 + (spare + 3) := by omega
  rw [hmiddle] at ht
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (RemoteLiteralWriter.machine false) (tail positive)
    _ _ _ a e .accept ht hx
  refine ⟨k, ?_, ?_⟩
  · have htime : RemoteLiteralWriter.runtime selector index word.length + LiteralWriter.runtime index first.length +
        (4 * index + 4 * second.length + 12) + (selector + 2) = runtime selector index word.length := by
      simp only [runtime, first, second, List.length_append, CNFEncoding.literal_length, Nat.mul_add, Nat.add_assoc]
      omega
    omega
  · have hcapacity : selector + 3 + (index + 5 + spare) + 1 = selector + index + 8 + spare + 1 := by omega
    rw [hcapacity] at hr
    have hout : second ++ [false, false] = word ++ clause selector index positive := by
      simp [second, first, clause, CNFEncoding.clauses, CNFEncoding.literals, List.append_assoc]
    rwa [hout] at hr

def polynomial : Polynomial := [155, 55, 6]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 6 * n * n + 55 * n + 155 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm]

theorem runtime_le (selector index written n : Nat) (h : selector + index + written ≤ n) :
    runtime selector index written ≤ polynomial.eval n := by
  have hs := RemoteLiteralWriter.runtime_le selector index written n h
  have hi := LiteralWriter.runtime_le index (written + selector + 3) (n + 3) (by omega)
  rw [RemoteLiteralWriter.polynomial_eval] at hs
  have he : LiteralWriter.polynomial.eval (n + 3) = 2 * n * n + 28 * n + 90 := by
    rw [LiteralWriter.polynomial_eval]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm]
    simp only [Nat.reduceMul, ← Nat.mul_assoc]
    omega
  rw [he] at hi
  rw [runtime, polynomial_eval]
  simp only [Nat.mul_assoc] at hs hi ⊢
  omega

theorem polynomial_run (positive : Bool) (selector index n : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) (h : selector + index + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧
      steps (machine positive)
        ⟨.running (machine positive).start, FramedFor.inputTape selector index word
          (selector + index + 8 + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape selector index (word ++ clause selector index positive)
          (spare + 1) leftFrame rightFrame⟩ := by
  obtain ⟨k, hk, hr⟩ := run positive selector index word spare leftFrame rightFrame
  exact ⟨k, Nat.le_trans hk (runtime_le selector index word.length n h), hr⟩

theorem run_blank_tail (positive : Bool) (selector index n : Nat) (word : BitString)
    (leftFrame : List Symbol) (h : selector + index + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps (machine positive)
        ⟨.running (machine positive).start, FramedFor.inputTape selector index word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (FramedFor.inputTape selector index (word ++ clause selector index positive) 0 leftFrame []) := by
  obtain ⟨k, hk, ht⟩ := polynomial_run positive selector index n word 0 leftFrame [] h
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine positive)
    (FramedFor.input_blank_tail selector index word (selector + index + 8 + 0 + 1) leftFrame).symm ht
  exact ⟨k, hk, actual, ha, he.trans (FramedFor.input_blank_tail _ _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.GuardWriter
