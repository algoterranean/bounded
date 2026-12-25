import PNP.Intuitionistic.LiteralWriter

/-!
# Write one first-occurrence normalization clause

A fixed 54-state machine appends `(x_index ∨ ¬x_index)` and its clause boundary
in the frozen encoding, using the same preserved unary index for both signs.
It is a component of normalization: enumerating the successive indices still
requires a tape-controlled outer loop and register increment operation.
-/

namespace PNP.Intuitionistic.SATArithmetic.IntroductionWriter

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.Problems PNP.Complexity

def machine : TM 54 := seq (LiteralWriter.machine true)
  (seq (LiteralWriter.machine false) (pair false false))

def clause (index : Nat) : BitString :=
  CNFEncoding.literals (CNF.tautology index) ++ [false, false]

theorem clause_length (index : Nat) : (clause index).length = 2 * index + 8 := by
  simp [clause, CNF.tautology, CNFEncoding.literals, CNFEncoding.literal_length]
  omega

def runtime (index written : Nat) : Nat :=
  6 * index * index + 4 * index * written + 56 * index + 16 * written + 102

/-- Both literal signs use the same tape register. All previous output and
    exterior workspace is preserved, including a frame directly after the
    consumed blank capacity. -/
theorem run (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧
      steps machine
        ⟨.running machine.start, layout index word (2 * index + 8 + spare) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout index (word ++ clause index) spare leftFrame rightFrame⟩ := by
  let first := word ++ CNFEncoding.literal ⟨index, true⟩
  let second := first ++ CNFEncoding.literal ⟨index, false⟩
  obtain ⟨kp, hkp, hp⟩ := LiteralWriter.run true index word (index + 3 + (spare + 2)) leftFrame rightFrame
  obtain ⟨kn, hkn, hn⟩ := LiteralWriter.run false index first (spare + 2) leftFrame rightFrame
  obtain ⟨kb, hkb, hb⟩ := pair_run false false index second spare leftFrame rightFrame
  obtain ⟨kt, hkt, ht⟩ := seq_bounded_runs (LiteralWriter.machine false)
    (pair false false) _ _ _ kn kb .accept hn hb
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (LiteralWriter.machine true)
    (seq (LiteralWriter.machine false) (pair false false)) _ _ _ kp kt .accept hp ht
  refine ⟨k, ?_, ?_⟩
  · have htime : LiteralWriter.runtime index word.length +
        (LiteralWriter.runtime index first.length + (4 * index + 4 * second.length + 12)) =
        runtime index word.length := by
      simp only [first, second, List.length_append, CNFEncoding.literal_length,
        LiteralWriter.runtime, runtime, Nat.mul_add, Nat.add_mul,
        Nat.mul_left_comm, Nat.mul_comm]
      simp only [Nat.reduceMul, ← Nat.mul_assoc]
      omega
    omega
  · have hcapacity : index + 3 + (index + 3 + (spare + 2)) = 2 * index + 8 + spare := by omega
    rw [hcapacity] at hr
    have hout : second ++ [false, false] = word ++ clause index := by
      simp [second, first, clause, CNF.tautology, CNFEncoding.literals, List.append_assoc]
    rw [hout] at hr
    exact hr

def polynomial : Polynomial := [102, 56, 10]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 10 * n * n + 56 * n + 102 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm]

/-- One polynomial controls every index and existing output of combined
    length at most `n`. The deliberately loose quadratic is composable. -/
theorem runtime_le (index written n : Nat) (h : index + written ≤ n) :
    runtime index written ≤ polynomial.eval n := by
  have hi : index ≤ n := by omega
  have hw : written ≤ n := by omega
  have hii := Nat.mul_le_mul hi hi
  have hiw := Nat.mul_le_mul hi hw
  rw [runtime, polynomial_eval]
  simp only [Nat.mul_assoc]
  omega

theorem polynomial_run (index n : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) (h : index + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧
      steps machine
        ⟨.running machine.start, layout index word (2 * index + 8 + spare) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout index (word ++ clause index) spare leftFrame rightFrame⟩ := by
  obtain ⟨k, hk, hr⟩ := run index word spare leftFrame rightFrame
  exact ⟨k, Nat.le_trans hk (runtime_le index word.length n h), hr⟩

end PNP.Intuitionistic.SATArithmetic.IntroductionWriter
