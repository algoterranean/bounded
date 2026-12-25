import PNP.Intuitionistic.LiteralStep
import PNP.Problems.LocalConstraints
import PNP.TM.FramedOutputEquiv

/-!
# Write a constraint's selector clause using an actual tape-controlled loop

The 47-state machine appends all positive selectors in the requested interval,
then the frozen clause delimiter. The selector count and starting index are
unary tape data. The source count is retained, the index advances by that
count, and all previous output and exterior frames survive. An empty interval
produces the empty clause, as required by `LocalConstraints.selectors`.
-/

namespace PNP.Intuitionistic.SATArithmetic.SelectorWriter

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.Problems PNP.Complexity PNP.TM.Tape

def stream : TM 37 := FramedFor.machine (LiteralStep.body true)
def machine : TM 47 := seq stream (pair false false)

def literals (start count : Nat) : BitString := FramedFor.output (LiteralStep.body true) start count
def clause (start count : Nat) : BitString := literals start count ++ [false, false]
def space (start count : Nat) : Nat := FramedFor.space (LiteralStep.body true) start count + 2

theorem literals_zero (start : Nat) : literals start 0 = [] := rfl
theorem literals_succ (start count : Nat) :
    literals start (count + 1) = CNFEncoding.literal ⟨start, true⟩ ++ literals (start + 1) count := rfl

theorem literals_selectors (base : Nat) (c : LocalConstraints.Constraint) :
    literals base c.length = CNFEncoding.literals (LocalConstraints.selectors base c) := by
  induction c generalizing base with
  | nil => rfl
  | cons term c ih =>
      simp only [List.length_cons, literals_succ, LocalConstraints.selectors, CNFEncoding.literals, ih]

/-- This is exactly the first clause of the checked local-constraint compiler.
    The following selector guards are a separate output routine. -/
theorem clause_selectors (base : Nat) (c : LocalConstraints.Constraint) :
    clause base c.length = CNFEncoding.clauses [LocalConstraints.selectors base c] := by
  simp [clause, literals_selectors, CNFEncoding.clauses]

theorem literals_length_le (start count : Nat) :
    (literals start count).length ≤ count * (start + count + 3) := by
  apply FramedFor.output_length_le (LiteralStep.body true)
  intro i _ hi
  change i ≤ start + count * 1 at hi
  simp only [Nat.mul_one] at hi
  change (CNFEncoding.literal ⟨i, true⟩).length ≤ _
  rw [CNFEncoding.literal_length]
  change i + 3 ≤ start + count + 3
  omega

def runtime (start count written : Nat) : Nat :=
  count * FramedFor.iterationBound (LiteralStep.body true) start count written + 2 +
    (4 * (start + count) + 4 * (written + (literals start count).length) + 12)

theorem run (count start : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime start count word.length ∧
      steps machine
        ⟨.running machine.start, FramedFor.inputTape count start word (space start count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (start + count) (word ++ clause start count) (spare + 1)
          (List.replicate count .one ++ .mark :: leftFrame) rightFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := FramedFor.run (LiteralStep.body true) count start word (spare + 2) leftFrame rightFrame
  simp only [show (LiteralStep.body true).stride = 1 from rfl, Nat.mul_one] at ht
  obtain ⟨j, hj, hu⟩ := pair_run false false (start + count) (word ++ literals start count) (spare + 1)
    (List.replicate count .one ++ .mark :: leftFrame) rightFrame
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs stream (pair false false) _ _ _ i j .accept ht hu
  refine ⟨k, ?_, ?_⟩
  · simp only [List.length_append] at hj
    simp only [runtime]
    omega
  · have hc : FramedFor.space (LiteralStep.body true) start count + (spare + 2) + 1 =
        space start count + spare + 1 := by
      simp only [space]
      omega
    rw [hc] at hr
    simpa only [clause, List.append_assoc] using hr

theorem output_length_le (start count written n : Nat) (h : start + count + written ≤ n) :
    written + (literals start count).length ≤ n * n + 4 * n := by
  have hc : count ≤ n := by omega
  have hs : start + count + 3 ≤ n + 3 := by omega
  have hl := literals_length_le start count
  have hp := Nat.mul_le_mul hc hs
  have hb := Nat.le_trans hl hp
  simp only [Nat.mul_add] at hb
  have heq : n * 3 = 3 * n := Nat.mul_comm _ _
  rw [heq] at hb
  omega

def iterationPolynomial : Polynomial := [43, 54, 18, 2]

theorem iterationPolynomial_eval (n : Nat) :
    iterationPolynomial.eval n = LiteralStep.runtime n (n * n + 4 * n) + 2 * n + 4 := by
  simp only [iterationPolynomial, Polynomial.eval, LiteralStep.runtime,
    Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [Nat.reduceMul, ← Nat.mul_assoc]
  omega

theorem iterationBound_le (start count written n : Nat) (h : start + count + written ≤ n) :
    FramedFor.iterationBound (LiteralStep.body true) start count written ≤ iterationPolynomial.eval n := by
  have hm := LiteralStep.runtime_mono (show start + count ≤ n by omega) (output_length_le start count written n h)
  change LiteralStep.runtime (start + count * 1) (written + (literals start count).length) + 2 * count + 4 ≤ _
  simp only [Nat.mul_one]
  rw [iterationPolynomial_eval]
  omega

def polynomial : Polynomial := [14, 63, 58, 18, 2]

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = n * iterationPolynomial.eval n + 2 + (4 * n + 4 * (n * n + 4 * n) + 12) := by
  simp only [polynomial, iterationPolynomial, Polynomial.eval,
    Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [Nat.reduceMul, ← Nat.mul_assoc]
  omega

theorem runtime_le (start count written n : Nat) (h : start + count + written ≤ n) :
    runtime start count written ≤ polynomial.eval n := by
  have hc : count ≤ n := by omega
  have hs : start + count ≤ n := by omega
  have hp := Nat.mul_le_mul hc (iterationBound_le start count written n h)
  have hw := output_length_le start count written n h
  rw [runtime, polynomial_eval]
  omega

theorem polynomial_run (count start n : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) (h : start + count + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧
      steps machine
        ⟨.running machine.start, FramedFor.inputTape count start word (space start count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (start + count) (word ++ clause start count) (spare + 1)
          (List.replicate count .one ++ .mark :: leftFrame) rightFrame⟩ := by
  obtain ⟨k, hk, hr⟩ := run count start word spare leftFrame rightFrame
  exact ⟨k, Nat.le_trans hk (runtime_le start count word.length n h), hr⟩

theorem run_blank_tail (count start n : Nat) (word : BitString)
    (leftFrame : List Symbol) (h : start + count + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine
        ⟨.running machine.start, FramedFor.inputTape count start word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (layout (start + count) (word ++ clause start count) 0
        (List.replicate count .one ++ .mark :: leftFrame) []) := by
  obtain ⟨k, hk, ht⟩ := polynomial_run count start n word 0 leftFrame [] h
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (FramedFor.input_blank_tail count start word (space start count + 0 + 1) leftFrame).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.SelectorWriter
