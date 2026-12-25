import PNP.Intuitionistic.IntroductionStep
import PNP.TM.FramedFor

/-!
# A tape-controlled writer for all first-occurrence introduction clauses

This fixed 69-state machine reads a unary count, preserves that count, and
appends the consecutive tautologies beginning at a tape-stored index. A
temporary source hole records each return position. The 64-state body writes
one complete clause and increments the index; no loop count enters the finite
control. Output, register growth, reserved capacity, cursor and frames are
tracked throughout the execution.
-/

namespace PNP.Intuitionistic.SATArithmetic.NormalizationWriter

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Problems PNP.Complexity

def prefixBits (start count : Nat) : BitString :=
  CNFEncoding.clauses (CNF.introductions start count)

theorem prefixBits_zero (start : Nat) : prefixBits start 0 = [] := rfl

theorem prefixBits_succ (start count : Nat) :
    prefixBits start (count + 1) = IntroductionWriter.clause start ++ prefixBits (start + 1) count := by
  simp [prefixBits, CNF.introductions, CNFEncoding.clauses, IntroductionWriter.clause, List.append_assoc]

theorem prefixBits_length (start count : Nat) :
    (prefixBits start count).length = count * (2 * start + count + 7) :=
  CNFEncoding.introductions_length start count

/-- One extra cell per iteration accounts for the growing index register. -/
def space (start count : Nat) : Nat := count + (prefixBits start count).length

theorem space_eq (start count : Nat) : space start count = count * (2 * start + count + 8) := by
  simp only [space, prefixBits_length, Nat.mul_add]
  omega

theorem space_zero (start : Nat) : space start 0 = 0 := rfl

theorem space_succ (start count : Nat) :
    space start (count + 1) = 2 * start + 9 + space (start + 1) count := by
  simp only [space, prefixBits_succ, List.length_append, IntroductionWriter.clause_length]
  omega

/-- The generic controller receives a concrete body together with its actual
    execution theorem. The output specification is not a machine primitive. -/
def body : FramedFor.Body 64 where
  machine := IntroductionStep.machine
  emit := IntroductionWriter.clause
  runtime := IntroductionStep.runtime
  runtime_mono := IntroductionStep.runtime_mono
  run := by
    intro index word spare leftFrame rightFrame
    simpa [IntroductionWriter.clause_length, Nat.add_assoc] using
      IntroductionStep.run index word spare leftFrame rightFrame

def machine : TM 69 := FramedFor.machine body

def inputTape := FramedFor.inputTape

/-- The generic loop emits exactly the frozen introduction-clause sequence. -/
theorem output_eq (start count : Nat) : FramedFor.output body start count = prefixBits start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      change IntroductionWriter.clause start ++ FramedFor.output body (start + 1) count = _
      rw [ih, prefixBits_succ]

theorem space_body (start count : Nat) : FramedFor.space body start count = space start count := by
  rw [FramedFor.space, output_eq]
  change count * 1 + (prefixBits start count).length = space start count
  simp only [Nat.mul_one, space]

/-- A common per-iteration bound, evaluated at the final index and final
    output length, controls every earlier call and both outer scans. -/
def iterationBound (start count written : Nat) : Nat :=
  IntroductionStep.runtime (start + count) (written + (prefixBits start count).length) + 2 * count + 4

theorem iterationBound_body (start count written : Nat) :
    FramedFor.iterationBound body start count written = iterationBound start count written := by
  rw [FramedFor.iterationBound, output_eq]
  change IntroductionStep.runtime (start + count * 1) _ + 2 * count + 4 = _
  simp only [Nat.mul_one, iterationBound]

/-- Begin on the outer count's left mark, finish on the index's left mark.
    The original count remains intact to the left of that output anchor. -/
theorem run (count start : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ count * iterationBound start count word.length + 2 ∧
      steps machine
        ⟨.running machine.start, inputTape count start word (space start count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (start + count) (word ++ prefixBits start count) (spare + 1)
          (List.replicate count .one ++ .mark :: leftFrame) rightFrame⟩ := by
  have hr := FramedFor.run body count start word spare leftFrame rightFrame
  simpa only [machine, inputTape, space_body, iterationBound_body, output_eq,
    show body.stride = 1 from rfl, Nat.mul_one] using hr

/-- A bound on final output size for all starting indices, counts and
    existing outputs whose combined length is at most `n`. -/
theorem output_length_le (start count written n : Nat) (h : start + count + written ≤ n) :
    written + (prefixBits start count).length ≤ 2 * n * n + 8 * n := by
  have hc : count ≤ n := by omega
  have hw : written ≤ n := by omega
  have hp := Nat.mul_le_mul hc (show 2 * start + count + 7 ≤ 2 * n + 7 by omega)
  have heq : n * (2 * n + 7) = 2 * n * n + 7 * n := by
    simp [Nat.mul_add, Nat.mul_comm]
  rw [heq] at hp
  rw [prefixBits_length]
  omega

def iterationPolynomial : Polynomial := [131, 208, 74, 8]

theorem iterationPolynomial_eval (n : Nat) :
    iterationPolynomial.eval n = IntroductionStep.runtime n (2 * n * n + 8 * n) + 2 * n + 4 := by
  simp only [iterationPolynomial, Polynomial.eval, IntroductionStep.runtime,
    Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [Nat.reduceMul, ← Nat.mul_assoc]
  omega

theorem iterationBound_le (start count written n : Nat) (h : start + count + written ≤ n) :
    iterationBound start count written ≤ iterationPolynomial.eval n := by
  have hm := IntroductionStep.runtime_mono (show start + count ≤ n by omega)
    (output_length_le start count written n h)
  rw [iterationBound, iterationPolynomial_eval]
  omega

/-- A degree-four runtime bound for the actual fixed-state writer. -/
def polynomial : Polynomial := [2, 131, 208, 74, 8]

theorem polynomial_eval (n : Nat) : polynomial.eval n = n * iterationPolynomial.eval n + 2 := by
  change 2 + n * iterationPolynomial.eval n = n * iterationPolynomial.eval n + 2
  omega

theorem runtime_le (start count written n : Nat) (h : start + count + written ≤ n) :
    count * iterationBound start count written + 2 ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega) (iterationBound_le start count written n h)
  rw [polynomial_eval]
  omega

theorem polynomial_run (count start n : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) (h : start + count + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧
      steps machine
        ⟨.running machine.start, inputTape count start word (space start count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (start + count) (word ++ prefixBits start count) (spare + 1)
          (List.replicate count .one ++ .mark :: leftFrame) rightFrame⟩ := by
  obtain ⟨k, hk, hr⟩ := run count start word spare leftFrame rightFrame
  exact ⟨k, Nat.le_trans hk (runtime_le start count word.length n h), hr⟩

/-- The exact normalization prefix needed before the compiled CNF body. -/
theorem initial_run (count spare : Nat) (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ polynomial.eval count ∧
      steps machine
        ⟨.running machine.start, inputTape count 0 [] (count * (count + 8) + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout count (CNFEncoding.clauses (CNF.introductions 0 count)) (spare + 1)
          (List.replicate count .one ++ .mark :: leftFrame) rightFrame⟩ := by
  simpa only [space_eq, Nat.mul_zero, Nat.zero_add, List.length_nil, Nat.add_zero,
    List.nil_append, prefixBits] using
    polynomial_run count 0 count [] spare leftFrame rightFrame (by simp)

theorem prefixBits_normalize (count : Nat) (formula : CNF.Formula) :
    prefixBits 0 count ++ CNFEncoding.encode formula = CNFEncoding.encode (CNF.normalize count formula) := by
  simp [prefixBits, CNFEncoding.encode, CNF.normalize, CNFEncoding.clauses_append, List.append_assoc]

end PNP.Intuitionistic.SATArithmetic.NormalizationWriter
