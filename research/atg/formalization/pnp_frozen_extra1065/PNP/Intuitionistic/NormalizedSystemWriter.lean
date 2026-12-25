import PNP.Intuitionistic.NormalizationPrepare
import PNP.Intuitionistic.SystemFinish
import PNP.Intuitionistic.LocalConstraintSAT

/-! A fixed 637-state machine emits the complete frozen SAT word for a
prepared tagged local-constraint system. It computes alternative totals,
normalizes original and selector variables, writes all compiled clauses and
appends the final 11 marker. Raw tableau-source generation and clean-tape
finalization remain separate; this theorem retains the source workspace. -/

namespace PNP.Intuitionistic.SATArithmetic.NormalizedSystemWriter

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.Problems

def finish : TM 450 := seq SystemWriter.machine SystemFinish.machine
def write : TM 594 := seq NormalizationPrepare.machine finish
def machine : TM 637 := seq SystemCount.machine write

def variables (base : Nat) (s : LocalConstraints.System) : Nat := base + LocalConstraints.alternatives s
def normPadding (base : Nat) (s : LocalConstraints.System) : BitString :=
  NormalizationPrepare.padding (LocalConstraints.alternatives s) (variables base s)
def padding (base : Nat) (s : LocalConstraints.System) : BitString := normPadding base s ++ SystemWriter.padding s
def prefixBits (base : Nat) (s : LocalConstraints.System) : BitString := NormalizationWriter.prefixBits 0 (variables base s)
def space (base : Nat) (s : LocalConstraints.System) : Nat :=
  2 * LocalConstraints.alternatives s + NormalizationWriter.space 0 (variables base s) + SystemWriter.space base s

theorem output_word (base : Nat) (s : LocalConstraints.System) :
    prefixBits base s ++ SystemWriter.output base s ++ [true, true] = LocalConstraintSAT.word base s := by
  simpa [prefixBits, variables, LocalConstraintSAT.word, LocalConstraintSAT.variables,
    SystemWriter.output, CNFEncoding.encode, List.append_assoc] using
    NormalizationWriter.prefixBits_normalize (variables base s) (LocalConstraints.compile base s)

def runtime (base : Nat) (s : LocalConstraints.System) (remaining written : Nat) : Nat :=
  SystemCount.runtime 0 base s remaining written +
  NormalizationPrepare.runtime (SystemWriter.sourceLength s + remaining) (LocalConstraints.alternatives s) base written +
  SystemWriter.runtime base s (remaining + (normPadding base s).length) (written + (prefixBits base s).length) +
  SystemFinish.runtime (remaining + (padding base s).length) (variables base s)
    (written + (prefixBits base s).length + (SystemWriter.output base s).length)

theorem run (s : LocalConstraints.System) (extra : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base s extra.length word.length ∧
      steps machine ⟨.running machine.start, ConstraintWriter.inputTape (SystemWriter.source s ++ extra) 0 base word
        (space base s + spare + 5) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor ([true] ++ extra ++ padding base s) 0 (variables base s)
          (word ++ LocalConstraintSAT.word base s) (spare + LocalConstraints.alternatives s + SystemWriter.freed s + 1)
          ((SystemWriter.consumed s).reverse ++ .mark :: left) right⟩ := by
  let a := LocalConstraints.alternatives s
  let total := variables base s
  let ns := NormalizationWriter.space 0 total
  let ss := SystemWriter.space base s
  let prefixWord := word ++ prefixBits base s
  let source := SystemWriter.source s ++ extra
  obtain ⟨i, hi, hiRun⟩ := SystemCount.run s extra 0 base word (a + ns + ss + spare + 4) left right
  simp only [Nat.zero_add] at hiRun
  obtain ⟨j, hj, hjRun⟩ := NormalizationPrepare.run source a base word (ss + spare + 2) left right
  have hcap : a + ns + ss + spare + 4 + 1 = a + ns + (ss + spare + 2) + 3 := by omega
  rw [hcap] at hiRun
  obtain ⟨l, hl, hlRun⟩ := SystemWriter.run s (extra ++ normPadding base s) base prefixWord (spare + a + 2) (.mark :: left) right
  have hcap' : ss + spare + 2 + a + 1 = ss + (spare + a + 2) + 1 := by omega
  rw [hcap'] at hjRun
  obtain ⟨m, hm, hmRun⟩ := SystemFinish.run (extra ++ padding base s) total (prefixWord ++ SystemWriter.output base s)
    (spare + a + SystemWriter.freed s + 1) ((SystemWriter.consumed s).reverse ++ .mark :: left) right
  have hlRun' := hlRun
  simp only [padding, a, List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at hlRun' hmRun
  obtain ⟨o, ho, hoRun⟩ := seq_bounded_runs SystemWriter.machine SystemFinish.machine _ _ _ l m .accept hlRun' hmRun
  have hjRun' := hjRun
  simp only [source, a, ss, List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at hjRun'
  have hoRun' := hoRun
  simp only [normPadding, prefixBits, prefixWord, total, variables, List.append_assoc] at hoRun'
  obtain ⟨p, hp, hpRun⟩ := seq_bounded_runs NormalizationPrepare.machine finish _ _ _ j o .accept hjRun' hoRun'
  have hstartcap : a + (a + ns + ss + spare + 4) + 1 = space base s + spare + 5 := by
    simp only [space, a, ns, ss, total, variables]
    omega
  rw [hstartcap] at hiRun
  simp only [a, ns, ss, total, variables, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at hiRun
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs SystemCount.machine write _ _ _ i p .accept hiRun hpRun
  refine ⟨k, ?_, ?_⟩
  · simp only [source, prefixWord, List.length_append,
      prefixBits, normPadding, padding, total, variables, a] at hj hl hm
    simp only [runtime, prefixBits, normPadding, padding, SystemWriter.sourceLength, List.length_append, variables]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at *
    omega
  · have hout := output_word base s
    simp only [prefixBits, variables, List.append_assoc] at hout
    simpa only [total, variables, padding, prefixBits, normPadding, List.singleton_append,
      List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, hout] using hr

theorem normPadding_length (base : Nat) (s : LocalConstraints.System) :
    (normPadding base s).length = 2 + LocalConstraints.alternatives s + variables base s := by
  simp [normPadding, NormalizationPrepare.padding]
  omega

theorem systemPadding_length (s : LocalConstraints.System) :
    (SystemWriter.padding s).length = s.length + LocalConstraints.alternatives s := by
  induction s with
  | nil => rfl
  | cons c s ih => simp [SystemWriter.padding, ConstraintWriter.padding, LocalConstraints.alternatives, ih]; omega

def bodySizePolynomial : Polynomial := [2, 11, 2]
def finalSizePolynomial : Polynomial := [2, 24, 3]

theorem bodySizePolynomial_eval (n : Nat) : bodySizePolynomial.eval n = 2 * n * n + 11 * n + 2 := by
  simp [bodySizePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem finalSizePolynomial_eval (n : Nat) : finalSizePolynomial.eval n = 3 * n * n + 24 * n + 2 := by
  simp [finalSizePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

def polynomial : Polynomial := Polynomial.add
  (Polynomial.add SystemCount.polynomial (Polynomial.compose NormalizationPrepare.polynomial [0, 2]))
  (Polynomial.add (Polynomial.compose SystemWriter.polynomial bodySizePolynomial)
    (Polynomial.compose SystemFinish.polynomial finalSizePolynomial))

theorem polynomial_eval (n : Nat) : polynomial.eval n =
    SystemCount.polynomial.eval n + NormalizationPrepare.polynomial.eval (2 * n) +
      (SystemWriter.polynomial.eval (2 * n * n + 11 * n + 2) +
        SystemFinish.polynomial.eval (3 * n * n + 24 * n + 2)) := by
  have he : Polynomial.eval [0, 2] n = 2 * n := by simp [Polynomial.eval, Nat.mul_comm]
  simp only [polynomial, Polynomial.eval_add, Polynomial.eval_compose, he, bodySizePolynomial_eval, finalSizePolynomial_eval]

theorem runtime_le (base : Nat) (s : LocalConstraints.System) (remaining written n : Nat)
    (h : SystemWriter.sourceLength s + remaining + base + written + 2 ≤ n) :
    runtime base s remaining written ≤ polynomial.eval n := by
  have hu := SystemWriter.units_le_sourceLength s
  simp only [SystemWriter.units] at hu
  have hc := SystemCount.runtime_le 0 base s remaining written n (by simpa using h)
  have hn := NormalizationPrepare.runtime_le (SystemWriter.sourceLength s + remaining) (LocalConstraints.alternatives s) base written (2 * n) (by omega)
  have hw := NormalizationWriter.output_length_le 0 (variables base s) written n (by simp only [variables]; omega)
  have hpad := normPadding_length base s
  have hsysPad := systemPadding_length s
  have hm := SystemWriter.measure_le base s remaining written n h
  simp only [SystemWriter.measure] at hm
  have hb := SystemWriter.runtime_le base s (remaining + (normPadding base s).length) (written + (prefixBits base s).length)
    (2 * n * n + 11 * n + 2) (by simp only [prefixBits, variables] at *; omega)
  have hf := SystemFinish.runtime_le (remaining + (padding base s).length) (variables base s)
    (written + (prefixBits base s).length + (SystemWriter.output base s).length) (3 * n * n + 24 * n + 2)
    (by simp only [padding, List.length_append, prefixBits, variables, Nat.mul_assoc] at *; omega)
  rw [runtime, polynomial_eval]
  omega

theorem run_blank_tail (s : LocalConstraints.System) (extra : BitString) (base n : Nat)
    (word : BitString) (left : List Symbol)
    (h : SystemWriter.sourceLength s + extra.length + base + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start, ConstraintWriter.inputTape (SystemWriter.source s ++ extra) 0 base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (StreamGuard.cursor ([true] ++ extra ++ padding base s) 0 (variables base s)
          (word ++ LocalConstraintSAT.word base s) 0 ((SystemWriter.consumed s).reverse ++ .mark :: left) []) := by
  obtain ⟨k, hk, ht⟩ := run s extra base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (ConstraintWriter.input_blank_tail _ _ _ _ (space base s + 0 + 5) left).symm ht
  exact ⟨k, Nat.le_trans hk (runtime_le base s extra.length word.length n h), actual, ha,
    he.trans (StreamGuard.cursor_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.NormalizedSystemWriter
