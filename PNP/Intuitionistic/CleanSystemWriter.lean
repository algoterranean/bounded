import PNP.Intuitionistic.SystemCleanup

/-! Complete polynomial-time output and physical workspace cleanup for a
prepared local-constraint system. The fixed machine leaves an ordinary input
tape containing exactly the frozen SAT word. Constructing the prepared source
and base register from a raw bounded-acceptance instance remains separate. -/

namespace PNP.Intuitionistic.SATArithmetic.CleanSystemWriter

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.Problems

def machine : TM 643 := seq NormalizedSystemWriter.machine SystemCleanup.machine

theorem consumed_length (s : LocalConstraints.System) :
    (SystemWriter.consumed s).length + 1 = SystemWriter.sourceLength s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
      simp only [SystemWriter.consumed, SystemWriter.sourceLength_cons, ConstraintGuard.sourceLength,
        List.length_cons, List.length_append, List.length_map, List.length_nil]
      omega

theorem consumed_nonblank (s : LocalConstraints.System) :
    ∀ symbol ∈ SystemWriter.consumed s, symbol ≠ Symbol.blank := by
  induction s with
  | nil => simp [SystemWriter.consumed]
  | cons c s ih =>
      intro symbol hs
      simp only [SystemWriter.consumed, List.mem_cons, List.mem_append, List.mem_map] at hs
      rcases hs with rfl | ((⟨b, _, rfl⟩ | rfl | rfl | hf) | hs)
      · decide
      · cases b <;> decide
      · decide
      · decide
      · cases hf
      · exact ih symbol hs

theorem left_nonblank (s : LocalConstraints.System) :
    ∀ symbol ∈ (SystemWriter.consumed s).reverse ++ [Symbol.mark], symbol ≠ Symbol.blank := by
  intro symbol hs
  simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · exact consumed_nonblank s symbol hs
  · decide

def cleanupRuntime (base : Nat) (s : LocalConstraints.System) (remaining : Nat) : Nat :=
  SystemCleanup.runtime (SystemWriter.sourceLength s)
    (remaining + (NormalizedSystemWriter.padding base s).length) (NormalizedSystemWriter.variables base s)

def runtime (base : Nat) (s : LocalConstraints.System) (remaining written : Nat) : Nat :=
  NormalizedSystemWriter.runtime base s remaining written + cleanupRuntime base s remaining

theorem run (s : LocalConstraints.System) (extra : BitString) (base : Nat) (word : BitString) (spare : Nat) :
    ∃ k, k ≤ runtime base s extra.length word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, ConstraintWriter.inputTape (SystemWriter.source s ++ extra) 0 base word
        (NormalizedSystemWriter.space base s + spare + 5) [] []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual (initTape (word ++ LocalConstraintSAT.word base s)) := by
  obtain ⟨i, hi, ht⟩ := NormalizedSystemWriter.run s extra base word spare [] []
  obtain ⟨actual, hu, he⟩ := SystemCleanup.clean_run (extra ++ NormalizedSystemWriter.padding base s)
    (NormalizedSystemWriter.variables base s) (word ++ LocalConstraintSAT.word base s)
    (spare + LocalConstraints.alternatives s + SystemWriter.freed s + 1)
    ((SystemWriter.consumed s).reverse ++ [.mark]) (left_nonblank s)
  simp only [List.singleton_append] at ht
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs NormalizedSystemWriter.machine SystemCleanup.machine _ _ _ i _ .accept ht hu
  refine ⟨k, ?_, actual, hr, he⟩
  have hlen := consumed_length s
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hk
  simp only [runtime, cleanupRuntime]
  rw [hlen] at hk
  omega

def polynomial : Polynomial := Polynomial.add NormalizedSystemWriter.polynomial [8, 6]

theorem cleanupRuntime_le (base : Nat) (s : LocalConstraints.System) (remaining n : Nat)
    (h : SystemWriter.sourceLength s + remaining + base ≤ n) :
    cleanupRuntime base s remaining ≤ 6 * n + 8 := by
  have hu := SystemWriter.units_le_sourceLength s
  have hn := NormalizedSystemWriter.normPadding_length base s
  have hs := NormalizedSystemWriter.systemPadding_length s
  simp only [SystemWriter.units] at hu
  simp only [cleanupRuntime, SystemCleanup.runtime, NormalizedSystemWriter.padding, List.length_append,
    hn, hs, NormalizedSystemWriter.variables]
  omega

theorem runtime_le (base : Nat) (s : LocalConstraints.System) (remaining written n : Nat)
    (h : SystemWriter.sourceLength s + remaining + base + written + 2 ≤ n) :
    runtime base s remaining written ≤ polynomial.eval n := by
  have hw := NormalizedSystemWriter.runtime_le base s remaining written n h
  have hc := cleanupRuntime_le base s remaining n (by omega)
  have hp : Polynomial.eval [8, 6] n = 6 * n + 8 := by simp [Polynomial.eval, Nat.mul_comm, Nat.add_comm]
  rw [polynomial, Polynomial.eval_add, hp, runtime]
  omega

theorem run_blank_tail (s : LocalConstraints.System) (extra : BitString) (base n : Nat) (word : BitString)
    (h : SystemWriter.sourceLength s + extra.length + base + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start, ConstraintWriter.inputTape (SystemWriter.source s ++ extra) 0 base word 0 [] []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual (initTape (word ++ LocalConstraintSAT.word base s)) := by
  obtain ⟨k, hk, output, hr, he⟩ := run s extra base word 0
  obtain ⟨actual, ha, he'⟩ := run_of_tapeEquiv machine
    (ConstraintWriter.input_blank_tail _ _ _ _ (NormalizedSystemWriter.space base s + 0 + 5) []).symm hr
  exact ⟨k, Nat.le_trans hk (runtime_le base s extra.length word.length n h), actual, ha, he'.trans he⟩

end PNP.Intuitionistic.SATArithmetic.CleanSystemWriter
