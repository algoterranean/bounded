import PNP.TM.InputBackup
import PNP.TM.StateBound

/-!
# Construct the state-dependent bound from standard raw input

The 274-state machine first backs up the complete input, then constructs
the bound on the working copy. Its budget includes boundary creation,
allocation, suffix shifts, and counting. The master survives both outcomes.
-/

namespace PNP.TM.InputStateBound

open PNP.Strings PNP.Complexity

def machine : TM 274 := seq InputBackup.machine StateBound.machine

def timePolynomial : Polynomial := [664, 276, 30]

def sourceFrame (input : BitString) : List Symbol :=
  (input.map bitToSymbol).reverse ++ [.mark]

theorem backup_bound_layout (input : BitString) :
    BinaryCopy.copiedTape input 1 [.mark] [] = StateBound.inputTape input (sourceFrame input) := by
  simp [BinaryCopy.copiedTape, StateBound.inputTape, sourceFrame]

/-- A total raw-input execution with the exact constructed or rejecting tape. -/
theorem bound_run (input : BitString) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (PrefixCode.parseNat input).isSome then .accept else .reject),
          StateBound.resultTape input (sourceFrame input)⟩ := by
  obtain ⟨i, hi, hbackup⟩ := InputBackup.backup_run input
  rw [backup_bound_layout] at hbackup
  obtain ⟨j, hj, hbound⟩ := StateBound.run input (sourceFrame input)
  obtain ⟨k, hk, hrun⟩ := seq_bounded_runs InputBackup.machine StateBound.machine (initTape input) _ _ i j
    (if (PrefixCode.parseNat input).isSome then .accept else .reject) hbackup hbound
  refine ⟨k, Nat.le_trans hk ?_, hrun⟩
  have hsum := Nat.add_le_add hi hj
  have hpoly : Polynomial.eval InputBackup.timePolynomial input.length +
      26 * (input.length + 5) * (input.length + 5) = Polynomial.eval timePolynomial input.length := by
    simp only [InputBackup.timePolynomial, timePolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul,
      Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc]
    have hsq : 26 * input.length * input.length = input.length * input.length * 26 := by
      rw [Nat.mul_comm 26 input.length, Nat.mul_assoc, Nat.mul_comm 26 input.length, ← Nat.mul_assoc]
    rw [hsq]
    omega
  rwa [hpoly] at hsum

theorem bound_preserves_source (input : BitString) :
    ∃ k before, k ≤ Polynomial.eval timePolynomial input.length ∧
      (steps machine (initConfig machine input) k).IsHalted ∧
      (steps machine (initConfig machine input) k).tape.left =
        before ++ .mark :: ((input.map bitToSymbol).reverse ++ [.mark]) := by
  obtain ⟨k, hk, ht⟩ := bound_run input
  obtain ⟨before, _, hf, _⟩ := StateBound.result_keepsFrames input (sourceFrame input)
  refine ⟨k, before, hk, ?_, ?_⟩
  · rw [ht]
    exact ⟨_, rfl⟩
  · simpa only [ht, sourceFrame] using hf

theorem parsed_bound_run (input suffix : BitString) (count : Nat)
    (hparse : PrefixCode.parseNat input = some (count, suffix)) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted .accept, StateBound.outputTape count suffix (sourceFrame input)⟩ := by
  simpa only [StateBound.resultTape, hparse] using bound_run input

theorem accepts_iff (input : BitString) :
    (∃ k, (steps machine (initConfig machine input) k).state = .halted .accept) ↔
      (PrefixCode.parseNat input).isSome = true := by
  obtain ⟨k, _, ht⟩ := bound_run input
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : (PrefixCode.parseNat input).isSome = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

end PNP.TM.InputStateBound
