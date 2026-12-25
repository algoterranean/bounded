import PNP.Intuitionistic.OneHotPatternWriter
import PNP.TM.FramedTransfer

/-! Enumerate all remaining alternatives of a nonempty one-hot field. A fixed
186-state machine writes a pattern, transfers one unary cell from the suffix
count to the prefix count, and repeats. Field width and indices are tape data. -/

namespace PNP.Intuitionistic.SATArithmetic.OneHotFieldWriter

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.Complexity PNP.Problems

def bits (before : Nat) : Nat → Nat → BitString
  | 0, base => OneHotPatternWriter.bits before 0 base
  | after + 1, base => OneHotPatternWriter.bits before (after + 1) base ++ bits (before + 1) after base

def space (before : Nat) : Nat → Nat → Nat
  | 0, base => OneHotPatternWriter.space before 0 base
  | after + 1, base => OneHotPatternWriter.space before (after + 1) base + space (before + 1) after base

def freed (before : Nat) : Nat → Nat
  | 0 => before + 1
  | after + 1 => before + after + 2 + freed (before + 1) after

def runtime (before : Nat) : Nat → Nat → Nat → Nat
  | 0, base, written => OneHotPatternWriter.runtime before 0 base written + 2 * before + 5
  | after + 1, base, written => OneHotPatternWriter.runtime before (after + 1) base written + 2 * before + 5 +
      runtime (before + 1) after base (written + (OneHotPatternWriter.bits before (after + 1) base).length)

theorem bits_remaining (before after base : Nat) :
    bits before after base = CNFEncoding.clauses
      ((List.range (after + 1)).map fun i => OneHot.pattern base (before + after + 1) (before + i)) := by
  induction after generalizing before with
  | zero => simpa [bits] using OneHotPatternWriter.bits_pattern before 0 base
  | succ after ih =>
      conv => rhs; rw [List.range_succ_eq_map]
      rw [bits, OneHotPatternWriter.bits_pattern, ih]
      simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero, Nat.succ_eq_add_one,
        CNFEncoding.clauses, List.append_nil, List.append_assoc, Nat.add_left_comm, Nat.add_comm]

theorem bits_field (count base : Nat) :
    bits 0 count base = CNFEncoding.clauses (OneHot.field base (count + 1)) := by
  simpa only [OneHot.field, Nat.zero_add] using bits_remaining 0 count base

theorem freed_eq (before after : Nat) : freed before after = (after + 1) * (before + after + 1) := by
  induction after generalizing before with
  | zero => simp [freed]
  | succ after ih =>
      simp only [freed, ih, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      omega

theorem space_eq (before after base : Nat) :
    space before after base = (bits before after base).length + freed before after := by
  induction after generalizing before with
  | zero => simp only [space, bits, freed, OneHotPatternWriter.space_eq]; omega
  | succ after ih =>
      simp only [space, bits, freed, OneHotPatternWriter.space_eq, ih, List.length_append]
      omega

def body : TM 186 := seq OneHotPatternWriter.machine FramedTransfer.machine
def resume : HaltState → MachineState 186
  | .accept => .running body.start
  | .reject => .halted .accept

def machine : TM 186 where
  start := body.start
  transition := fun q s =>
    let tr := body.transition q s
    ⟨Subroutine.mapState id resume tr.nextState, tr.write, tr.move⟩

theorem embedded_transition (q : Fin 186) (s : Symbol) :
    machine.transition q s =
      ⟨Subroutine.mapState id resume (body.transition q s).nextState,
        (body.transition q s).write, (body.transition q s).move⟩ := rfl

theorem run (before after base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime before after base word.length ∧
      steps machine ⟨.running machine.start,
        RemoteAdd.inputTape before after base word (space before after base + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape (before + after) 0 base (word ++ bits before after base)
          (spare + freed before after + 1) left right⟩ := by
  induction after generalizing before word spare with
  | zero =>
      obtain ⟨a, ha, ht⟩ := OneHotPatternWriter.run before 0 base word spare left right
      have hu := FramedTransfer.exhausted before [] 0 left
        (RemoteAdd.suffix base (word ++ OneHotPatternWriter.bits before 0 base) (spare + before + 0 + 2) right)
      obtain ⟨b, hb, hv⟩ := seq_bounded_runs OneHotPatternWriter.machine FramedTransfer.machine _ _ _
        a (2 * before + 5) .reject ht hu
      obtain ⟨k, hk, hr⟩ := Subroutine.bounded_run body machine id resume embedded_transition _ _ b .reject hv
      refine ⟨k, by simp only [runtime]; omega, ?_⟩
      simpa only [machine, resume, id_eq, space, bits, freed, Nat.add_zero, Nat.add_assoc] using hr
  | succ after ih =>
      obtain ⟨a, ha, ht⟩ := OneHotPatternWriter.run before (after + 1) base word
        (space (before + 1) after base + spare) left right
      have hu := FramedTransfer.successor before after [] 0 left
        (RemoteAdd.suffix base (word ++ OneHotPatternWriter.bits before (after + 1) base)
          (space (before + 1) after base + spare + before + (after + 1) + 2) right)
      obtain ⟨b, hb, hv⟩ := seq_bounded_runs OneHotPatternWriter.machine FramedTransfer.machine _ _ _
        a (2 * before + 5) .accept ht hu
      obtain ⟨c, hc, hw⟩ := Subroutine.bounded_run body machine id resume embedded_transition _ _ b .accept hv
      obtain ⟨d, hd, hx⟩ := ih (before + 1) (word ++ OneHotPatternWriter.bits before (after + 1) base)
        (spare + before + after + 2)
      have hcap : space (before + 1) after base + spare + before + (after + 1) + 2 =
          space (before + 1) after base + (spare + before + after + 2) + 1 := by omega
      rw [hcap] at hw
      have hr := chain hw hx
      refine ⟨c + d, ?_, ?_⟩
      · simp only [runtime, List.length_append] at hd ⊢
        omega
      · simpa only [machine, resume, id_eq, space, bits, freed, List.append_assoc,
          Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

theorem bits_length_le (before after base n : Nat) (h : base + before + after + 1 ≤ n) :
    (bits before after base).length ≤ (after + 1) * (n * n + 3 * n + 2) := by
  induction after generalizing before with
  | zero => simpa only [bits, Nat.zero_add, Nat.one_mul] using OneHotPatternWriter.bits_length_le before 0 base n h
  | succ after ih =>
      have hp := OneHotPatternWriter.bits_length_le before (after + 1) base n h
      have hr := ih (before + 1) (by omega)
      simp only [bits, List.length_append, Nat.add_mul, Nat.one_mul]
      simp only [Nat.add_mul, Nat.one_mul] at hr
      omega

def measure (before after base written : Nat) : Nat :=
  base + before + after + written + (bits before after base).length + 1

theorem next_measure (before after base written : Nat) :
    measure (before + 1) after base (written + (OneHotPatternWriter.bits before (after + 1) base).length) =
      measure before (after + 1) base written := by
  simp only [measure, bits, List.length_append]
  omega

def iterationPolynomial : Polynomial := Polynomial.add OneHotPatternWriter.polynomial [5, 2]

theorem iterationPolynomial_eval (n : Nat) :
    iterationPolynomial.eval n = OneHotPatternWriter.polynomial.eval n + 2 * n + 5 := by
  simp [iterationPolynomial, Polynomial.eval_add, Polynomial.eval, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem runtime_uniform (before after base written n : Nat) (h : measure before after base written ≤ n) :
    runtime before after base written ≤ (after + 1) * iterationPolynomial.eval n := by
  induction after generalizing before written with
  | zero =>
      have hp := OneHotPatternWriter.runtime_le before 0 base written n (by simp only [measure] at h; omega)
      have hb : before ≤ n := by simp only [measure] at h; omega
      simp only [runtime, Nat.zero_add, Nat.one_mul, iterationPolynomial_eval]
      omega
  | succ after ih =>
      have hp := OneHotPatternWriter.runtime_le before (after + 1) base written n (by simp only [measure] at h; omega)
      have hb : before ≤ n := by simp only [measure] at h; omega
      have hr := ih (before + 1) (written + (OneHotPatternWriter.bits before (after + 1) base).length)
        (by rw [next_measure]; exact h)
      simp only [runtime, Nat.add_mul, Nat.one_mul, iterationPolynomial_eval] at hr ⊢
      omega

def sizePolynomial : Polynomial := [0, 3, 3, 1]

theorem sizePolynomial_eval (n : Nat) :
    sizePolynomial.eval n = n * (n * n + 3 * n + 2) + n := by
  simp only [sizePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]
  rw [Nat.mul_comm n 3]
  omega

theorem measure_le (before after base written n : Nat) (h : base + before + after + written + 1 ≤ n) :
    measure before after base written ≤ sizePolynomial.eval n := by
  have hb := bits_length_le before after base n (by omega)
  have hm := Nat.mul_le_mul_right (n * n + 3 * n + 2) (show after + 1 ≤ n by omega)
  rw [sizePolynomial_eval, measure]
  omega

def polynomial : Polynomial := 0 :: Polynomial.compose iterationPolynomial sizePolynomial

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = n * iterationPolynomial.eval (sizePolynomial.eval n) := by
  simp [polynomial, Polynomial.eval, Polynomial.eval_compose]

theorem runtime_le (before after base written n : Nat) (h : base + before + after + written + 1 ≤ n) :
    runtime before after base written ≤ polynomial.eval n := by
  have hr := runtime_uniform before after base written (sizePolynomial.eval n) (measure_le before after base written n h)
  have hm := Nat.mul_le_mul_right (iterationPolynomial.eval (sizePolynomial.eval n)) (show after + 1 ≤ n by omega)
  rw [polynomial_eval]
  omega

theorem run_blank_tail (before after base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime before after base word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape before after base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape (before + after) 0 base (word ++ bits before after base) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run before after base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ (space before after base + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.OneHotFieldWriter
