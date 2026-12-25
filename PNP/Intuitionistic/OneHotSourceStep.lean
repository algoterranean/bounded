import PNP.Intuitionistic.OneHotSourceWriter
import PNP.TM.RemoteMultiply

/-! Emit a whole nonempty one-hot source constraint and advance its base by
the field width. The 261-state machine preserves both count registers. The
width is read from tape, rather than compiled into a family of machines. -/

namespace PNP.Intuitionistic.SATArithmetic.OneHotSourceStep

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def increment : TM 18 := OneHotSourceWriter.through FramedIncrement.machine
def advance : TM 39 := seq RemoteMultiply.body increment
def machine : TM 261 := seq OneHotSourceWriter.machine advance

def advanceRuntime (count base written : Nat) : Nat :=
  FramedAdd.runtime count base written + 2 * base + 5 * count + 2 * written + 23
def space (count base : Nat) : Nat := OneHotSourceWriter.space count base + count + 1
def runtime (count base written : Nat) : Nat := OneHotSourceWriter.runtime count base written +
  advanceRuntime count base (written + (OneHotSourceWriter.bits count base).length)

theorem space_eq (count base : Nat) :
    space count base = (OneHotSourceWriter.bits count base).length + OneHotFieldWriter.freed 0 count + count + 1 := by
  rw [space, OneHotSourceWriter.space_eq]

theorem advance_run (count base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ advanceRuntime count base word.length ∧
      steps advance ⟨.running advance.start, RemoteAdd.inputTape 0 count base word (count + 1 + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape 0 count (base + count + 1) word (spare + 1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedIncrement.run (base + count) word spare (innerFrame count (innerFrame 0 left)) right
  obtain ⟨b, hb, hu⟩ := OneHotSourceWriter.through_index_run FramedIncrement.machine 0 count (base + count)
    (base + count + 1) word word (spare + 2) (spare + 1) left right a ht
  obtain ⟨c, hc, hv⟩ := RemoteMultiply.body_run 0 count base word (spare + 1) left right
  have hcap : spare + 1 + 1 = spare + 2 := by omega
  rw [hcap] at hv
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs RemoteMultiply.body increment _ _ _ c b .accept hv hu
  refine ⟨k, by simp only [advanceRuntime]; omega, ?_⟩
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

theorem run (count base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count base word.length ∧
      steps machine ⟨.running machine.start, RemoteAdd.inputTape 0 count base word (space count base + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape 0 count (base + count + 1) (word ++ OneHotSourceWriter.bits count base)
          (spare + OneHotFieldWriter.freed 0 count + 1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := OneHotSourceWriter.run count base word (count + 1 + spare) left right
  have hcap : count + 1 + spare + OneHotFieldWriter.freed 0 count + 1 =
      count + 1 + (spare + OneHotFieldWriter.freed 0 count) + 1 := by omega
  rw [hcap] at ht
  obtain ⟨b, hb, hu⟩ := advance_run count base (word ++ OneHotSourceWriter.bits count base)
    (spare + OneHotFieldWriter.freed 0 count) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs OneHotSourceWriter.machine advance _ _ _ a b .accept ht hu
  refine ⟨k, by simp only [runtime, List.length_append] at hb ⊢; omega, ?_⟩
  simpa only [space, Nat.add_assoc] using hr

def advancePolynomial : Polynomial := Polynomial.add FramedAdd.polynomial [23, 5]

theorem advanceRuntime_le (count base written n : Nat) (h : base + count + written ≤ n) :
    advanceRuntime count base written ≤ advancePolynomial.eval n := by
  have ha := FramedAdd.runtime_le count base written n (by omega)
  simp only [advanceRuntime, advancePolynomial, Polynomial.eval_add, Polynomial.eval]
  omega

def sizePolynomial : Polynomial := Polynomial.add OneHotFieldWriter.sizePolynomial [3, 1]
def polynomial : Polynomial := Polynomial.add OneHotSourceWriter.polynomial
  (Polynomial.compose advancePolynomial sizePolynomial)

theorem runtime_le (count base written n : Nat) (h : base + count + written + 1 ≤ n) :
    runtime count base written ≤ polynomial.eval n := by
  have hs := OneHotSourceWriter.runtime_le count base written n h
  have hl := OneHotSourceWriter.bits_length_le count base n (by omega)
  have hm : base + count + (written + (OneHotSourceWriter.bits count base).length) ≤ sizePolynomial.eval n := by
    simp only [sizePolynomial, Polynomial.eval_add, Polynomial.eval]
    omega
  have ha := advanceRuntime_le count base (written + (OneHotSourceWriter.bits count base).length) _ hm
  rw [runtime, polynomial, Polynomial.eval_add, Polynomial.eval_compose]
  omega

theorem run_blank_tail (count base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime count base word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape 0 count base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape 0 count (base + count + 1) (word ++ OneHotSourceWriter.bits count base) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run count base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ (space count base + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.OneHotSourceStep
