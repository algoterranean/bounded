import PNP.Intuitionistic.NormalizationWriter
import PNP.TM.RemoteSubtract
import PNP.TM.FramedSeed
import PNP.TM.FramedZeroSwap
import PNP.TM.FramedAdd

/-! Normalize all original and selector variables, then restore the selector
base. The fixed 139-state machine adds the alternative count to the base,
writes exactly that many introduction clauses starting at zero, subtracts
the retained alternative count, and prepares the next empty count register. -/

namespace PNP.Intuitionistic.SATArithmetic.NormalizationRegisters

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def emit : TM 80 := seq FramedSeed.machine NormalizationWriter.machine
def toCounts : TM 4 := seq outward outward
def subtract : TM 24 := seq toCounts RemoteSubtract.machine
def reseed : TM 18 := seq inward (seq FramedSeed.machine FramedZeroSwap.machine)
def finish : TM 20 := seq reseed outward
def tail : TM 44 := seq subtract finish
def rest : TM 124 := seq emit tail
def machine : TM 139 := seq FramedAdd.machine rest

def written (count base old : Nat) : Nat := old + (NormalizationWriter.prefixBits 0 (base + count)).length

def runtime (count base old : Nat) : Nat :=
  FramedAdd.runtime count base old + (2 * (base + count) + 2 * old + 8) +
    ((base + count) * NormalizationWriter.iterationBound 0 (base + count) old + 2) +
    (base + count + count + 4) + RemoteSubtract.runtime count (base + count) base (written count base old) +
    (base + count + 2) + (2 * base + 2 * written count base old + 8) + (2 * base + 3) + (base + count + 2)

theorem run (count base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count base word.length ∧
      steps machine ⟨.running machine.start, FramedFor.inputTape count base word
        (count + NormalizationWriter.space 0 (base + count) + spare + 3) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape (base + count) 0 base
          (word ++ NormalizationWriter.prefixBits 0 (base + count)) (spare + count + 1) (innerFrame count left) right⟩ := by
  let total := base + count
  let output := word ++ NormalizationWriter.prefixBits 0 total
  let outerLeft := innerFrame count left
  let middleLeft := innerFrame total outerLeft
  obtain ⟨a, ha, ht⟩ := FramedAdd.run count base word (NormalizationWriter.space 0 total + spare + 2) left right
  obtain ⟨b, hb, hu⟩ := FramedSeed.run total word (NormalizationWriter.space 0 total + spare + 1) outerLeft right
  obtain ⟨c, hc, hv⟩ := NormalizationWriter.run total 0 word (spare + 1) outerLeft right
  simp only [Nat.zero_add] at hv
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs FramedSeed.machine NormalizationWriter.machine _ _ _ b c .accept hu hv
  obtain ⟨e, he, hx⟩ := seq_bounded_runs outward outward _ _ _ (total + 2) (count + 2) .accept
    (outward_run total total output (spare + 1 + 1) outerLeft right)
    (RemoteAdd.outward_run count total total output (spare + 1 + 1) left right)
  obtain ⟨f, hf, hy⟩ := RemoteSubtract.run count total base output (spare + 1) left right
  obtain ⟨g, hg, hz⟩ := seq_bounded_runs toCounts RemoteSubtract.machine _ _ _ e f .accept hx hy
  have hcap : spare + 1 + count + 1 = spare + count + 2 := by omega
  rw [hcap] at hz
  obtain ⟨i, hi, hiRun⟩ := FramedSeed.run base output (spare + count) middleLeft right
  obtain ⟨j, hj, hjRun⟩ := FramedZeroSwap.run base output (spare + count + 1) middleLeft right
  obtain ⟨l, hl, hlRun⟩ := seq_bounded_runs FramedSeed.machine FramedZeroSwap.machine _ _ _ i j .accept hiRun hjRun
  obtain ⟨m, hm, hmRun⟩ := seq_bounded_runs inward (seq FramedSeed.machine FramedZeroSwap.machine) _ _ _ (total + 2) l .accept
    (inward_run total base output (spare + count + 2) outerLeft right) hlRun
  obtain ⟨o, ho, hoRun⟩ := seq_bounded_runs reseed outward _ _ _ m (total + 2) .accept hmRun
    (RemoteAdd.outward_run total 0 base output (spare + count + 1) outerLeft right)
  obtain ⟨p, hp, hpRun⟩ := seq_bounded_runs subtract finish _ _ _ g o .accept hz hoRun
  obtain ⟨q, hq, hqRun⟩ := seq_bounded_runs emit tail _ _ _ d p .accept hw hpRun
  have hcap' : NormalizationWriter.space 0 total + spare + 2 + 1 = NormalizationWriter.space 0 total + spare + 1 + 2 := by omega
  rw [hcap'] at ht
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs FramedAdd.machine rest _ _ _ a q .accept ht hqRun
  refine ⟨k, ?_, ?_⟩
  · simp only [runtime, written, total, output, List.length_append] at *
    omega
  · simpa only [total, output, outerLeft, Nat.add_assoc] using hr

def sizePolynomial : Polynomial := [0, 10, 2]

theorem sizePolynomial_eval (n : Nat) : sizePolynomial.eval n = 2 * n * n + 10 * n := by
  simp [sizePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

def polynomial : Polynomial := Polynomial.add
  (Polynomial.add FramedAdd.polynomial NormalizationWriter.polynomial)
  (Polynomial.add (Polynomial.compose RemoteSubtract.polynomial sizePolynomial) [27, 26, 4])

theorem polynomial_eval (n : Nat) : polynomial.eval n =
    FramedAdd.polynomial.eval n + NormalizationWriter.polynomial.eval n +
    RemoteSubtract.polynomial.eval (2 * n * n + 10 * n) + (4 * n * n + 26 * n + 27) := by
  rw [polynomial, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_compose, sizePolynomial_eval]
  simp [Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem runtime_le (count base old n : Nat) (h : count + base + old ≤ n) :
    runtime count base old ≤ polynomial.eval n := by
  have ha := FramedAdd.runtime_le count base old n h
  have hn := NormalizationWriter.runtime_le 0 (base + count) old n (by omega)
  have hw := NormalizationWriter.output_length_le 0 (base + count) old n (by omega)
  have hs := RemoteSubtract.runtime_le count (base + count) base (written count base old) (2 * n * n + 10 * n)
    (by simp only [written]; omega)
  rw [runtime, polynomial_eval]
  simp only [written, Nat.mul_assoc] at *
  omega

end PNP.Intuitionistic.SATArithmetic.NormalizationRegisters
