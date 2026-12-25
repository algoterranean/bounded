import PNP.TM.FramedDecrement
import PNP.TM.FramedSourceLoop
import PNP.TM.RemoteAdd

/-! Subtract an outer unary count from the inner register across a preserved
middle register. This fixed 20-state counted decrement loop is used only with
a non-underflow contract. All fields, output and exterior frames are physical. -/

namespace PNP.TM.RemoteSubtract

open PNP.Strings FramedOutput RemoteUnaryAppend Tape PNP.Complexity

def body : TM 15 := seq inward (seq FramedDecrement.machine outward)
def machine : TM 20 := FramedFor.controller body

theorem body_run (middle index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2 * middle + 2 * index + 4 * word.length + 13 ∧
      steps body ⟨.running body.start, FramedFor.inputTape middle (index + 1) word (spare + 1) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle index word (spare + 2) left right⟩ := by
  have ht := FramedDecrement.run_succ index word spare (innerFrame middle left) right
  obtain ⟨a, ha, hu⟩ := seq_bounded_runs FramedDecrement.machine outward _ _ _
    (2 * index + 4 * word.length + 9) (middle + 2) .accept ht
    (RemoteUnaryAppend.outward_run middle index word (spare + 2) left right)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward (seq FramedDecrement.machine outward) _ _ _ (middle + 2) a .accept
    (RemoteUnaryAppend.inward_run middle (index + 1) word (spare + 1) left right) hu
  exact ⟨k, by omega, hr⟩

def runtime (count middle base written : Nat) : Nat :=
  count * (2 * middle + 2 * base + 4 * count + 4 * written + 17) + 2

theorem run (count middle base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count middle base word.length ∧
      steps machine ⟨.running machine.start, RemoteAdd.inputTape count middle (base + count) word (spare + 1) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle base word (spare + count + 1) (innerFrame count left) right⟩ := by
  let data := fun i => RemoteAdd.suffix middle [] 0 (RemoteAdd.suffix (base + count - i) word (spare + i + 1) right)
  obtain ⟨k, hk, ht⟩ := FramedSourceLoop.run body data count
    (2 * middle + 2 * base + 2 * count + 4 * word.length + 13) left (by
      intro i hi frame
      obtain ⟨j, hj, hr⟩ := body_run middle (base + count - (i + 1)) word (spare + i) frame right
      have hn : base + count - (i + 1) + 1 = base + count - i := by omega
      rw [hn] at hr
      refine ⟨j, by omega, ?_⟩
      simpa [data, FramedSourceLoop.marked, RemoteAdd.suffix, FramedFor.inputTape, Nat.add_assoc] using hr)
  refine ⟨k, ?_, ?_⟩
  · have he : (2 * middle + 2 * base + 2 * count + 4 * word.length + 13) + 2 * count + 4 =
        2 * middle + 2 * base + 4 * count + 4 * word.length + 17 := by omega
    rw [he] at hk
    exact hk
  · simpa [machine, data, FramedSourceLoop.inputTape, FramedSourceLoop.marked, RemoteAdd.inputTape,
      RemoteAdd.suffix, FramedFor.inputTape] using ht

def polynomial : Polynomial := [2, 17, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 17 * n + 2 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (count middle base written n : Nat) (h : count + middle + base + written ≤ n) :
    runtime count middle base written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2 * middle + 2 * base + 4 * count + 4 * written + 17 ≤ 4 * n + 17 by omega)
  have he : n * (4 * n + 17) = 4 * n * n + 17 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [runtime, polynomial_eval]
  omega

end PNP.TM.RemoteSubtract
