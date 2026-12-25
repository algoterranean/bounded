import PNP.TM.FramedOuterIncrement
import PNP.TM.RemoteMultiply

/-! Add an outer source to a count register through a preserved middle field,
while preserving a further index register and binary output. -/

namespace PNP.TM.RemoteOuterAdd

open PNP.Strings FramedOutput RemoteUnaryAppend Tape PNP.Complexity

def tail : TM 27 := seq FramedOuterIncrement.machine outward
def body : TM 29 := seq inward tail
def machine : TM 34 := FramedFor.controller body

theorem body_run (middle count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2 * middle + 2 * count + 4 * index + 4 * word.length + 18 ∧
      steps body ⟨.running body.start, RemoteAdd.inputTape middle count index word (spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape middle (count + 1) index word spare left right⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedOuterIncrement.run count index word spare (innerFrame middle left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs FramedOuterIncrement.machine outward _ _ _ a (middle + 2) .accept ht
    (RemoteAdd.outward_run middle (count + 1) index word spare left right)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward tail _ _ _ (middle + 2) b .accept
    (RemoteAdd.inward_run middle count index word (spare + 1) left right) hu
  exact ⟨k, by simp only [FramedOuterIncrement.runtime] at ha; omega, hr⟩

def runtime (source middle count index written : Nat) : Nat :=
  source * (2 * middle + 2 * count + 4 * source + 4 * index + 4 * written + 22) + 2

theorem run (source middle count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime source middle count index word.length ∧
      steps machine ⟨.running machine.start,
        RemoteMultiply.inputTape source middle count index word (source + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape middle (count + source) index word (spare + 1)
          (innerFrame source left) right⟩ := by
  let data := fun i => RemoteAdd.suffix middle [] 0 (RemoteAdd.suffix (count + i) [] 0
    (RemoteAdd.suffix index word (source - i + spare + 1) right))
  obtain ⟨k, hk, hr⟩ := FramedSourceLoop.run body data source
    (2 * middle + 2 * (count + source) + 4 * index + 4 * word.length + 18) left (by
      intro i hi frame
      obtain ⟨j, hj, ht⟩ := body_run middle (count + i) index word (source - (i + 1) + spare + 1) frame right
      have hc : source - (i + 1) + spare + 1 + 1 = source - i + spare + 1 := by omega
      rw [hc] at ht
      refine ⟨j, by omega, ?_⟩
      simpa only [data, FramedSourceLoop.marked, RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape,
        Nat.add_assoc, List.map_nil, List.replicate_zero, List.nil_append] using ht)
  refine ⟨k, ?_, ?_⟩
  · have he : 2 * middle + 2 * (count + source) + 4 * index + 4 * word.length + 18 + 2 * source + 4 =
        2 * middle + 2 * count + 4 * source + 4 * index + 4 * word.length + 22 := by omega
    simpa only [runtime, he] using hk
  · simpa only [machine, data, RemoteMultiply.inputTape, FramedSourceLoop.inputTape, FramedSourceLoop.marked,
      RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape, Nat.sub_zero, Nat.sub_self, Nat.zero_add,
      Nat.add_zero, List.map_nil, List.replicate_zero, List.nil_append] using hr

def polynomial : Polynomial := [2, 22, 4]

theorem runtime_le (source middle count index written n : Nat) (h : source + middle + count + index + written ≤ n) :
    runtime source middle count index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show source ≤ n by omega)
    (show 2 * middle + 2 * count + 4 * source + 4 * index + 4 * written + 22 ≤ 4 * n + 22 by omega)
  have he : n * (4 * n + 22) = 4 * n * n + 22 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  have hb : polynomial.eval n = 4 * n * n + 22 * n + 2 := by
    simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  rw [runtime, hb]
  omega

theorem run_blank_tail (source middle count index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime source middle count index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteMultiply.inputTape source middle count index word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape middle (count + source) index word 0 (innerFrame source left) []) := by
  obtain ⟨k, hk, ht⟩ := run source middle count index word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteMultiply.input_blank_tail _ _ _ _ _ (source + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

end PNP.TM.RemoteOuterAdd
