import PNP.TM.FramedOuterReset
import PNP.TM.RemoteOuterAdd

/-! Replace a count from an outer unary source while preserving a middle
register, the further index, binary output and exterior frames. -/

namespace PNP.TM.RemoteOuterLoad

open PNP.Strings FramedOutput RemoteUnaryAppend Tape PNP.Complexity

def backSource : TM 36 := seq outward RemoteOuterAdd.machine
def backMiddle : TM 38 := seq outward backSource
def reset : TM 72 := seq FramedOuterReset.machine backMiddle
def inner : TM 74 := seq inward reset
def machine : TM 76 := seq inward inner

def runtime (source middle old index written : Nat) : Nat :=
  FramedOuterReset.runtime old index written + RemoteOuterAdd.runtime source middle 0 index written +
    2 * source + 2 * middle + 8

theorem run (source middle old index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime source middle old index word.length ∧
      steps machine ⟨.running machine.start,
        RemoteMultiply.inputTape source middle old index word (source + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape middle source index word (spare + old + 1)
          (innerFrame source left) right⟩ := by
  let frame := innerFrame source left
  let cap := source + (spare + old) + 1
  obtain ⟨a, ha, ht⟩ := RemoteOuterAdd.run source middle 0 index word (spare + old) left right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs outward RemoteOuterAdd.machine _ _ _ (source + 2) a .accept
    (FramedSourceLoop.outward_run source (RemoteAdd.suffix middle [] 0 (RemoteAdd.suffix 0 [] 0
      (RemoteAdd.suffix index word cap right))) left) ht
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs outward backSource _ _ _ (middle + 2) b .accept
    (RemoteAdd.outward_run middle 0 index word cap frame right) hu
  obtain ⟨d, hd, hw⟩ := FramedOuterReset.run old index word (source + spare) (innerFrame middle frame) right
  have hcap : source + spare + old + 1 = cap := by simp only [cap]; omega
  rw [hcap] at hw
  obtain ⟨e, he, hx⟩ := seq_bounded_runs FramedOuterReset.machine backMiddle _ _ _ d c .accept hw hv
  obtain ⟨f, hf, hy⟩ := seq_bounded_runs inward reset _ _ _ (middle + 2) e .accept
    (RemoteAdd.inward_run middle old index word (source + spare + 1) frame right) hx
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward inner _ _ _ (source + 2) f .accept
    (FramedSourceLoop.inward_run source (RemoteAdd.suffix middle [] 0 (RemoteAdd.suffix old [] 0
      (RemoteAdd.suffix index word (source + spare + 1) right))) left) hy
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [Nat.zero_add] using hr

def polynomial : Polynomial := Polynomial.add FramedOuterReset.polynomial
  (Polynomial.add RemoteOuterAdd.polynomial [8, 2])

theorem runtime_le (source middle old index written n : Nat) (h : source + middle + old + index + written ≤ n) :
    runtime source middle old index written ≤ polynomial.eval n := by
  have hr := FramedOuterReset.runtime_le old index written n (by omega)
  have ha := RemoteOuterAdd.runtime_le source middle 0 index written n (by omega)
  simp only [runtime, polynomial, Polynomial.eval_add, Polynomial.eval]
  omega

theorem run_blank_tail (source middle old index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime source middle old index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteMultiply.inputTape source middle old index word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape middle source index word 0 (innerFrame source left) []) := by
  obtain ⟨k, hk, ht⟩ := run source middle old index word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteMultiply.input_blank_tail _ _ _ _ _ (source + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

end PNP.TM.RemoteOuterLoad
