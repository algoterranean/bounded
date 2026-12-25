import PNP.Intuitionistic.RowStateLoad

/-! One reusable row-generation cycle. State count and window width survive
in the same tape positions, and the working count returns to three. -/

namespace PNP.Intuitionistic.SATArithmetic.RowSourceCycle

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def leave : TM 4 := seq outward outward
def writeRow : TM 1023 := seq RowSourceWriter.machine leave
def machine : TM 1107 := seq RowStateLoad.machine writeRow

def space (base states remaining : Nat) : Nat := states + 1 + RowSourceWriter.space base states remaining
def freed (states remaining : Nat) : Nat := RowSourceWriter.freed states remaining + 3
def runtime (base states remaining written : Nat) : Nat :=
  RowStateLoad.runtime (states + 1) (remaining + 1) 3 base written +
    RowSourceWriter.runtime base states remaining written + states + remaining + 6

theorem run (base states remaining : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base states remaining word.length ∧
      steps machine ⟨.running machine.start,
        RowStateLoad.inputTape (states + 1) (remaining + 1) 3 base word
          (space base states remaining + spare + 1) left right⟩ k =
        ⟨.halted .accept, RowStateLoad.inputTape (states + 1) (remaining + 1) 3
          (TableauRow.endBase base states (remaining + 1)) (word ++ RowSourceWriter.bits base states remaining)
          (spare + freed states remaining + 1) left right⟩ := by
  let output := word ++ RowSourceWriter.bits base states remaining
  let finalBase := TableauRow.endBase base states (remaining + 1)
  let cap := spare + 3 + RowSourceWriter.freed states remaining + 1
  let frame := innerFrame (states + 1) left
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs outward outward _ _ _ (remaining + 1 + 2) (states + 1 + 2) .accept
    (FramedSourceLoop.outward_run (remaining + 1) (RemoteAdd.suffix 0 [] 0
      (RemoteAdd.suffix 3 [] 0 (RemoteAdd.suffix finalBase output cap right))) frame)
    (FramedSourceLoop.outward_run (states + 1) (RowStateLoad.data (remaining + 1) 3 finalBase output cap right) left)
  obtain ⟨b, hb, hu⟩ := RowSourceWriter.run base states remaining word (spare + 3) frame right
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs RowSourceWriter.machine leave _ _ _ b a .accept hu ht
  obtain ⟨d, hd, hw⟩ := RowStateLoad.run (states + 1) (remaining + 1) 3 base word
    (RowSourceWriter.space base states remaining + spare) left right
  have hcap : RowSourceWriter.space base states remaining + spare + 3 + 1 =
      RowSourceWriter.space base states remaining + (spare + 3) + 1 := by omega
  rw [hcap] at hw
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs RowStateLoad.machine writeRow _ _ _ d c .accept hw hv
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [space, freed, cap, finalBase, output, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def polynomial : Polynomial := Polynomial.add (Polynomial.compose RowStateLoad.polynomial [4, 1])
  (Polynomial.add RowSourceWriter.polynomial [6, 1])

theorem runtime_le (base states remaining written n : Nat) (h : base + states + remaining + written + 1 ≤ n) :
    runtime base states remaining written ≤ polynomial.eval n := by
  have hl := RowStateLoad.runtime_le (states + 1) (remaining + 1) 3 base written (n + 4) (by omega)
  have hr := RowSourceWriter.runtime_le base states remaining written n h
  simp only [runtime, polynomial, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval]
  have he : 4 + n * (1 + n * 0) = n + 4 := by omega
  rw [he]
  omega

theorem run_blank_tail (base states remaining : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime base states remaining word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        RowStateLoad.inputTape (states + 1) (remaining + 1) 3 base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RowStateLoad.inputTape (states + 1) (remaining + 1) 3
          (TableauRow.endBase base states (remaining + 1)) (word ++ RowSourceWriter.bits base states remaining) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run base states remaining word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RowStateLoad.input_blank_tail _ _ _ _ _ (space base states remaining + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RowStateLoad.input_blank_tail _ _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.RowSourceCycle
