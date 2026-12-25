import PNP.Intuitionistic.FrameCellSource
import PNP.TM.RemoteOuterIncrement

/-! Emit all four frame constraints at a cell and physically advance to the
next cell: head index by one, both symbol bases by four. -/
namespace PNP.Intuitionistic.SATArithmetic.FrameCellStep

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.Complexity

def machine : TM 1124 := seq FrameCellSource.machine RemoteOuterIncrement.machine
def space (head before after : Nat) : Nat := FrameCellSource.space head before after + 1
def runtime (head before after written : Nat) : Nat := FrameCellSource.runtime head before after written +
  RemoteOuterIncrement.runtime head (before+4) (after+4) (written+(FrameCellSource.bits head before after).length)

theorem space_eq (head before after : Nat) : space head before after = (FrameCellSource.bits head before after).length+9 := by
  simp only [space, FrameCellSource.space_eq]

theorem run (head before after : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime head before after word.length ∧
      steps machine ⟨.running machine.start, RemoteAdd.inputTape head before after word (space head before after+spare+1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape (head+1) (before+4) (after+4)
          (word ++ FrameCellSource.bits head before after) (spare+1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := RemoteOuterIncrement.run head (before+4) (after+4)
    (word ++ FrameCellSource.bits head before after) (spare+1) left right
  obtain ⟨b, hb, hu⟩ := FrameCellSource.run head before after word (spare+1) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs FrameCellSource.machine RemoteOuterIncrement.machine _ _ _ b a .accept hu ht
  refine ⟨k, by simp only [List.length_append] at ha; simp only [runtime]; omega, ?_⟩
  simpa only [space, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def polynomial : Polynomial := Polynomial.add FrameCellSource.polynomial [530,36]

theorem runtime_le (head before after written n : Nat) (h : head+before+after+written ≤ n) :
    runtime head before after written ≤ polynomial.eval n := by
  have hf := FrameCellSource.runtime_le head before after written n h
  simp only [runtime, RemoteOuterIncrement.runtime, FrameCellSource.bits_length, polynomial, Polynomial.eval_add, Polynomial.eval]
  omega

theorem run_blank_tail (head before after : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime head before after word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape head before after word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape (head+1) (before+4) (after+4) (word ++ FrameCellSource.bits head before after) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run head before after word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ (space head before after+0+1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.FrameCellStep
