import PNP.Intuitionistic.FrameConstraintSource
import PNP.TM.FramedOuterIncrement

/-! Write a frame constraint and advance both old/new symbol indices by one,
retaining the head index and surrounding tape. All finite control is fixed. -/
namespace PNP.Intuitionistic.SATArithmetic.FrameConstraintStep

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def incrementAfter : TM 18 := OneHotSourceWriter.through FramedIncrement.machine
def incrementBefore : TM 29 := seq inward (seq FramedOuterIncrement.machine outward)
def advance : TM 47 := seq incrementAfter incrementBefore
def machine : TM 273 := seq FrameConstraintSource.machine advance

def advanceRuntime (head before after written : Nat) : Nat := 4*head+4*before+6*after+6*written+39

theorem advance_run (head before after : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ advanceRuntime head before after word.length ∧
      steps advance ⟨.running advance.start, RemoteAdd.inputTape head before after word (spare+3) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape head (before+1) (after+1) word (spare+1) left right⟩ := by
  let frame := innerFrame head left
  obtain ⟨a, ha, ht⟩ := FramedOuterIncrement.run before (after+1) word (spare+1) frame right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs FramedOuterIncrement.machine outward _ _ _ a (head+2) .accept ht
    (RemoteAdd.outward_run head (before+1) (after+1) word (spare+1) left right)
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs inward (seq FramedOuterIncrement.machine outward) _ _ _ (head+2) b .accept
    (RemoteAdd.inward_run head before (after+1) word (spare+1+1) left right) hu
  obtain ⟨d, hd, hw⟩ := FramedIncrement.run after word (spare+1) (innerFrame before frame) right
  obtain ⟨e, he, hx⟩ := OneHotSourceWriter.through_index_run FramedIncrement.machine head before after (after+1)
    word word (spare+1+2) (spare+1+1) left right d hw
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs incrementAfter incrementBefore _ _ _ e c .accept hx hv
  refine ⟨k, ?_, ?_⟩
  · simp only [FramedOuterIncrement.runtime] at ha
    simp only [advanceRuntime]
    omega
  · simpa only [Nat.add_assoc] using hr

def space (head before after : Nat) : Nat := (FrameConstraintSource.bits head before after).length+2
def runtime (head before after written : Nat) : Nat := FrameConstraintSource.runtime head before after written +
  advanceRuntime head before after (written+(FrameConstraintSource.bits head before after).length)

theorem run (head before after : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime head before after word.length ∧
      steps machine ⟨.running machine.start, RemoteAdd.inputTape head before after word (space head before after+spare+1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape head (before+1) (after+1)
          (word ++ FrameConstraintSource.bits head before after) (spare+1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := advance_run head before after (word ++ FrameConstraintSource.bits head before after) spare left right
  obtain ⟨b, hb, hu⟩ := FrameConstraintSource.run head before after word (spare+2) left right
  have hc : spare+2+1 = spare+3 := by omega
  rw [hc] at hu
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs FrameConstraintSource.machine advance _ _ _ b a .accept hu ht
  refine ⟨k, by simp only [List.length_append] at ha; simp only [runtime]; omega, ?_⟩
  simpa only [space, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def polynomial : Polynomial := Polynomial.add FrameConstraintSource.polynomial [183,18]

theorem runtime_le (head before after written n : Nat) (h : head+before+after+written ≤ n) :
    runtime head before after written ≤ polynomial.eval n := by
  have hf := FrameConstraintSource.runtime_le head before after written n h
  simp only [runtime, advanceRuntime, FrameConstraintSource.bits_length, polynomial, Polynomial.eval_add, Polynomial.eval]
  omega

theorem run_blank_tail (head before after : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime head before after word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape head before after word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape head (before+1) (after+1) (word ++ FrameConstraintSource.bits head before after) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run head before after word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ (space head before after+0+1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.FrameConstraintStep
