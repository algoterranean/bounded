import PNP.TM.FramedIncrement
import PNP.TM.RemoteUnaryAppend
import PNP.TM.FramedOutputEquiv

/-!
# Insert an empty inner register before framed binary output

The eleven-state machine shifts the output right by one cell to insert a
mark after the existing register's right mark. The original index becomes
the outer source and the new inner register is zero. It restores the original
left anchor and preserves both exterior frames, consuming one blank.
-/

namespace PNP.TM.FramedSeed

open PNP.Strings SegmentScan FramedOutput RemoteUnaryAppend Tape PNP.Complexity

def entry : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def back : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .mark => ⟨.halted .accept, .mark, .left⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def tail : TM 9 := seq UnaryGrow.insertMachine (seq back outward)
def machine : TM 11 := seq entry tail

theorem enter (index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps entry ⟨.running entry.start, layout index word capacity leftFrame rightFrame⟩ (index + 2) =
      ⟨.halted .accept, fromRight (.mark :: innerFrame index leftFrame)
        (word.map bitToSymbol ++ List.replicate capacity .blank ++ rightFrame)⟩ := by
  let suffix := word.map bitToSymbol ++ List.replicate capacity Symbol.blank ++ rightFrame
  have hstart := step_right entry 0 .mark .mark (.running 1) leftFrame
    (List.replicate index .one ++ .mark :: suffix) rfl
  have hscan := scan_right entry 1 id (List.replicate index .one) (.mark :: leftFrame) (.mark :: suffix) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hscan
  have hstop := step_right entry 1 .mark .mark (.halted .accept) (innerFrame index leftFrame) suffix rfl
  have ht := chain (chain (j := 1) hstart hscan) (k := 1) hstop
  have htime : 1 + index + 1 = index + 2 := by omega
  rw [htime] at ht
  exact ht

theorem insert (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps UnaryGrow.insertMachine ⟨.running UnaryGrow.insertMachine.start,
      fromRight left (word.map bitToSymbol ++ List.replicate (spare + 2) .blank ++ right)⟩
      (2 * word.length + 3) =
      ⟨.halted .accept, fromRight left
        (.mark :: (word.map bitToSymbol ++ List.replicate (spare + 1) .blank ++ right))⟩ := by
  have heq (c : Config 6) (k : Nat) : steps UnaryGrow.insertMachine c k = steps UnaryGrow.machine c k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [steps, ih]; rfl
  rw [heq]
  exact FramedIncrement.insert word spare left right

theorem run (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * index + 2 * word.length + 8 ∧
      steps machine ⟨.running machine.start, layout index word (spare + 2) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape index 0 word (spare + 1) leftFrame rightFrame⟩ := by
  have hback : steps back ⟨.running back.start, fromRight (.mark :: innerFrame index leftFrame)
      (.mark :: (word.map bitToSymbol ++ List.replicate (spare + 1) .blank ++ rightFrame))⟩ 1 =
      ⟨.halted .accept, layout 0 word (spare + 1) (innerFrame index leftFrame) rightFrame⟩ := rfl
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs back outward _ _ _ 1 (index + 2) .accept hback
    (outward_run index 0 word (spare + 1) leftFrame rightFrame)
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs UnaryGrow.insertMachine (seq back outward)
    _ _ _ (2 * word.length + 3) a .accept
    (insert word spare (.mark :: innerFrame index leftFrame) rightFrame) ht
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs entry tail _ _ _ (index + 2) b .accept
    (enter index word (spare + 2) leftFrame rightFrame) hu
  exact ⟨k, by omega, hr⟩

def polynomial : Polynomial := [8, 2]

theorem runtime_le (index written n : Nat) (h : index + written ≤ n) :
    2 * index + 2 * written + 8 ≤ polynomial.eval n := by
  simp only [polynomial, Polynomial.eval]
  omega

theorem run_blank_tail (index : Nat) (word : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 2 * index + 2 * word.length + 8 ∧ ∃ actual,
      steps machine ⟨.running machine.start, layout index word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual (FramedFor.inputTape index 0 word 0 leftFrame []) := by
  obtain ⟨k, hk, ht⟩ := run index word 0 leftFrame []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine (layout_blank_tail index word 2 leftFrame).symm ht
  exact ⟨k, hk, actual, ha, he.trans (FramedFor.input_blank_tail _ _ _ 1 _)⟩

end PNP.TM.FramedSeed
