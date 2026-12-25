import PNP.TM.FramedSeed
import PNP.TM.FramedDecrement

/-! Remove an empty inner register, reversing the delimiter insertion of
`FramedSeed`. The binary output shifts left by one physical cell, the outer
index and both exterior frames survive, and the original anchor is restored. -/
namespace PNP.TM.FramedUnseed

open PNP.Strings SegmentScan FramedOutput RemoteUnaryAppend Tape PNP.Complexity

def tail : TM 11 := { FramedDecrement.machine with start := 3 }
def machine : TM 13 := seq FramedSeed.entry tail

theorem tail_steps (c : Config 11) (k : Nat) : steps tail c k = steps FramedDecrement.machine c k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps, ih]; rfl

theorem enter (index : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) :
    steps FramedSeed.entry ⟨.running FramedSeed.entry.start,
      FramedFor.inputTape index 0 word capacity left right⟩ (index+2) =
      ⟨.halted .accept,fromRight (.mark :: innerFrame index left)
        (.mark :: (word.map bitToSymbol ++ List.replicate capacity .blank ++ right))⟩ := by
  let suffix := .mark :: (word.map bitToSymbol ++ List.replicate capacity Symbol.blank ++ right)
  have hstart := step_right FramedSeed.entry 0 .mark .mark (.running 1) left
    (List.replicate index .one ++ .mark :: suffix) rfl
  have hscan := scan_right FramedSeed.entry 1 id (List.replicate index .one) (.mark :: left) (.mark :: suffix) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hscan
  have hstop := step_right FramedSeed.entry 1 .mark .mark (.halted .accept) (innerFrame index left) suffix rfl
  have ht := chain (chain (j := 1) hstart hscan) (k := 1) hstop
  have he : 1+index+1 = index+2 := by omega
  rw [he] at ht
  exact ht

theorem tail_run (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps tail ⟨.running tail.start,fromRight (.mark :: innerFrame index left)
      (.mark :: (word.map bitToSymbol ++ List.replicate (spare+1) .blank ++ right))⟩
      (index+4*word.length+5) =
      ⟨.halted .accept,layout index word (spare+2) left right⟩ := by
  rw [tail_steps]
  have hstart : steps FramedDecrement.machine
      ⟨.running 3,fromRight (.mark :: innerFrame index left)
        (.mark :: (word.map bitToSymbol ++ List.replicate (spare+1) .blank ++ right))⟩ 1 =
      ⟨.running 4,FramedDecrement.shiftTape [] word (.mark :: innerFrame index left)
        (List.replicate spare .blank ++ right)⟩ := by
    simp only [FramedDecrement.shiftTape, List.map_nil, List.reverse_nil, List.nil_append]
    rw [List.replicate_succ, List.append_assoc, List.cons_append]
    exact step_right FramedDecrement.machine 3 .mark .blank (.running 4) (.mark :: innerFrame index left)
      (word.map bitToSymbol ++ .blank :: (List.replicate spare .blank ++ right)) rfl
  have hshift := FramedDecrement.shift_word [] word (.mark :: innerFrame index left)
    (List.replicate spare .blank ++ right)
  simp only [List.nil_append] at hshift
  have ht := chain (chain hstart hshift) (FramedDecrement.finish index word spare left right)
  have he : 1+3*word.length+(word.length+index+4) = index+4*word.length+5 := by omega
  rwa [he] at ht

def runtime (index written : Nat) := 2*index+4*written+7

theorem run (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧
      steps machine ⟨.running machine.start,FramedFor.inputTape index 0 word (spare+1) left right⟩ k =
        ⟨.halted .accept,layout index word (spare+2) left right⟩ := by
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs FramedSeed.entry tail _ _ _ (index+2) (index+4*word.length+5) .accept
    (enter index word (spare+1) left right) (tail_run index word spare left right)
  exact ⟨k, by simp only [runtime]; omega, ht⟩

def polynomial : Polynomial := [7,4]

theorem runtime_le (index written n : Nat) (h : index+written ≤ n) : runtime index written ≤ polynomial.eval n := by
  simp only [runtime, polynomial, Polynomial.eval]
  omega

theorem run_blank_tail (index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,FramedFor.inputTape index 0 word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (layout index word 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run index word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (FramedFor.input_blank_tail index 0 word 1 left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (layout_blank_tail index word 2 left)⟩

end PNP.TM.FramedUnseed
