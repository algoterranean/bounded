import PNP.Complexity.InstanceWindow
import PNP.TM.IndexedCell

/-!
# Head offsets and uniform costs for indexed window access

The head offset is measured from the first interior cell after the fixed
left window boundary. During a clock-bounded replay it stays between 1 and
`2 * clock + 1`. This justifies a polynomial capacity for a future position
register and gives a raw-instance-length bound for each prepared indexed
read/update/return. It does not install or update that register on tape.
-/

namespace PNP.Complexity

open PNP.TM PNP.Strings

private theorem move_left_length (t : Tape) (d : Direction) :
    (applyMove t d).left.length ≤ t.left.length + 1 ∧
      t.left.length ≤ (applyMove t d).left.length + 1 := by
  obtain ⟨left, s, right⟩ := t
  cases d <;> cases left <;> cases right <;>
    simp [applyMove, Tape.moveLeft, Tape.moveRight] <;> omega

namespace EffNTM

theorem choiceStep_left_length (M : EffNTM n) (c : Config n) (i : Nat) :
    (M.choiceStep c i).tape.left.length ≤ c.tape.left.length + 1 ∧
      c.tape.left.length ≤ (M.choiceStep c i).tape.left.length + 1 := by
  cases hs : c.state with
  | halted _ => simp only [choiceStep, hs]; omega
  | running q =>
    simp only [choiceStep, hs]
    cases (M.choices q c.tape.read)[i]? with
    | none => simp
    | some tr => exact move_left_length (c.tape.write tr.write) tr.move

theorem runChoices_left_length (M : EffNTM n) (c : Config n) (cs : ChoiceSeq) :
    (M.runChoices c cs).tape.left.length ≤ c.tape.left.length + cs.length ∧
      c.tape.left.length ≤ (M.runChoices c cs).tape.left.length + cs.length := by
  induction cs generalizing c with
  | nil => simp
  | cons i cs ih =>
    have hh := choiceStep_left_length M c i
    have ht := ih (M.choiceStep c i)
    simp only [runChoices_cons, List.length_cons]
    omega

end EffNTM

namespace UniversalBoundedNP

def headOffset (older : List Symbol) (t : Tape) : Nat := t.left.length - (older.length + 1)

theorem headOffset_of_frame (older before : List Symbol) (t : Tape)
    (h : t.left = before ++ .mark :: older) : headOffset older t = before.length := by
  simp [headOffset, h]

/-- The bound covers every prefix, including invalid indices and halted
    computations. The spare leftmost interior blank is never the head. -/
theorem window_head_range (M : EffNTM n) (input : BitString) (clock : Nat)
    (older later : List Symbol) (cs : ChoiceSeq) (hc : cs.length ≤ clock) :
    let offset := headOffset older
      (M.runChoices ⟨.running M.start, TapeWindow.tape input clock older later⟩ cs).tape
    clock + 1 ≤ offset + cs.length ∧ offset ≤ clock + 1 + cs.length ∧
      1 ≤ offset ∧ offset ≤ 2 * clock + 1 := by
  have hl : (TapeWindow.tape input clock older later).left.length = clock + 1 + (older.length + 1) := by
    cases input <;> simp [TapeWindow.tape, List.replicate_succ, SegmentScan.fromRight] <;> omega
  have hh := M.runChoices_left_length ⟨.running M.start, TapeWindow.tape input clock older later⟩ cs
  simp only [hl] at hh
  dsimp only [headOffset]
  omega

/-- A per-call TM bound, conditional on preparing the unary position register
    for this actual replay head. Register setup/update and lookup are extra. -/
theorem parsed_head_access_time {encoded input : BitString} {M : EffNTM n} {clock : Nat}
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, input, clock), []))
    (older later : List Symbol) (cs : ChoiceSeq) (hc : cs.length ≤ clock) :
    IndexedCell.time (headOffset older
      (M.runChoices ⟨.running M.start, TapeWindow.tape input clock older later⟩ cs).tape) ≤
        40 * encoded.length * encoded.length + 84 * encoded.length + 45 := by
  have hh := (window_head_range M input clock older later cs hc).2.2.2
  have hs := instanceCode.parsed_length hp
  rw [instance_encode_length] at hs
  simp only [List.length_nil] at hs
  have ho : headOffset older
      (M.runChoices ⟨.running M.start, TapeWindow.tape input clock older later⟩ cs).tape ≤ 2 * encoded.length + 1 := by omega
  have hm := IndexedCell.time_mono ho
  have he : IndexedCell.time (2 * encoded.length + 1) =
      40 * encoded.length * encoded.length + 84 * encoded.length + 45 := by
    rw [IndexedCell.time_eq]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    simp only [← Nat.mul_assoc]
    omega
  rwa [he] at hm

end UniversalBoundedNP
end PNP.Complexity
