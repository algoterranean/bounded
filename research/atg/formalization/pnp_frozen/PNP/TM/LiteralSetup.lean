import PNP.TM.AssignmentLength
import PNP.TM.LiteralLookup

/-! Allocate the empty literal-index field beside the computed assignment
length. No unary length or lookup offset is supplied to the composite.
The original assignment and formula stay in their physical cells. -/
namespace PNP.TM.LiteralSetup

open SegmentScan

def frame (length index : Nat) : List Symbol :=
  List.replicate length .one ++ .mark :: .mark :: (List.replicate index .one ++ [.mark])

theorem layout_eq (length index : Nat) (data : List Symbol) :
    OffsetCounter.layout 0 index 0 length [] data = fromRight (frame length index) (.mark :: data) := by
  simp only [OffsetCounter.layout_eq, frame, List.replicate_zero, List.nil_append]

def seed : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, s, .left⟩
    | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, s, .left⟩
    | 2, .blank => ⟨.running 3, .mark, .left⟩
    | 3, .blank => ⟨.running 4, .mark, .right⟩
    | 4, .mark => ⟨.running 5, s, .right⟩
    | 5, .mark => ⟨.running 6, s, .right⟩
    | 6, .one => ⟨.running 6, s, .right⟩
    | 6, .mark => ⟨.halted .accept, s, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem seed_run (length : Nat) (data : List Symbol) :
    steps seed ⟨.running seed.start, fromRight (RetainedStart.stateFrame length) (.mark :: data)⟩
      (2 * length + 7) =
      ⟨.halted .accept, OffsetCounter.layout 0 0 0 length [] data⟩ := by
  have h0 := step_left seed 0 .mark .mark (.running 1) (RetainedStart.stateFrame length) data rfl
  have h1 := scan_left seed 1 id (List.replicate length .one) [.mark] (.mark :: data) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h1
  have h2 : steps seed ⟨.running 1, fromLeft [.mark] (List.replicate length .one ++ .mark :: data)⟩ 5 =
      ⟨.running 6, fromRight [.mark, .mark, .mark] (List.replicate length .one ++ .mark :: data)⟩ := by
    cases length <;> rfl
  have h3 := scan_right seed 6 id (List.replicate length .one) [.mark, .mark, .mark] (.mark :: data) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h3
  have h4 : steps seed ⟨.running 6, fromRight (List.replicate length .one ++ [.mark, .mark, .mark]) (.mark :: data)⟩ 1 =
      ⟨.halted .accept, OffsetCounter.layout 0 0 0 length [] data⟩ := by rw [layout_eq]; rfl
  have h := chain (chain (chain (chain (i := 1) h0 h1) h2) h3) h4
  rwa [show 1 + length + 5 + length + 1 = 2 * length + 7 by omega] at h

def machine : TM 34 := seq AssignmentLength.machine seed

theorem positive (payload : List Bool) (padding : Nat) (tail : List Symbol) :
    ∃ t, t ≤ AssignmentLength.time (payload.length + padding + 1) payload.length + 2 * payload.length + 7 ∧
      steps machine ⟨.running machine.start, BinaryCounter.layout (AssignmentLength.padded payload padding) [] tail⟩ t =
        ⟨.halted .accept, OffsetCounter.layout 0 0 0 payload.length []
          ((AssignmentLength.padded payload padding).map bitToSymbol ++ .mark :: tail)⟩ := by
  obtain ⟨i, hi, hr⟩ := AssignmentLength.run_positive payload padding tail
  obtain ⟨t, ht, hs⟩ := seq_bounded_runs AssignmentLength.machine seed _ _ _ i (2 * payload.length + 7) .accept hr
    (seed_run payload.length ((AssignmentLength.padded payload padding).map bitToSymbol ++ .mark :: tail))
  exact ⟨t, by omega, hs⟩

theorem zero (width : Nat) (tail : List Symbol) :
    ∃ t, t ≤ 2 * width + 3 ∧
      steps machine ⟨.running machine.start, BinaryCounter.layout (List.replicate width false) [] tail⟩ t =
        ⟨.halted .reject, BinaryCounter.layout (List.replicate width false) [] tail⟩ := by
  obtain ⟨i, hi, hr⟩ := AssignmentLength.run_zero width tail
  obtain ⟨t, ht, hs⟩ := seq_bounded_reject AssignmentLength.machine seed _ _ i hr
  exact ⟨t, by omega, hs⟩

end PNP.TM.LiteralSetup
