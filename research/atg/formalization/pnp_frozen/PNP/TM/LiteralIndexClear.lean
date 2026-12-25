import PNP.TM.LiteralIndex

/-! Erase a parsed literal's temporary index, retaining the assignment
length and the empty index-field delimiters for the next parser call. -/
namespace PNP.TM.LiteralIndexClear

open SegmentScan Tape

def machine : TM 9 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, s, .left⟩
    | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.running 3, s, .left⟩
    | 3, .one => ⟨.running 3, .blank, .left⟩
    | 3, .mark => ⟨.running 4, .blank, .right⟩
    | 4, .blank => ⟨.running 4, s, .right⟩
    | 4, .mark => ⟨.running 5, s, .left⟩
    | 5, .blank => ⟨.running 6, .mark, .right⟩
    | 6, .mark => ⟨.running 7, s, .right⟩
    | 7, .mark => ⟨.running 8, s, .right⟩
    | 8, .one => ⟨.running 8, s, .right⟩
    | 8, .mark => ⟨.halted .accept, s, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem run (length index : Nat) (data : List Symbol) :
    steps machine ⟨.running machine.start, OffsetCounter.layout 0 index 0 length [] data⟩
      (2 * length + 2 * index + 9) =
      ⟨.halted .accept, OffsetCounter.layout 0 0 0 length (List.replicate index .blank) data⟩ := by
  let D := List.replicate length Symbol.one ++ .mark :: data
  let J := List.replicate index Symbol.one ++ [.mark]
  have h0 := step_left machine 0 .mark .mark (.running 1) (LiteralSetup.frame length index) data rfl
  have h1 := scan_left machine 1 id (List.replicate length .one) (.mark :: .mark :: J) (.mark :: data) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h1
  have h2 : steps machine ⟨.running 1, fromLeft (.mark :: .mark :: J) D⟩ 2 =
      ⟨.running 3, fromLeft J (.mark :: .mark :: D)⟩ := by cases index <;> rfl
  have h3 := scan_left machine 3 (fun _ => .blank) (List.replicate index .one) [.mark] (.mark :: .mark :: D) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_replicate, List.reverse_replicate] at h3
  have h4 := step_right machine 3 .mark .blank (.running 4) []
    (List.replicate index .blank ++ .mark :: .mark :: D) rfl
  have h5 := scan_right machine 4 id (List.replicate index .blank) [.blank] (.mark :: .mark :: D) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h5
  have h6 : steps machine ⟨.running 4, fromRight (List.replicate index .blank ++ [.blank]) (.mark :: .mark :: D)⟩ 4 =
      ⟨.running 8, fromRight (.mark :: .mark :: .mark :: List.replicate index .blank) D⟩ := by
    rw [← List.replicate_succ', List.replicate_succ]
    cases length <;> rfl
  have h7 := scan_right machine 8 id (List.replicate length .one)
    (.mark :: .mark :: .mark :: List.replicate index .blank) (.mark :: data) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h7
  have h8 : steps machine ⟨.running 8, fromRight
      (List.replicate length .one ++ .mark :: .mark :: .mark :: List.replicate index .blank) (.mark :: data)⟩ 1 =
      ⟨.halted .accept, OffsetCounter.layout 0 0 0 length (List.replicate index .blank) data⟩ := by
    rw [OffsetCounter.layout_eq]; rfl
  have h := chain (chain (chain (chain (chain (chain (chain (chain (i := 1) h0 h1) h2) h3)
    (j := 1) h4) h5) h6) h7) h8
  rw [show 1 + length + 2 + index + 1 + index + 4 + length + 1 = 2 * length + 2 * index + 9 by omega] at h
  simpa only [LiteralSetup.layout_eq] using h

theorem append_blanks_equiv (pre : List Symbol) (count : Nat) :
    ListEquiv (pre ++ List.replicate count .blank) pre := by
  have hb : ListEquiv (List.replicate count Symbol.blank) [] :=
    (AssignmentLength.cleared_equiv count []).2.1
  intro i
  induction pre generalizing i with
  | nil => exact hb i
  | cons s pre ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem output_equiv (length index : Nat) (data : List Symbol) :
    TapeEquiv (OffsetCounter.layout 0 0 0 length (List.replicate index .blank) data)
      (OffsetCounter.layout 0 0 0 length [] data) := by
  simp only [OffsetCounter.layout_eq, List.replicate_zero, List.nil_append]
  refine ⟨rfl, ?_, ListEquiv.refl _⟩
  simpa only [LiteralSetup.frame, List.replicate_zero, List.nil_append,
    List.append_assoc, List.cons_append, List.nil_append] using
    append_blanks_equiv (LiteralSetup.frame length 0) index

end PNP.TM.LiteralIndexClear
