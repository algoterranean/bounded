import PNP.TM.FirstOccurrenceLoop
import PNP.TM.SeenStorage
import PNP.TM.ExhaustiveSearch

/-! Restore the single-assignment search tape after parsing or rejection.
The source formula must have no pinned token: completed tokens restore it
before calling this routine, and unterminated tokens never pin a zero.
The index may be nonzero on an abort path. -/
namespace PNP.TM.ParserCleanup

open PNP.Strings SegmentScan Tape

def eraseLeft : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, s, .left⟩
    | 1, .one => ⟨.running 1, .blank, .left⟩
    | 1, .mark => ⟨.running 2, .blank, .left⟩
    | 2, .mark => ⟨.running 3, .blank, .left⟩
    | 3, .mark => ⟨.running 4, .blank, .right⟩
    | 4, .blank => ⟨.running 4, s, .right⟩
    | 4, .mark => ⟨.halted .accept, s, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem eraseLeft_run (length : Nat) (older data : List Symbol) :
    steps eraseLeft ⟨.running eraseLeft.start,
      fromRight (LiteralSetup.frame length 0 ++ older) (.mark :: data)⟩ (2 * length + 7) =
        ⟨.halted .accept, fromRight (List.replicate (length + 3) .blank ++ older) (.mark :: data)⟩ := by
  have h0 := step_left eraseLeft 0 .mark .mark (.running 1)
    (LiteralSetup.frame length 0 ++ older) data rfl
  have h1 := scan_left eraseLeft 1 (fun _ => .blank) (List.replicate length .one)
    (.mark :: .mark :: .mark :: older) (.mark :: data) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_replicate, List.reverse_replicate] at h1
  have h2 : steps eraseLeft ⟨.running 1, fromLeft (.mark :: .mark :: .mark :: older)
      (List.replicate length .blank ++ .mark :: data)⟩ 3 =
      ⟨.running 4, fromRight (.blank :: older) (List.replicate (length + 2) .blank ++ .mark :: data)⟩ := by
    simp only [List.replicate_succ, List.cons_append]
    rfl
  have h3 := scan_right eraseLeft 4 id (List.replicate (length + 2) .blank) (.blank :: older)
    (.mark :: data) (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h3
  have h4 : steps eraseLeft ⟨.running 4,
      fromRight (List.replicate (length + 2) .blank ++ .blank :: older) (.mark :: data)⟩ 1 =
      ⟨.halted .accept, fromRight (List.replicate (length + 3) .blank ++ older) (.mark :: data)⟩ := by
    rw [show List.replicate (length + 3) Symbol.blank = List.replicate (length + 2) .blank ++ [.blank] by
      exact List.replicate_succ']
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have h0' : steps eraseLeft ⟨.running eraseLeft.start,
      fromRight (LiteralSetup.frame length 0 ++ older) (.mark :: data)⟩ 1 =
      ⟨.running 1, fromLeft (List.replicate length .one ++ .mark :: .mark :: .mark :: older) (.mark :: data)⟩ := by
    simpa only [LiteralSetup.frame, List.replicate_zero, List.nil_append, List.append_assoc,
      List.cons_append] using h0
  have h := chain (chain (chain (chain h0' h1) h2) h3) h4
  rwa [show 1 + length + 3 + (length + 2) + 1 = 2 * length + 7 by omega] at h

def finish : TM 12 := seq (SeenStorage.machine true) eraseLeft

theorem finish_run (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (length seen : Nat) :
    ∃ t output, t ≤ 2 * (assignment.length + formula.length + seen) + 2 * length + 14 ∧
      steps finish ⟨.running finish.start,
        FirstOccurrenceLoop.layout assignment formula length 0 0 0 seen []⟩ t =
        ⟨.halted .accept, output⟩ ∧
      TapeEquiv output (BinaryCounter.layout assignment [] (formula ++ [.mark])) := by
  have hs := SeenStorage.clear assignment formula hf seen (LiteralSetup.frame length 0)
  have he := eraseLeft_run length [] (SeenStorage.body assignment formula (List.replicate (seen + 1) .blank))
  simp only [List.append_nil] at he
  obtain ⟨t, ht, hr⟩ := seq_bounded_runs (SeenStorage.machine true) eraseLeft _ _ _
    (2 * (assignment.length + formula.length + seen) + 7) (2 * length + 7) .accept hs he
  refine ⟨t, fromRight (List.replicate (length + 3) .blank)
    (.mark :: SeenStorage.body assignment formula (List.replicate (seen + 1) .blank)), by omega, ?_, ?_⟩
  · simpa only [FirstOccurrenceLoop.layout, FirstOccurrenceLoop.left, LiteralSetup.frame,
      OffsetCounter.requests, List.replicate_zero, List.nil_append] using hr
  · refine ⟨rfl, ?_, ?_⟩
    · exact (AssignmentLength.cleared_equiv (length + 3) []).2.1
    · change ListEquiv (SeenStorage.body assignment formula (List.replicate (seen + 1) .blank))
        (assignment.map bitToSymbol ++ .mark :: (formula ++ [.mark]))
      have hbody : SeenStorage.body assignment formula (List.replicate (seen + 1) .blank) =
          (assignment.map bitToSymbol ++ .mark :: (formula ++ [.mark])) ++ List.replicate (seen + 1) .blank := by
        simp only [SeenStorage.body, List.append_assoc, List.cons_append, List.nil_append]
      rw [hbody]
      exact LiteralIndexClear.append_blanks_equiv _ (seen + 1)

def anchor : TM 21 := seq LiteralIndexClear.machine finish

theorem anchor_run (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (length index seen : Nat) :
    ∃ t output, t ≤ 4 * length + 2 * index + 2 * (assignment.length + formula.length + seen) + 23 ∧
      steps anchor ⟨.running anchor.start,
        FirstOccurrenceLoop.layout assignment formula length 0 index 0 seen []⟩ t =
        ⟨.halted .accept, output⟩ ∧
      TapeEquiv output (BinaryCounter.layout assignment [] (formula ++ [.mark])) := by
  have hj := LiteralIndexClear.run length index (SeenCounter.data assignment formula 0 seen)
  obtain ⟨j, output, hj', hr, he⟩ := finish_run assignment formula hf length seen
  have heq : TapeEquiv (OffsetCounter.layout 0 0 0 length (List.replicate index .blank)
      (SeenCounter.data assignment formula 0 seen))
      (FirstOccurrenceLoop.layout assignment formula length 0 0 0 seen []) := by
    rw [FirstOccurrenceLoop.layout_offset]
    exact LiteralIndexClear.output_equiv length index _
  obtain ⟨actual, ha, he'⟩ := ExhaustiveSearch.run_equiv finish heq hr
  obtain ⟨t, ht, hs⟩ := seq_bounded_runs LiteralIndexClear.machine finish _ _ _ (2 * length + 2 * index + 9) j .accept hj ha
  refine ⟨t, actual, by omega, ?_, he'.trans he⟩
  simpa only [FirstOccurrenceLoop.layout_offset] using hs

def rewind : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, s => ⟨.running 1, s, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, s, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.halted .accept, s, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem rewind_run (assignment before : BitString) (length index : Nat) (head : Symbol) (later : List Symbol) :
    steps rewind ⟨.running rewind.start, LiteralIndex.cursor assignment before length index (head :: later)⟩
      (before.length + assignment.length + 3) =
      ⟨.halted .accept, OffsetCounter.layout 0 index 0 length []
        (assignment.map bitToSymbol ++ .mark :: (before.map bitToSymbol ++ head :: later))⟩ := by
  let F := LiteralSetup.frame length index
  let A := (assignment.map bitToSymbol).reverse ++ .mark :: F
  have h0 := step_left rewind 0 head head (.running 1) ((before.map bitToSymbol).reverse ++ .mark :: A) later rfl
  have h1 := scan_left rewind 1 id (before.map bitToSymbol).reverse (.mark :: A) (head :: later) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h1
  have h2 := step_fromLeft rewind 1 .mark .mark (.running 2) A (before.map bitToSymbol ++ head :: later) rfl
  have h3 := scan_left rewind 2 id (assignment.map bitToSymbol).reverse (.mark :: F)
    (.mark :: (before.map bitToSymbol ++ head :: later)) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h3
  have h4 : steps rewind ⟨.running 2, fromLeft (.mark :: F)
      (assignment.map bitToSymbol ++ .mark :: (before.map bitToSymbol ++ head :: later))⟩ 1 =
      ⟨.halted .accept, OffsetCounter.layout 0 index 0 length []
        (assignment.map bitToSymbol ++ .mark :: (before.map bitToSymbol ++ head :: later))⟩ := by
    rw [LiteralSetup.layout_eq]; rfl
  have h := chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) h4
  rwa [show 1 + before.length + 1 + assignment.length + 1 = before.length + assignment.length + 3 by omega] at h

def machine : TM 24 := seq rewind anchor

theorem run (assignment before rest : BitString) (length index seen : Nat) :
    ∃ t output, t ≤ 4 * length + 2 * index + 3 * assignment.length + 3 * before.length + 2 * rest.length + 2 * seen + 26 ∧
      steps machine ⟨.running machine.start, LiteralIndex.cursor assignment before length index
        (rest.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen)⟩ t = ⟨.halted .accept, output⟩ ∧
      TapeEquiv output (BinaryCounter.layout assignment [] ((before ++ rest).map bitToSymbol ++ [.mark])) := by
  have hp : ∃ head later, rest.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen = head :: later := by
    cases rest with
    | nil => exact ⟨.mark, _, rfl⟩
    | cons b bs => exact ⟨bitToSymbol b, _, rfl⟩
  obtain ⟨head, later, hsource⟩ := hp
  have hr := rewind_run assignment before length index head later
  rw [← hsource] at hr
  have htape : OffsetCounter.layout 0 index 0 length []
      (assignment.map bitToSymbol ++ .mark :: (before.map bitToSymbol ++ (rest.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen))) =
      FirstOccurrenceLoop.layout assignment ((before ++ rest).map bitToSymbol) length 0 index 0 seen [] := by
    rw [FirstOccurrenceLoop.layout_offset]
    simp only [SeenCounter.data, List.map_append, List.append_assoc]
  rw [htape] at hr
  have hf : ∀ s ∈ (before ++ rest).map bitToSymbol, s ≠ .mark := by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> decide
  obtain ⟨j, output, hj, hs, he⟩ := anchor_run assignment ((before ++ rest).map bitToSymbol) hf length index seen
  obtain ⟨t, ht, hu⟩ := seq_bounded_runs rewind anchor _ _ _ (before.length + assignment.length + 3) j .accept hr hs
  refine ⟨t, output, ?_, hu, he⟩
  simp only [List.length_map, List.length_append] at hj
  omega

end PNP.TM.ParserCleanup
