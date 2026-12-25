import PNP.Complexity.MachineDescriptionCheck

/-! The protected three-mark boundary survives every machine-description
exit after the state-count header has parsed. This includes missing list
headers, exhausted semantic bounds, and missing field terminators. The
route crosses interior blanks; it does not identify blank cells with the
edge of the workspace. -/
namespace PNP.Complexity.DescriptionRejectBoundary

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.TripleMark

/-- A guarded segment resets a scan arriving with at most one mark. -/
def Guarded (word : List Symbol) : Prop :=
  ∀ q : Fin 3, q.val ≤ 1 → Route q word 0

/-- A leading nonmark also permits arrival after a pair of marks. -/
def Reset (word : List Symbol) : Prop := ∀ q : Fin 3, Route q word 0

theorem guarded_append (hp : FrameRoutes.Pass before) (hw : Guarded word) :
    Guarded (before ++ word) := by
  intro q hq
  obtain ⟨r, hr, ht⟩ := hp q hq
  exact ht.append (hw r hr)

theorem guarded_mark (hw : Reset word) : Guarded (.mark :: word) := by
  intro q hq
  have h : q = 0 ∨ q = 1 := by omega
  rcases h with rfl | rfl
  · exact .mark0 (hw 1)
  · exact .mark1 (hw 2)

theorem guarded_replicate (s : Symbol) (hs : s ≠ .mark) (count : Nat)
    (hw : Guarded word) : Guarded (List.replicate count s ++ word) :=
  guarded_append (FrameRoutes.replicate_pass s hs count) hw

theorem guarded_saved (hw : FrameRoutes.Safe word) : Guarded (word ++ [.one]) := by
  intro q hq
  obtain ⟨r, _, ht⟩ := hw.1 q hq
  exact ht.append (.clean .one (by decide) (.nil 0))

/-- The left zipper reaches exactly the protected delimiter before `outer`. -/
def Reaches (outer : List Symbol) (t : Tape) : Prop :=
  ∃ segment, Route 0 segment 0 ∧ t.left = segment ++ delimiter ++ outer

theorem reaches_fromRight (hr : Route 0 segment 0) (outer right : List Symbol) :
    Reaches outer (fromRight (segment ++ delimiter ++ outer) right) := by
  refine ⟨segment, hr, ?_⟩
  cases right <;> rfl

theorem bounded_result (used bound gap : Nat) (input : BitString)
    (word outer right : List Symbol) (hw : Guarded word) :
    Reaches outer (BoundedUnary.resultTape used bound gap input
      (word ++ delimiter ++ outer) right) := by
  induction bound generalizing used gap input with
  | zero =>
      have hr := (Route.replicate .zero (by decide) used).append (.mark0 (hw 1 (by decide)))
      simpa only [BoundedUnary.resultTape, BoundedUnary.exhaustedTape,
        List.append_assoc, List.cons_append] using reaches_fromRight hr outer
          (List.replicate gap .blank ++ .mark :: (input.map bitToSymbol ++ .blank :: right))
  | succ bound ih =>
      cases input with
      | nil =>
          have hz := (Route.replicate .zero (by decide) (used + 1)).append (.mark0 (hw 1 (by decide)))
          have ho := (Route.replicate .one (by decide) bound).append hz
          have hg := (Route.replicate .blank (by decide) gap).append ho
          have hr := Route.clean .blank (by decide) (q := (0 : Fin 3)) hg
          simpa only [BoundedUnary.resultTape, BoundedUnary.missingTape,
            List.reverse_append, List.reverse_replicate, List.append_assoc,
            List.cons_append] using reaches_fromRight hr outer (.blank :: right)
      | cons b input =>
          cases b with
          | false =>
              simpa only [BoundedUnary.resultTape, BoundedUnary.layout,
                List.append_assoc, List.cons_append] using
                reaches_fromRight (.mark0 (hw 1 (by decide))) outer
                  (List.replicate 0 .zero ++ List.replicate (used + bound + 1) .one ++
                    List.replicate (gap + 1) .blank ++ .mark :: (input.map bitToSymbol ++ .blank :: right))
          | true => exact ih (used + 1) (gap + 1) input

theorem inner_guarded (used count : Nat) (hw : Reset word) :
    Guarded (List.replicate count .one ++ List.replicate used .zero ++ .mark :: word) := by
  simpa only [List.append_assoc] using guarded_replicate .one (by decide) count
    (guarded_replicate .zero (by decide) used (guarded_mark hw))

theorem validated_result (used count bound gap : Nat) (input : BitString)
    (word outer right : List Symbol) (hb : 0 < bound) (hw : Reset word) :
    Reaches outer (ValidatedFields.resultTape used count bound gap input
      (word ++ delimiter ++ outer) right) := by
  induction count generalizing used gap input with
  | zero =>
      obtain ⟨bound, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bound ≠ 0)
      have hs := guarded_replicate .zero (by decide) used (guarded_mark hw)
      obtain ⟨q, _, hg⟩ := FrameRoutes.replicate_pass .blank (by decide) gap 1 (by decide)
      have ho := Route.replicate_pos .one (by decide) bound q
      have hr := Route.mark0 ((hg.append ho).append (.mark0 (hs 1 (by decide))))
      simpa only [ValidatedFields.resultTape, ValidatedFields.exitTape, ValidatedFields.exitFrame,
        List.append_assoc, List.cons_append] using
        reaches_fromRight hr outer (input.map bitToSymbol ++ .blank :: right)
  | succ count ih =>
      have hbad := bounded_result 0 bound gap input
        (List.replicate count .one ++ List.replicate (used + 1) .zero ++ .mark :: word)
        outer right (inner_guarded (used + 1) count hw)
      simp only [List.append_assoc, List.cons_append] at hbad
      cases hp : PrefixCode.parseNat input with
      | none => simpa only [ValidatedFields.resultTape, hp, ValidatedFields.innerFrame,
          List.append_assoc, List.cons_append] using hbad
      | some parsed =>
          obtain ⟨value, rest⟩ := parsed
          by_cases hv : value < bound
          · simpa only [ValidatedFields.resultTape, hp, hv, ↓reduceIte] using
              ih (used + 1) (gap + value + 1) rest
          · simpa only [ValidatedFields.resultTape, hp, hv, ↓reduceIte, ValidatedFields.innerFrame,
              List.append_assoc, List.cons_append] using hbad

theorem copy_reset (bound gap count : Nat) (hw : Guarded word) :
    Reset (GapCounterPrepare.copyFrame bound gap count word) := by
  intro q
  have hz := FrameRoutes.nonmarks_reset (List.replicate count .one)
    (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; decide) .zero (by decide) q
  have hg := Route.replicate .blank (by decide) gap
  have hb := Route.replicate .one (by decide) bound
  simpa only [GapCounterPrepare.copyFrame, GapCounterPrepare.pair, List.map_append,
    List.map_cons, List.map_replicate, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, SparseWord.symbol, bitToSymbol, List.append_assoc,
    List.cons_append, List.singleton_append] using
    ((hz.append hg).append hb).append (.mark0 (hw 1 (by decide)))

theorem gap_result (bound gap : Nat) (input : BitString) (word outer : List Symbol)
    (hb : 0 < bound) (hw : Guarded word) :
    Reaches outer (GapValidatedList.resultTape bound gap input (word ++ delimiter ++ outer)) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      have hm := Route.mark0 (hw 1 (by decide))
      have hr := (Route.replicate .one (by decide) input.length).append
        (.clean .zero (by decide) ((Route.replicate .blank (by decide) gap).append
          ((Route.replicate .one (by decide) bound).append hm)))
      simpa only [GapValidatedList.resultTape, hp, GapCounterPrepare.rejectTape,
        List.append_assoc, List.cons_append] using reaches_fromRight hr outer [.blank]
  | some parsed =>
      obtain ⟨count, rest⟩ := parsed
      have ht := validated_result 0 count bound 0 rest
        (GapCounterPrepare.copyFrame bound gap count word) outer [] hb (copy_reset bound gap count hw)
      simpa only [GapValidatedList.resultTape, hp, GapCounterPrepare.copyFrame,
        List.append_assoc, List.cons_append] using ht

theorem resume_reaches (bound gap : Nat) (input : BitString) (word outer : List Symbol)
    (hb : 0 < bound) (hw : Guarded word) :
    Reaches outer (GapValidatedList.resumeTape bound gap input (word ++ delimiter ++ outer)) := by
  obtain ⟨bound, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bound ≠ 0)
  obtain ⟨q, _, hg⟩ := FrameRoutes.replicate_pass .blank (by decide) gap 1 (by decide)
  have ho := Route.replicate_pos .one (by decide) bound q
  have hr := Route.mark0 ((hg.append ho).append (.mark0 (hw 1 (by decide))))
  simpa only [GapValidatedList.resumeTape, List.append_assoc, List.cons_append] using
    reaches_fromRight hr outer (input.map bitToSymbol ++ [.blank])

theorem lists_result (n count gap : Nat) (input : BitString) (word outer : List Symbol)
    (hw : Guarded word) :
    Reaches outer (FixedTransitionLists.resultTape n count gap input (word ++ delimiter ++ outer)) := by
  induction count generalizing gap input word with
  | zero => exact resume_reaches _ _ _ _ _ (by omega) hw
  | succ count ih =>
      cases hp : (UniversalBoundedNP.transitionCode n).list.parse input with
      | none => simpa only [FixedTransitionLists.resultTape, hp] using
          gap_result (12 * (n + 2)) gap input word outer (by omega) hw
      | some parsed =>
          obtain ⟨values, rest⟩ := parsed
          have hn := guarded_append (FrameRoutes.frame_pass (12 * (n + 2)) gap values.length) hw
          have ht := ih (TransitionListPair.gapSize n values) rest
            (FrameRoutes.frame (12 * (n + 2)) gap values.length ++ word) hn
          simpa only [FixedTransitionLists.resultTape, hp, TransitionRowNavigation.nextFrame_eq,
            List.append_assoc] using ht

/-- The counter may be partly spent, but its total size is unchanged. -/
def Boundary (older : List Symbol) (total : Nat) (t : Tape) : Prop :=
  ∃ used remaining, used + remaining = total ∧ Reaches (OuterCounter.frame used remaining older) t

theorem rows_result (n used remaining gap : Nat) (input : BitString) (word older : List Symbol)
    (hw : FrameRoutes.Safe word) :
    Boundary older (used + remaining) (TransitionRows.resultTape n used remaining gap input word older) := by
  induction remaining generalizing used gap input word with
  | zero =>
      refine ⟨used, 0, rfl, ?_⟩
      have ht := resume_reaches (12 * (n + 2)) gap input (word ++ [.one])
        (OuterCounter.frame used 0 older) (by omega) (guarded_saved hw)
      simpa only [TransitionRows.resultTape, TransitionRowCounter.layout,
        TransitionRowNavigation.protectedFrame, List.append_assoc] using ht
  | succ remaining ih =>
      cases hp : (UniversalBoundedNP.rowCode n).parse input with
      | none =>
          refine ⟨used + 1, remaining, by omega, ?_⟩
          have ht := lists_result n 4 gap input (word ++ [.one])
            (OuterCounter.frame (used + 1) remaining older) (guarded_saved hw)
          simpa only [TransitionRows.resultTape, hp, TransitionRowNavigation.protectedFrame,
            List.append_assoc] using ht
      | some parsed =>
          obtain ⟨row, rest⟩ := parsed
          have ht := ih (used + 1) (TransitionRows.nextGap n gap row) rest
            (TransitionRows.nextWord n gap row word) (TransitionRows.nextWord_safe n gap row hw)
          simpa only [TransitionRows.resultTape, hp, Nat.add_assoc, Nat.add_comm 1 remaining] using ht

theorem header_result (strict : Bool) (bound gap used remaining : Nat) (input : BitString)
    (word older : List Symbol) (hb : 0 < bound) (hw : FrameRoutes.Safe word) :
    Boundary older (used + remaining)
      (UnaryHeaderCheck.resultTape strict bound gap used remaining input word older) := by
  refine ⟨0, used + remaining, by omega, ?_⟩
  have ht := resume_reaches bound (UnaryHeaderCheck.scan strict gap used remaining input).gap
    (UnaryHeaderCheck.scan strict gap used remaining input).suffix (word ++ [.one])
    (OuterCounter.frame 0 (used + remaining) older) hb (guarded_saved hw)
  simpa only [UnaryHeaderCheck.resultTape, TransitionRowCounter.layout,
    TransitionRowNavigation.protectedFrame, List.append_assoc] using ht

theorem description_rows (n gap : Nat) (input : BitString) (older : List Symbol) :
    Boundary older n (MachineDescriptionCheck.rowsResult n gap input older) := by
  have hh := header_result false (12 * (n + 2)) gap 0 n input [] older (by omega) FrameRoutes.safe_nil
  cases hp : PrefixCode.parseNat input with
  | none => simpa only [MachineDescriptionCheck.rowsResult, hp, Nat.zero_add] using hh
  | some parsed =>
      obtain ⟨count, body⟩ := parsed
      by_cases hn : count = n
      · simpa only [MachineDescriptionCheck.rowsResult, hp, hn, ↓reduceIte, Nat.zero_add] using
          rows_result n 0 n (gap + count + 1) body [] older FrameRoutes.safe_nil
      · simpa only [MachineDescriptionCheck.rowsResult, hp, hn, ↓reduceIte, Nat.zero_add] using hh

theorem description_tail (n gap : Nat) (input : BitString) (older : List Symbol) :
    Boundary older n (MachineDescriptionCheck.tailResult n gap input older) := by
  have hh := header_result true (12 * (n + 2)) gap 0 n input [] older (by omega) FrameRoutes.safe_nil
  cases hp : PrefixCode.parseNat input with
  | none => simpa only [MachineDescriptionCheck.tailResult, hp, Nat.zero_add] using hh
  | some parsed =>
      obtain ⟨start, table⟩ := parsed
      by_cases hn : start < n
      · simpa only [MachineDescriptionCheck.tailResult, hp, hn, ↓reduceIte] using
          description_rows n (gap + start + 1) table older
      · simpa only [MachineDescriptionCheck.tailResult, hp, hn, ↓reduceIte, Nat.zero_add] using hh

/-- No successful machine parse is required: the single state-count header
is enough to locate the protected boundary on every subsequent exit. -/
theorem description_result (raw rest : BitString) (n : Nat) (older : List Symbol)
    (hp : PrefixCode.parseNat raw = some (n, rest)) :
    Boundary older n (MachineDescriptionCheck.resultTape raw older) := by
  simpa only [MachineDescriptionCheck.resultTape, hp] using description_tail n 0 rest older

/-- The all-input parser runtime also bounds its represented workspace,
without requiring a successful machine-description parse. -/
theorem result_span (raw : BitString) :
    tapeSpan (MachineDescriptionCheck.resultTape raw (InputStateBound.sourceFrame raw)) ≤
      MachineDescriptionCheck.timePolynomial.eval raw.length + raw.length + 1 := by
  obtain ⟨k, hk, ht⟩ := MachineDescriptionCheck.raw_polynomial_run raw
  have hs := steps_span MachineDescriptionCheck.rawMachine
    (initConfig MachineDescriptionCheck.rawMachine raw) k
  rw [ht] at hs
  have hi : tapeSpan (initConfig MachineDescriptionCheck.rawMachine raw).tape ≤ raw.length + 1 := by
    cases raw <;> simp [initConfig, initTape, tapeSpan] <;> omega
  change tapeSpan (MachineDescriptionCheck.resultTape raw (InputStateBound.sourceFrame raw)) ≤ _ at hs
  omega

end PNP.Complexity.DescriptionRejectBoundary
