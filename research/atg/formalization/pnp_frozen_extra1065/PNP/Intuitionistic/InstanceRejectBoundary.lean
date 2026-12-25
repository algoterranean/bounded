import PNP.Intuitionistic.ParsedMasterNavigation
import PNP.Complexity.DescriptionRejectBoundary
import PNP.TM.GuardedTriple

/-! Locate the zero-guarded outer delimiter on every failed instance parse
after the first state-count header. Input and clock frames may contain
arbitrarily many adjacent marks at joins; the guarded route proves these
are crossed without mistaking them for the outer counter. -/
namespace PNP.Intuitionistic.SATArithmetic.InstanceRejectBoundary

open PNP.Strings PNP.TM PNP.Complexity PNP.TM.SegmentScan PNP.TM.GuardedTriple

def Reaches (outer : List Symbol) (t : Tape) : Prop :=
  ∃ segment, Route 0 segment 0 ∧ t.left = segment ++ TripleMark.delimiter ++ outer

def Boundary (older : List Symbol) (total : Nat) (t : Tape) : Prop :=
  ∃ used remaining, used + remaining = total ∧ Reaches (OuterCounter.frame used remaining older) t

theorem fromRight_reaches (hr : Route 0 segment 0) (outer right : List Symbol) :
    Reaches outer (fromRight (segment ++ TripleMark.delimiter ++ outer) right) := by
  refine ⟨segment, hr, ?_⟩
  cases right <;> rfl

theorem of_description_boundary
    (h : DescriptionRejectBoundary.Boundary older total t) : Boundary older total t := by
  obtain ⟨used, remaining, hc, segment, hr, ht⟩ := h
  exact ⟨used, remaining, hc, segment, lift hr, ht⟩

theorem lead_reset (n gap : Nat) (word : List Symbol) (hw : FrameRoutes.Safe word) :
    Reset (ParsedMasterNavigation.lead n gap word) := by
  obtain ⟨q, _, hr⟩ := hw.1 1 (by decide)
  have ht := lift (TripleMark.Route.mark0
    (hr.append (.clean .one (by decide) (.nil 0))))
  have hb : Reset (List.replicate (12 * (n + 2)) .one ++ .mark :: (word ++ [.one])) := by
    have he : 12 * (n + 2) = (12 * (n + 2) - 1) + 1 := by omega
    rw [he]
    exact positive_reset .one (by decide) (by decide) _ ht
  simpa only [ParsedMasterNavigation.lead, List.append_assoc] using
    replicate_reset .blank (by decide) (by decide) gap hb

theorem description_frame (raw suffix : BitString) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : UniversalBoundedNP.parseMachine raw = some (M, suffix)) :
    ∃ count segment, Reset segment ∧ InstanceSyntax.descriptionFrame raw older =
      segment ++ TripleMark.delimiter ++ OuterCounter.frame count 0 older := by
  obtain ⟨n, start, rest, table, body, rows, hn, hs, hstart, hc, hr⟩ :=
    MachineDescriptionCheck.parse_headers raw suffix M hp
  have hl := (PrefixCode.parseItems_spec (UniversalBoundedNP.rowCode n) n body rows suffix hr).1
  obtain ⟨gap, word, hw, he⟩ := ParsedMasterNavigation.parsed_rows_frame n 0 (start + n + 2)
    rows suffix [] older FrameRoutes.safe_nil
  refine ⟨n, ParsedMasterNavigation.lead n gap word, lead_reset n gap word hw, ?_⟩
  rw [InstanceSyntax.descriptionFrame,
    MachineDescriptionCheck.result_after_headers n start raw rest table body older hn hs hstart hc,
    TransitionRows.result_success n 0 n (start + n + 2) body suffix rows [] older hr, he, hl, Nat.zero_add]

/-- Before a saved payload, at most one preceding mark is harmless even
when its gap has length zero. The payload is followed by a resetting segment. -/
theorem saved_low (values : BitString) (gap : Nat) (hs : Reset segment)
    (q : Fin 4) (hq : q.val < 2) :
    Route q (List.replicate gap .blank ++ .mark :: (values.map bitToSymbol ++ .mark :: segment)) 0 := by
  induction gap generalizing q with
  | zero =>
      have h : q = 0 ∨ q = 1 := by omega
      rcases h with rfl | rfl
      · exact .step rfl (bits_before_reset values (mark_reset hs) 1 (by decide))
      · exact .step rfl (bits_before_reset values (mark_reset hs) 2 (by decide))
  | succ gap ih => exact .step rfl (ih 0 (by decide))

theorem saved_reset (values : BitString) (hs : Reset segment) :
    Reset (List.replicate values.length .blank ++ .mark ::
      ((values.map bitToSymbol).reverse ++ .mark :: segment)) := by
  cases values with
  | nil => exact mark_reset (mark_reset hs)
  | cons b rest =>
      have ht := saved_low (b :: rest).reverse rest.length hs 0 (by decide)
      have hu := nonzero_reset .blank (by decide) (by decide) ht
      simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.map_reverse] using hu

theorem counted_result (saved : BitString) (count gap : Nat) (input : BitString)
    (segment outer : List Symbol) (hs : Reset segment) :
    Reaches outer (CountedBits.resultTape saved count gap input
      (segment ++ TripleMark.delimiter ++ outer) []) := by
  induction count generalizing saved gap input with
  | zero =>
      have hr := Route.step (q := (0 : Fin 4)) (s := Symbol.mark) rfl (saved_low saved gap hs 1 (by decide))
      have ht := fromRight_reaches hr outer (input.map bitToSymbol ++ [.blank])
      cases input <;> simpa only [CountedBits.resultTape, CountedBits.finishedTape,
        List.append_assoc, List.cons_append] using ht
  | succ count ih =>
      cases input with
      | nil =>
          have hm := Route.step (q := (0 : Fin 4)) (s := Symbol.mark) rfl
            (Route.step (q := (1 : Fin 4)) (s := Symbol.mark) rfl
              (bits_before_reset saved (mark_reset hs) 2 (by decide)))
          have ho := (replicate_route .one (by decide) count).append hm
          have hg := (replicate_route .blank (by decide) gap).append ho
          have hr := Route.step (q := (0 : Fin 4)) (s := Symbol.blank) rfl hg
          have ht := fromRight_reaches hr outer [.blank]
          simpa only [CountedBits.resultTape, CountedBits.missingTape, List.reverse_append,
            List.reverse_replicate, List.append_assoc, List.cons_append] using ht
      | cons b rest => exact ih (b :: saved) (gap + 1) rest

theorem bits_result (input : BitString) (segment outer : List Symbol) (hs : Reset segment) :
    Reaches outer (BitStringField.resultTape input (segment ++ TripleMark.delimiter ++ outer)) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      have hr := reversed_bits_before_reset input (mark_reset (mark_reset hs)) 0 (by decide)
      simpa only [BitStringField.resultTape, hp, List.append_assoc, List.cons_append] using
        fromRight_reaches hr outer [.blank]
  | some parsed =>
      obtain ⟨count, rest⟩ := parsed
      simpa only [BitStringField.resultTape, hp] using counted_result [] count 0 rest segment outer hs

theorem clock_result (input : BitString) (segment outer : List Symbol) (hs : Reset segment) :
    Reaches outer (ClockField.resultTape input (segment ++ TripleMark.delimiter ++ outer)) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      have hr := replicate_reset .one (by decide) (by decide) input.length (mark_reset hs)
      simpa only [ClockField.resultTape, hp, StateBound.rejectTape,
        List.append_assoc, List.cons_append] using fromRight_reaches (hr 0) outer [.blank]
  | some parsed =>
      obtain ⟨clock, rest⟩ := parsed
      have hr := mark_reset (replicate_reset .one (by decide) (by decide) clock (mark_reset hs))
      simpa only [ClockField.resultTape, hp, BitStringField.inputTape, StateBound.sourceFrame,
        List.append_assoc, List.cons_append] using fromRight_reaches (hr 0) outer (rest.map bitToSymbol ++ [.blank])

theorem tail_reject (input : BitString) (segment outer : List Symbol) (hs : Reset segment)
    (hbad : InstanceTail.parse input = none) :
    Reaches outer (InstanceTail.resultTape input (segment ++ TripleMark.delimiter ++ outer)) := by
  cases hb : PrefixCode.bits.parse input with
  | none => simpa only [InstanceTail.resultTape, hb] using bits_result input segment outer hs
  | some parsed =>
      obtain ⟨bits, rest⟩ := parsed
      have ht := clock_result rest
        (List.replicate bits.length .blank ++ .mark :: ((bits.map bitToSymbol).reverse ++ .mark :: segment))
        outer (saved_reset bits hs)
      have hc : Reaches outer (ClockField.resultTape rest
          (BitStringField.nextFrame bits (segment ++ TripleMark.delimiter ++ outer))) := by
        simpa only [BitStringField.nextFrame, List.append_assoc, List.cons_append] using ht
      cases hp : PrefixCode.parseNat rest with
      | none => simpa only [InstanceTail.resultTape, hb, hp] using hc
      | some parsed =>
          obtain ⟨clock, suffix⟩ := parsed
          cases suffix with
          | nil => simp [InstanceTail.parse, hb, hp] at hbad
          | cons b suffix => simpa only [InstanceTail.resultTape, hb, hp] using hc

/-- Every rejection after a terminated first header reaches the same guarded
outer counter, including failures after the machine description succeeded. -/
theorem instance_reject (raw rest : BitString) (n : Nat) (older : List Symbol)
    (hp : PrefixCode.parseNat raw = some (n, rest)) (hbad : InstanceSyntax.parse raw = none) :
    ∃ total, Boundary older total (InstanceSyntax.resultTape raw older) := by
  cases hm : UniversalBoundedNP.parseMachine raw with
  | none =>
      refine ⟨n, ?_⟩
      simpa only [InstanceSyntax.resultTape, hm] using of_description_boundary
        (DescriptionRejectBoundary.description_result raw rest n older hp)
  | some parsed =>
      obtain ⟨M, tail⟩ := parsed
      obtain ⟨count, segment, hs, hf⟩ := description_frame raw tail M older hm
      have ht : InstanceTail.parse tail = none := by
        cases he : InstanceTail.parse tail with
        | none => rfl
        | some parsed => obtain ⟨bits, clock⟩ := parsed; simp [InstanceSyntax.parse, hm, he] at hbad
      refine ⟨count, count, 0, by omega, ?_⟩
      simpa only [InstanceSyntax.resultTape, hm, hf] using
        tail_reject tail segment (OuterCounter.frame count 0 older) hs ht

end PNP.Intuitionistic.SATArithmetic.InstanceRejectBoundary
