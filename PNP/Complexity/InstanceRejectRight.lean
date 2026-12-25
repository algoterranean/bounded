import PNP.Complexity.InstanceSyntax
import PNP.TM.ParserRightErase

/-! Every rejected raw instance has a right suffix admitted by the fixed
seven-state eraser. The proof covers early headers, semantic bounds, counted
binary input, clocks, and trailing data. No successful-description hypothesis
is required at the final endpoint. -/
namespace PNP.Complexity.InstanceRejectRight

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.ParserRightErase

theorem marked_input (input : BitString) (left : List Symbol) :
    Shape (fromRight (.mark :: left) (input.map bitToSymbol ++ [.blank])) := by
  cases input with
  | nil => exact .ending 0 .mark left (by decide) (Or.inl rfl)
  | cons b rest => exact .bits _ b rest

theorem bounded_reject (used bound gap : Nat) (input : BitString) (left : List Symbol)
    (hb : 0 < used + bound) (hbad : BoundedUnary.check bound input = false) :
    Shape (BoundedUnary.resultTape used bound gap input left []) := by
  induction bound generalizing used gap input with
  | zero => exact .exhausted used gap input left (by omega)
  | succ bound ih =>
      cases input with
      | nil => exact .ending 0 .blank _ (by decide) (Or.inl rfl)
      | cons b rest =>
          cases b with
          | false => simp [BoundedUnary.check] at hbad
          | true => exact ih (used + 1) (gap + 1) rest (by omega) hbad

theorem validated_result (used count bound gap : Nat) (input : BitString) (left : List Symbol)
    (hb : 0 < bound) : Shape (ValidatedFields.resultTape used count bound gap input left []) := by
  induction count generalizing used gap input with
  | zero => exact marked_input input _
  | succ count ih =>
      cases hp : PrefixCode.parseNat input with
      | none =>
          have hbad : BoundedUnary.check bound input = false := by rw [BoundedUnary.check_eq_parse, hp]
          simpa only [ValidatedFields.resultTape, hp] using
            bounded_reject 0 bound gap input (ValidatedFields.innerFrame (used + 1) count left) (by omega) hbad
      | some parsed =>
          obtain ⟨value, rest⟩ := parsed
          by_cases hv : value < bound
          · simpa only [ValidatedFields.resultTape, hp, hv, ↓reduceIte] using
              ih (used + 1) (gap + value + 1) rest
          · have hbad : BoundedUnary.check bound input = false := by simp [BoundedUnary.check_eq_parse, hp, hv]
            simpa only [ValidatedFields.resultTape, hp, hv, ↓reduceIte] using
              bounded_reject 0 bound gap input (ValidatedFields.innerFrame (used + 1) count left) (by omega) hbad

theorem gap_reject (bound gap : Nat) (input : BitString) (left : List Symbol) (hb : 0 < bound) :
    Shape (GapCounterPrepare.rejectTape bound gap input left) := by
  cases input with
  | cons b rest =>
      simpa only [GapCounterPrepare.rejectTape, List.length_cons, List.replicate_succ,
        List.cons_append, List.replicate_zero, List.nil_append] using
        Shape.ending 0 .one (List.replicate rest.length .one ++ .zero ::
          (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: left)) (by decide) (Or.inl rfl)
  | nil =>
      cases gap with
      | zero =>
          obtain ⟨bound, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bound ≠ 0)
          simpa only [GapCounterPrepare.rejectTape, List.length_nil, List.replicate_zero,
            List.nil_append, List.replicate_succ, List.cons_append] using
            Shape.ending 1 .one (List.replicate bound .one ++ .mark :: left) (by decide) (Or.inr (by decide))
      | succ gap =>
          simpa only [GapCounterPrepare.rejectTape, List.length_nil, List.replicate_zero,
            List.nil_append, List.replicate_succ, List.cons_append] using
            Shape.ending 1 .blank (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: left)
              (by decide) (Or.inr (by decide))

theorem gap_result (bound gap : Nat) (input : BitString) (left : List Symbol) (hb : 0 < bound) :
    Shape (GapValidatedList.resultTape bound gap input left) := by
  cases hp : PrefixCode.parseNat input with
  | none => simpa only [GapValidatedList.resultTape, hp] using gap_reject bound gap input left hb
  | some parsed =>
      obtain ⟨count, rest⟩ := parsed
      simpa only [GapValidatedList.resultTape, hp] using
        validated_result 0 count bound 0 rest (GapCounterPrepare.copyFrame bound gap count left) hb

theorem resume_result (bound gap : Nat) (input : BitString) (left : List Symbol) :
    Shape (GapValidatedList.resumeTape bound gap input left) := marked_input input _

theorem lists_result (n count gap : Nat) (input : BitString) (left : List Symbol) :
    Shape (FixedTransitionLists.resultTape n count gap input left) := by
  induction count generalizing gap input left with
  | zero => exact resume_result _ _ _ _
  | succ count ih =>
      cases hp : (UniversalBoundedNP.transitionCode n).list.parse input with
      | none => simpa only [FixedTransitionLists.resultTape, hp] using gap_result (12 * (n + 2)) gap input left (by omega)
      | some parsed =>
          obtain ⟨values, rest⟩ := parsed
          simpa only [FixedTransitionLists.resultTape, hp] using
            ih (TransitionListPair.gapSize n values) rest (FixedTransitionLists.nextFrame n gap values left)

theorem rows_result (n used remaining gap : Nat) (input : BitString) (word older : List Symbol) :
    Shape (TransitionRows.resultTape n used remaining gap input word older) := by
  induction remaining generalizing used gap input word with
  | zero => exact resume_result _ _ _ _
  | succ remaining ih =>
      cases hp : (UniversalBoundedNP.rowCode n).parse input with
      | none =>
          simpa only [TransitionRows.resultTape, hp] using lists_result n 4 gap input
            (TransitionRowNavigation.protectedFrame word (OuterCounter.frame (used + 1) remaining older))
      | some parsed =>
          obtain ⟨row, rest⟩ := parsed
          simpa only [TransitionRows.resultTape, hp] using ih (used + 1)
            (TransitionRows.nextGap n gap row) rest (TransitionRows.nextWord n gap row word)

theorem header_result (strict : Bool) (bound gap used remaining : Nat) (input : BitString)
    (word older : List Symbol) :
    Shape (UnaryHeaderCheck.resultTape strict bound gap used remaining input word older) := resume_result _ _ _ _

theorem description_rows (n gap : Nat) (input : BitString) (older : List Symbol) :
    Shape (MachineDescriptionCheck.rowsResult n gap input older) := by
  have hh := header_result false (12 * (n + 2)) gap 0 n input [] older
  cases hp : PrefixCode.parseNat input with
  | none => simpa only [MachineDescriptionCheck.rowsResult, hp] using hh
  | some parsed =>
      obtain ⟨count, body⟩ := parsed
      by_cases hn : count = n
      · simpa only [MachineDescriptionCheck.rowsResult, hp, hn, ↓reduceIte] using
          rows_result n 0 n (gap + count + 1) body [] older
      · simpa only [MachineDescriptionCheck.rowsResult, hp, hn, ↓reduceIte] using hh

theorem description_tail (n gap : Nat) (input : BitString) (older : List Symbol) :
    Shape (MachineDescriptionCheck.tailResult n gap input older) := by
  have hh := header_result true (12 * (n + 2)) gap 0 n input [] older
  cases hp : PrefixCode.parseNat input with
  | none => simpa only [MachineDescriptionCheck.tailResult, hp] using hh
  | some parsed =>
      obtain ⟨start, table⟩ := parsed
      by_cases hn : start < n
      · simpa only [MachineDescriptionCheck.tailResult, hp, hn, ↓reduceIte] using
          description_rows n (gap + start + 1) table older
      · simpa only [MachineDescriptionCheck.tailResult, hp, hn, ↓reduceIte] using hh

theorem state_reject (input : BitString) (older : List Symbol) :
    Shape (StateBound.rejectTape input older) := by
  cases input with
  | nil => exact .ending 0 .mark older (by decide) (Or.inl rfl)
  | cons b rest =>
      simpa only [StateBound.rejectTape, List.length_cons, List.replicate_succ,
        List.cons_append, List.replicate_zero, List.nil_append] using
        Shape.ending 0 .one (List.replicate rest.length .one ++ .mark :: older) (by decide) (Or.inl rfl)

theorem description_result (raw : BitString) (older : List Symbol) :
    Shape (MachineDescriptionCheck.resultTape raw older) := by
  cases hp : PrefixCode.parseNat raw with
  | none => simpa only [MachineDescriptionCheck.resultTape, hp] using state_reject raw older
  | some parsed =>
      obtain ⟨n, rest⟩ := parsed
      simpa only [MachineDescriptionCheck.resultTape, hp] using description_tail n 0 rest older

theorem counted_result (saved : BitString) (count gap : Nat) (input : BitString) (older : List Symbol) :
    Shape (CountedBits.resultTape saved count gap input older []) := by
  induction count generalizing saved gap input with
  | zero =>
      cases input with
      | nil => exact .ending 0 .mark _ (by decide) (Or.inl rfl)
      | cons b rest => exact .bits _ b rest
  | succ count ih =>
      cases input with
      | nil => exact .ending 0 .blank _ (by decide) (Or.inl rfl)
      | cons b rest => exact ih (b :: saved) (gap + 1) rest

theorem bits_result (input : BitString) (older : List Symbol) :
    Shape (BitStringField.resultTape input older) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      have hi := (PrefixCode.parseNat_none_iff input).mp hp
      have he : (input.map bitToSymbol).reverse = List.replicate input.length Symbol.one := by
        rw [hi]; simp [bitToSymbol]
      rw [BitStringField.resultTape, hp, he]
      cases hn : input.length with
      | zero => exact .ending 0 .mark (.mark :: older) (by decide) (Or.inl rfl)
      | succ n =>
          simpa only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] using
            Shape.ending 0 .one (List.replicate n .one ++ .mark :: .mark :: older) (by decide) (Or.inl rfl)
  | some parsed =>
      obtain ⟨count, rest⟩ := parsed
      simpa only [BitStringField.resultTape, hp] using counted_result [] count 0 rest older

theorem clock_result (input : BitString) (older : List Symbol) :
    Shape (ClockField.resultTape input older) := by
  cases hp : PrefixCode.parseNat input with
  | none => simpa only [ClockField.resultTape, hp] using state_reject input older
  | some parsed =>
      obtain ⟨clock, rest⟩ := parsed
      simpa only [ClockField.resultTape, hp, BitStringField.inputTape] using
        marked_input rest (StateBound.sourceFrame clock older)

theorem tail_reject (input : BitString) (older : List Symbol) (hbad : InstanceTail.parse input = none) :
    Shape (InstanceTail.resultTape input older) := by
  cases hb : PrefixCode.bits.parse input with
  | none => simpa only [InstanceTail.resultTape, hb] using bits_result input older
  | some parsed =>
      obtain ⟨bits, rest⟩ := parsed
      have hc := clock_result rest (BitStringField.nextFrame bits older)
      cases hp : PrefixCode.parseNat rest with
      | none => simpa only [InstanceTail.resultTape, hb, hp] using hc
      | some parsed =>
          obtain ⟨clock, suffix⟩ := parsed
          cases suffix with
          | nil => simp [InstanceTail.parse, hb, hp] at hbad
          | cons b suffix => simpa only [InstanceTail.resultTape, hb, hp] using hc

/-- All malformed raw words, including descriptions with no first terminator. -/
theorem instance_reject (raw : BitString) (older : List Symbol) (hbad : InstanceSyntax.parse raw = none) :
    Shape (InstanceSyntax.resultTape raw older) := by
  cases hp : UniversalBoundedNP.parseMachine raw with
  | none => simpa only [InstanceSyntax.resultTape, hp] using description_result raw older
  | some parsed =>
      obtain ⟨M, rest⟩ := parsed
      have ht : InstanceTail.parse rest = none := by
        cases he : InstanceTail.parse rest with
        | none => rfl
        | some parsed => obtain ⟨bits, clock⟩ := parsed; simp [InstanceSyntax.parse, hp, he] at hbad
      simpa only [InstanceSyntax.resultTape, hp] using tail_reject rest (InstanceSyntax.descriptionFrame raw older) ht

theorem result_span (raw : BitString) :
    tapeSpan (InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)) ≤
      InstanceSyntax.timePolynomial.eval raw.length + raw.length + 1 := by
  obtain ⟨k, hk, ht⟩ := InstanceSyntax.polynomial_run raw
  have hs := steps_span InstanceSyntax.machine (initConfig InstanceSyntax.machine raw) k
  rw [ht] at hs
  have hi : tapeSpan (initConfig InstanceSyntax.machine raw).tape ≤ raw.length + 1 := by
    cases raw <;> simp [initConfig, initTape, tapeSpan] <;> omega
  change tapeSpan (InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)) ≤ _ at hs
  omega

def polynomial : Polynomial := Polynomial.add (Polynomial.scalarMul 2 InstanceSyntax.timePolynomial) [3, 2]

private theorem affine_eval (p : Polynomial) (size : Nat) :
    (Polynomial.add (Polynomial.scalarMul 2 p) [3, 2]).eval size = 2 * (p.eval size + size) + 3 := by
  rw [Polynomial.eval_add, Polynomial.eval_scalarMul]
  simp only [Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.mul_add]
  omega

theorem polynomial_eval (size : Nat) :
    polynomial.eval size = 2 * (InstanceSyntax.timePolynomial.eval size + size) + 3 :=
  affine_eval InstanceSyntax.timePolynomial size

/-- Every malformed raw input has its cursor and entire right suffix erased
by this one fixed machine, preserving the original left zipper exactly. -/
theorem run (raw : BitString) (hbad : InstanceSyntax.parse raw = none) :
    let t := InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)
    ∃ k, k ≤ polynomial.eval raw.length ∧
      steps ParserRightErase.machine ⟨.running ParserRightErase.machine.start, t⟩ k =
        ⟨.halted .accept, ParserRightErase.output t⟩ := by
  obtain ⟨k, hk, ht⟩ := ParserRightErase.run (instance_reject raw (InputStateBound.sourceFrame raw) hbad)
  have hs := result_span raw
  refine ⟨k, ?_, ht⟩
  rw [polynomial_eval]
  unfold tapeSpan at hs
  omega

end PNP.Complexity.InstanceRejectRight
