import PNP.TM.UnaryLookup

/-!
# Lookup beside protected workspace

The same six-state lookup machine runs between a left anchor and a terminating
blank. Arbitrary workspace may lie outside either boundary, including other
markers. Successful and rejecting executions preserve those workspace lists.
The runtime bound depends only on the active index/table region.

`leftFrame` has the tape zipper's reversed orientation. The theorems require
the explicit blank after the isolated table; binary fields immediately after
the table are not a valid substitute for this boundary.
-/

namespace PNP.TM.UnaryLookup

open SegmentScan PNP.Strings

def framedLayout (leftFrame rightFrame : List Symbol) (used index gap : Nat)
    (values : List Nat) : Tape :=
  layout used index gap (fields values ++ .blank :: rightFrame) leftFrame

/-- At return, both specified workspace lists still occur behind their
    respective boundaries. The active region may have been erased. -/
def KeepsFrames (leftFrame rightFrame : List Symbol) (tape : Tape) : Prop :=
  ∃ before after, tape.left = before ++ .mark :: leftFrame ∧
    tape.head :: tape.right = after ++ .blank :: rightFrame

theorem selected_keepsFrames (used gap : Nat) (active leftFrame rightFrame : List Symbol) :
    KeepsFrames leftFrame rightFrame
      (selectedTape used gap (active ++ .blank :: rightFrame) leftFrame) := by
  refine ⟨.mark :: (List.replicate gap .blank ++ .blank :: List.replicate used .zero), active, ?_, ?_⟩
  · cases active <;> simp [selectedTape, fromRight, List.append_assoc]
  · cases active <;> rfl

theorem missing_keepsFrames (used remaining gap : Nat) (leftFrame rightFrame : List Symbol) :
    KeepsFrames leftFrame rightFrame
      (missingTape used remaining gap (.blank :: rightFrame) leftFrame) := by
  refine ⟨.blank :: ((List.replicate remaining Symbol.one ++ Symbol.blank ::
      List.replicate gap Symbol.blank).reverse ++ List.replicate (used + 1) .zero), [], ?_, rfl⟩
  simp [missingTape, fromRight, List.append_assoc]

theorem framed_run (leftFrame rightFrame : List Symbol) (used index gap : Nat)
    (values : List Nat) (budget : Nat)
    (hb : 2 * (used + index + gap + (fields values).length + 4) ≤ budget) :
    ∃ k tape, k ≤ (index + 1) * budget ∧
      steps machine ⟨.running machine.start, framedLayout leftFrame rightFrame used index gap values⟩ k =
        ⟨.halted (if values[index]?.isSome then .accept else .reject), tape⟩ ∧
      KeepsFrames leftFrame rightFrame tape := by
  induction index generalizing used gap values with
  | zero =>
      cases values with
      | nil =>
          refine ⟨used + gap + 3, _, ?_, locate_missing used gap (.blank :: rightFrame) rfl leftFrame,
            selected_keepsFrames used gap [] leftFrame rightFrame⟩
          simp [fields] at hb ⊢
          omega
      | cons value rest =>
          refine ⟨used + gap + 3, _, ?_, ?_,
            selected_keepsFrames used gap (field value ++ fields rest) leftFrame rightFrame⟩
          · simp only [Nat.zero_add, Nat.one_mul]
            omega
          · simpa [framedLayout, List.append_assoc] using
              locate_field used gap value (fields rest ++ .blank :: rightFrame) leftFrame
  | succ index ih =>
      cases values with
      | nil =>
          refine ⟨used + index + gap + 4, _, ?_,
            skip_missing used index gap (.blank :: rightFrame) rfl leftFrame,
            missing_keepsFrames used index gap leftFrame rightFrame⟩
          have hfirst : used + index + gap + 4 ≤ budget := by simp [fields] at hb; omega
          have hm := Nat.mul_le_mul_right budget (show 1 ≤ index + 1 + 1 by omega)
          simp only [Nat.one_mul] at hm
          omega
      | cons value rest =>
          have hsize : 2 * (used + 1 + index + (gap + value + 1) + (fields rest).length + 4) ≤ budget := by
            simp only [fields_cons, List.length_append, field_length] at hb
            omega
          obtain ⟨k, tape, hk, ht, hf⟩ := ih (used + 1) (gap + value + 1) rest hsize
          refine ⟨2 * (used + index + gap + value + 4) + k, tape, ?_, ?_, hf⟩
          · have hstep : 2 * (used + index + gap + value + 4) ≤ budget := by omega
            rw [Nat.add_mul, Nat.one_mul]
            omega
          · simp only [framedLayout, fields_cons, List.append_assoc]
            rw [show machine.start = (0 : Fin 6) from rfl, steps_add,
              skip_field used index gap value (fields rest ++ .blank :: rightFrame) leftFrame]
            exact ht

theorem framed_quadratic (leftFrame rightFrame : List Symbol) (index : Nat) (values : List Nat) :
    ∃ k tape, k ≤ 2 * (index + (fields values).length + 4) * (index + (fields values).length + 4) ∧
      steps machine ⟨.running machine.start, framedLayout leftFrame rightFrame 0 index 0 values⟩ k =
        ⟨.halted (if values[index]?.isSome then .accept else .reject), tape⟩ ∧
      KeepsFrames leftFrame rightFrame tape := by
  obtain ⟨k, tape, hk, ht, hf⟩ := framed_run leftFrame rightFrame 0 index 0 values
    (2 * (index + (fields values).length + 4)) (by simp)
  refine ⟨k, tape, Nat.le_trans hk ?_, ht, hf⟩
  rw [Nat.mul_comm (index + 1)]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Binary data after the selected field may contain later list headers.
    The specification reader returns only the first unary field. -/
theorem readField_binary_suffix (used gap value : Nat) (suffix : BitString)
    (leftFrame rightFrame : List Symbol) :
    readField (selectedTape used gap
      (field value ++ suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame) = some value := by
  have hhead : (selectedTape used gap
      (field value ++ suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame).head ::
      (selectedTape used gap
        (field value ++ suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame).right =
        field value ++ suffix.map bitToSymbol ++ .blank :: rightFrame := by
    cases value <;> rfl
  unfold readField
  rw [hhead, ← field_bits, ← List.map_append, readBits_map_blank]
  change (PrefixCode.parseNat (PrefixCode.encodeNat value ++ suffix)).bind
    (fun p => some p.1) = some value
  rw [PrefixCode.parseNat_encodeNat]
  rfl

theorem readField_framed (used gap value : Nat) (rest : List Nat) (leftFrame rightFrame : List Symbol) :
    readField (selectedTape used gap (field value ++ fields rest ++ .blank :: rightFrame) leftFrame) =
      some value := by
  have hhead : (selectedTape used gap (field value ++ fields rest ++ .blank :: rightFrame) leftFrame).head ::
      (selectedTape used gap (field value ++ fields rest ++ .blank :: rightFrame) leftFrame).right =
        fields (value :: rest) ++ .blank :: rightFrame := by
    cases value <;> rfl
  unfold readField
  rw [hhead, ← fields_bits, readBits_map_blank]
  change (PrefixCode.parseNat (PrefixCode.encodeNat value ++ PrefixCode.encodeItems PrefixCode.nat rest)).bind
    (fun p => some p.1) = some value
  rw [PrefixCode.parseNat_encodeNat]
  rfl

theorem framed_select (leftFrame rightFrame : List Symbol) {values : List Nat} {index value : Nat}
    (h : values[index]? = some value) :
    ∃ k tape, k ≤ 2 * (index + (fields values).length + 4) * (index + (fields values).length + 4) ∧
      steps machine ⟨.running machine.start, framedLayout leftFrame rightFrame 0 index 0 values⟩ k =
        ⟨.halted .accept, tape⟩ ∧ readField tape = some value ∧ KeepsFrames leftFrame rightFrame tape := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at_index h
  refine ⟨selectTime 0 0 pre,
    selectedTape pre.length (fields pre).length (field value ++ fields post ++ .blank :: rightFrame) leftFrame,
    ?_, ?_, readField_framed pre.length (fields pre).length value post leftFrame rightFrame,
    selected_keepsFrames pre.length (fields pre).length (field value ++ fields post) leftFrame rightFrame⟩
  · have ht := selectTime_bound 0 0 pre
    have hlen : (fields pre).length ≤ (fields (pre ++ value :: post)).length := by simp
    have hs : pre.length + (fields pre).length + 4 ≤
        pre.length + (fields (pre ++ value :: post)).length + 4 := by omega
    exact Nat.le_trans (by simpa using ht) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) (by omega))
  · simpa [framedLayout, List.append_assoc] using
      select_suffix 0 0 pre value (fields post ++ .blank :: rightFrame) leftFrame

end PNP.TM.UnaryLookup
