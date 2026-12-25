import PNP.Complexity.InstanceStart
import PNP.TM.MasterRoute

/-! The route to the binary master is supplied by the actual successful
initializer. No distance, row-frame list, or scratch allocation is an input
to the finite navigation machines. `Layout` records their proved invariant. -/

namespace PNP.Complexity.InstanceNavigation

open PNP.Strings PNP.TM UniversalBoundedNP

private theorem rows_shape (n used gap : Nat) (rows : List (Row n))
    (word : List Symbol) (hw : FrameRoutes.Safe word) :
    ∃ gap' word', FrameRoutes.Safe word' ∧ ∀ suffix older,
      (TransitionRows.parsedTape n used gap rows suffix word older).left.tail =
        MasterRoute.description (12 * (n + 2)) gap' (used + rows.length) word' older := by
  induction rows generalizing used gap word with
  | nil =>
    refine ⟨gap, word, hw, ?_⟩
    intro suffix older
    cases suffix <;> simp [TransitionRows.parsedTape, TransitionRowCounter.layout,
      GapValidatedList.resumeTape, SegmentScan.fromRight, TransitionRowNavigation.protectedFrame,
      MasterRoute.description, MasterRoute.middle, List.append_assoc]
  | cons row rows ih =>
    obtain ⟨gap', word', hs, ht⟩ := ih (used + 1) (TransitionRows.nextGap n gap row)
      (TransitionRows.nextWord n gap row word) (TransitionRows.nextWord_safe n gap row hw)
    refine ⟨gap', word', hs, ?_⟩
    intro suffix older
    simpa [TransitionRows.parsedTape, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht suffix older

structure Layout (encoded : BitString) where
  bound : Nat
  gap : Nat
  used : Nat
  word : List Symbol
  bound_five : 5 ≤ bound
  safe : FrameRoutes.Safe word
  shape : ∀ older, InstanceSyntax.descriptionFrame encoded older =
    MasterRoute.description bound gap used word older
  size : bound + gap + used + word.length + encoded.length ≤
    64 * (encoded.length + 5) * (encoded.length + 5)

theorem layout_exists (encoded suffix : BitString) (M : Σ n, EffNTM n)
    (hp : parseMachine encoded = some (M, suffix)) : Nonempty (Layout encoded) := by
  obtain ⟨n, start, rest, table, body, rows, hn, hs, hstart, hc, hr⟩ :=
    MachineDescriptionCheck.parse_headers encoded suffix M hp
  obtain ⟨gap, word, hw, hf⟩ := rows_shape n 0 (start + n + 2) rows [] FrameRoutes.safe_nil
  have hshape (older : List Symbol) : InstanceSyntax.descriptionFrame encoded older =
      MasterRoute.description (12 * (n + 2)) gap rows.length word older := by
    rw [InstanceSyntax.descriptionFrame,
      MachineDescriptionCheck.result_after_headers n start encoded rest table body older hn hs hstart hc,
      TransitionRows.result_success n 0 n (start + n + 2) body suffix rows [] older hr, hf]
    simp only [Nat.zero_add]
  refine ⟨⟨12 * (n + 2), gap, rows.length, word, by omega, hw, hshape, ?_⟩⟩
  have hspan := MachineDescriptionCheck.raw_result_span encoded suffix M hp
  have hframe : (InstanceSyntax.descriptionFrame encoded (InputStateBound.sourceFrame encoded)).length ≤
      tapeSpan (MachineDescriptionCheck.resultTape encoded (InputStateBound.sourceFrame encoded)) := by
    unfold InstanceSyntax.descriptionFrame tapeSpan
    simp only [List.length_tail]
    omega
  rw [hshape] at hframe
  simp only [MasterRoute.description, MasterRoute.middle, OuterCounter.frame,
    InputStateBound.sourceFrame, TripleMark.delimiter, List.length_append, List.length_cons,
    List.length_replicate, List.length_reverse, List.length_map, List.length_nil] at hframe
  change tapeSpan (MachineDescriptionCheck.resultTape encoded
    ((encoded.map bitToSymbol).reverse ++ [.mark])) ≤ _ at hspan
  omega

theorem parsed_layout (encoded bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), [])) :
    Nonempty (Layout encoded) := by
  obtain ⟨⟨M', rest⟩, hm, ht⟩ := Option.bind_eq_some_iff.mp
    ((InstanceSyntax.parse_spec encoded (⟨n, M⟩, bits, clock)).mpr hp)
  exact layout_exists encoded rest M' hm

def registerTape (encoded bits : BitString) (spare index clock : Nat)
    (state data : List Symbol) : Tape :=
  PositionRegister.layout spare index (SavedWindow.frame bits clock
    (InstanceSyntax.descriptionFrame encoded ((encoded.map bitToSymbol).reverse ++ .mark :: state))) data

theorem Layout.input_eq (L : Layout encoded) (bits : BitString) (spare index clock : Nat)
    (state data : List Symbol) :
    MasterRoute.inputTape spare index clock L.bound L.gap L.used bits encoded L.word state data =
      registerTape encoded bits spare index clock state data := by
  rw [MasterRoute.input_layout, registerTape, L.shape]

theorem initial_tape (encoded bits : BitString) (clock start : Nat) :
    RegisteredWindow.outputTape bits clock
      (InstanceSyntax.descriptionFrame encoded (StartBackup.sourceFrame encoded start)) =
      registerTape encoded bits clock (clock + 1) clock
        (RetainedStart.stateFrame start) (RegisteredWindow.windowData bits clock) := rfl

theorem Layout.route_bound (L : Layout encoded) (bits : BitString) (spare index clock : Nat)
    (hc : spare + index ≤ 2 * encoded.length + 1) (hl : clock + bits.length ≤ encoded.length) :
    (MasterRoute.path spare index clock bits).length + L.gap + L.bound + L.word.length + encoded.length + L.used + 20 ≤
      70 * (encoded.length + 5) * (encoded.length + 5) := by
  have hs := L.size
  rw [MasterRoute.path_length]
  have hq := Nat.mul_le_mul_left (encoded.length + 5) (show 1 ≤ encoded.length + 5 by omega)
  simp only [Nat.mul_one, Nat.mul_assoc] at hq hs ⊢
  omega

theorem Layout.visit_run (L : Layout encoded) (bits : BitString) (spare index clock : Nat)
    (state data : List Symbol) (hc : spare + index ≤ 2 * encoded.length + 1)
    (hl : clock + bits.length ≤ encoded.length) :
    ∃ k, k ≤ 70 * (encoded.length + 5) * (encoded.length + 5) ∧
      steps MasterRoute.visit ⟨.running MasterRoute.visit.start,
        registerTape encoded bits spare index clock state data⟩ k =
        ⟨.halted .accept, MasterRoute.masterTape spare index clock L.bound L.gap L.used bits encoded L.word state data⟩ := by
  obtain ⟨k, hk, ht⟩ := MasterRoute.visit_run spare index clock L.bound L.gap L.used bits encoded
    L.word state data L.bound_five L.safe
  exact ⟨k, Nat.le_trans hk (L.route_bound bits spare index clock hc hl), by rw [L.input_eq] at ht; exact ht⟩

/-- The state argument is independent of the preceding visit. The return
    proof therefore allows a newly decoded state of any length. -/
theorem Layout.return_run (L : Layout encoded) (bits : BitString) (spare index clock : Nat)
    (state data : List Symbol) (hc : spare + index ≤ 2 * encoded.length + 1)
    (hl : clock + bits.length ≤ encoded.length) :
    ∃ k, k ≤ 70 * (encoded.length + 5) * (encoded.length + 5) ∧
      steps MasterRoute.returnMachine ⟨.running MasterRoute.returnMachine.start,
        MasterRoute.masterTape spare index clock L.bound L.gap L.used bits encoded L.word state data⟩ k =
        ⟨.halted .accept, registerTape encoded bits spare index clock state data⟩ := by
  obtain ⟨k, hk, ht⟩ := MasterRoute.return_run spare index clock L.bound L.gap L.used bits encoded
    L.word state data L.bound_five L.safe
  have hb := L.route_bound bits spare index clock hc hl
  exact ⟨k, by omega, by rw [L.input_eq] at ht; exact ht⟩

theorem parsed_length (encoded bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), [])) :
    clock + bits.length ≤ encoded.length := by
  have hs := instanceCode.parsed_length hp
  rw [instance_encode_length] at hs
  simp only [List.length_nil] at hs
  omega

def machine : TM 1046 := seq InstanceStart.machine MasterRoute.visit

/-- Raw canonical initialization followed by an actual visit to the master.
    The temporary return address is already installed on the output tape. -/
theorem parsed_visit (encoded bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ (L : Layout encoded) (k : Nat), k ≤ 154000 * (encoded.length + 5) * (encoded.length + 5) * (encoded.length + 5) ∧
      steps machine (initConfig machine encoded) k =
        ⟨.halted .accept, MasterRoute.masterTape clock (clock + 1) clock L.bound L.gap L.used
          bits encoded L.word (RetainedStart.stateFrame M.start.val) (RegisteredWindow.windowData bits clock)⟩ := by
  obtain ⟨L⟩ := parsed_layout encoded bits clock M hp
  obtain ⟨i, hi, h0⟩ := InstanceStart.parsed_run encoded bits clock M hp
  rw [initial_tape] at h0
  obtain ⟨j, hj, h1⟩ := L.visit_run bits clock (clock + 1) clock
    (RetainedStart.stateFrame M.start.val) (RegisteredWindow.windowData bits clock) (by have hl := parsed_length encoded bits clock M hp; omega)
    (parsed_length encoded bits clock M hp)
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs InstanceStart.machine MasterRoute.visit _ _ _ i j .accept h0 h1
  refine ⟨L, k, ?_, ?_⟩
  · rw [InstanceStart.timePolynomial_eval] at hi
    have hs := Nat.mul_le_mul_left ((encoded.length + 5) * (encoded.length + 5))
      (show 1 ≤ encoded.length + 5 by omega)
    simp only [Nat.mul_one, Nat.mul_assoc] at hs hi hj ⊢
    omega
  · exact ht

def roundTripMachine : TM 1065 := seq InstanceStart.machine MasterRoute.machine

/-- A complete raw initialization and master visit returns the exact
    initialized tape, including all parser frames and replay registers. -/
theorem parsed_round_trip (encoded bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ k, k ≤ 154000 * (encoded.length + 5) * (encoded.length + 5) * (encoded.length + 5) ∧
      steps roundTripMachine (initConfig roundTripMachine encoded) k =
        ⟨.halted .accept, RegisteredWindow.outputTape bits clock
          (InstanceSyntax.descriptionFrame encoded (StartBackup.sourceFrame encoded M.start.val))⟩ := by
  obtain ⟨L⟩ := parsed_layout encoded bits clock M hp
  obtain ⟨i, hi, h0⟩ := InstanceStart.parsed_run encoded bits clock M hp
  rw [initial_tape] at h0 ⊢
  obtain ⟨j, hj, h1⟩ := MasterRoute.round_trip clock (clock + 1) clock L.bound L.gap L.used bits encoded
    L.word (RetainedStart.stateFrame M.start.val) (RegisteredWindow.windowData bits clock) L.bound_five L.safe
  rw [L.input_eq] at h1
  have hb := L.route_bound bits clock (clock + 1) clock (by have hl := parsed_length encoded bits clock M hp; omega) (parsed_length encoded bits clock M hp)
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs InstanceStart.machine MasterRoute.machine _ _ _ i j .accept h0 h1
  refine ⟨k, ?_, ht⟩
  rw [InstanceStart.timePolynomial_eval] at hi
  have hs := Nat.mul_le_mul_left ((encoded.length + 5) * (encoded.length + 5))
    (show 1 ≤ encoded.length + 5 by omega)
  simp only [Nat.mul_one, Nat.mul_assoc] at hs hi hb ⊢
  omega

end PNP.Complexity.InstanceNavigation
