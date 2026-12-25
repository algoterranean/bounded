import PNP.TM.ClockWindow
import PNP.Complexity.StreamingCertificates

/-!
# Bounded replay inside an allocated tape window

The same choice sequence has the same control states and observed symbols
on the finite padded tape as on the standard initially blank tape. Both
outer frames remain intact. These statements allow all four write symbols,
all movement directions, invalid indices, and already halted configurations.

The final theorem connects the actual window constructor's output to the
streaming interpreter. It does not implement that interpreter on a TM or
transport the parser's output into the constructor's prepared input layout.
-/

namespace PNP.Complexity

open PNP.TM PNP.Strings

namespace EffNTM

theorem choiceStep_agreeWithin (M : EffNTM n) (i : Nat) {a b : Config n} {r : Nat}
    (hs : a.state = b.state) (ht : Tape.AgreeWithin (r + 1) a.tape b.tape) :
    (M.choiceStep a i).state = (M.choiceStep b i).state ∧
      Tape.AgreeWithin r (M.choiceStep a i).tape (M.choiceStep b i).tape := by
  obtain ⟨sa, ta⟩ := a
  obtain ⟨sb, tb⟩ := b
  simp only at hs ht
  subst sb
  cases sa with
  | halted _ => exact ⟨rfl, ht.mono (by omega)⟩
  | running q =>
    have hr : ta.read = tb.read := ht.1
    simp only [choiceStep, hr]
    cases (M.choices q tb.read)[i]? with
    | none => exact ⟨rfl, ht.mono (by omega)⟩
    | some tr => exact ⟨rfl, applyMove_agreeWithin (ht.write _) _⟩

theorem runChoices_agreeWithin (M : EffNTM n) (cs : ChoiceSeq) {a b : Config n} (r : Nat)
    (hs : a.state = b.state) (ht : Tape.AgreeWithin (r + cs.length) a.tape b.tape) :
    (M.runChoices a cs).state = (M.runChoices b cs).state ∧
      Tape.AgreeWithin r (M.runChoices a cs).tape (M.runChoices b cs).tape := by
  induction cs generalizing a b with
  | nil => exact ⟨hs, ht⟩
  | cons i cs ih =>
    have hh := choiceStep_agreeWithin M i hs (r := r + cs.length)
      (by simpa only [List.length_cons, Nat.add_assoc] using ht)
    exact ih hh.1 hh.2

theorem choiceStep_keepsEnds (M : EffNTM n) (i : Nat) {c : Config n}
    {older later : List Symbol} {r : Nat}
    (h : Tape.KeepsEnds (r + 1) older later c.tape) :
    Tape.KeepsEnds r older later (M.choiceStep c i).tape := by
  cases hs : c.state with
  | halted _ => simpa only [choiceStep, hs] using h.mono (show r ≤ r + 1 by omega)
  | running q =>
    simp only [choiceStep, hs]
    cases (M.choices q c.tape.read)[i]? with
    | none => exact h.mono (by omega)
    | some tr => exact applyMove_keepsEnds (h.write _) _

theorem runChoices_keepsEnds (M : EffNTM n) (cs : ChoiceSeq) {c : Config n}
    (older later : List Symbol) (r : Nat)
    (h : Tape.KeepsEnds (r + cs.length) older later c.tape) :
    Tape.KeepsEnds r older later (M.runChoices c cs).tape := by
  induction cs generalizing c with
  | nil => exact h
  | cons i cs ih =>
    exact ih (choiceStep_keepsEnds M i (r := r + cs.length)
      (by simpa only [List.length_cons, Nat.add_assoc] using h))

end EffNTM

namespace UniversalBoundedNP

/-- Apply this theorem to every prefix to obtain isolation throughout a
    bounded replay, not only at its accepting endpoint. -/
theorem window_replay (M : EffNTM n) (input : BitString) (clock : Nat)
    (older later : List Symbol) (cs : ChoiceSeq) (hc : cs.length ≤ clock) :
    let simulated := M.runChoices ⟨.running M.start, TapeWindow.tape input clock older later⟩ cs
    let standard := M.runChoices (M.initConfig input) cs
    simulated.state = standard.state ∧
      Tape.AgreeWithin (clock - cs.length) simulated.tape standard.tape ∧
      Tape.KeepsEnds (clock - cs.length) (.mark :: older) (.mark :: later) simulated.tape := by
  have htime : clock - cs.length + cs.length = clock := by omega
  have ha := M.runChoices_agreeWithin cs
    (a := ⟨.running M.start, TapeWindow.tape input clock older later⟩) (b := M.initConfig input)
    (clock - cs.length) rfl
    (by rw [htime]; exact TapeWindow.agrees_initial input clock older later)
  have hp := M.runChoices_keepsEnds cs
    (c := ⟨.running M.start, TapeWindow.tape input clock older later⟩)
    (.mark :: older) (.mark :: later) (clock - cs.length)
    (by rw [htime]; exact TapeWindow.keepsEnds input clock older later)
  exact ⟨ha.1, ha.2, hp⟩

/-- Full certificate behavior agrees, including an excessive number of
    terminated choices and an unfinished final unary block. -/
theorem window_verifyStream (M : EffNTM n) (input : BitString) (clock : Nat)
    (older later : List Symbol) (certificate : BitString) :
    (replayStream M ⟨.running M.start, TapeWindow.tape input clock older later⟩
      clock 0 certificate).accepts = verifyStream M input clock certificate := by
  unfold verifyStream ReplayResult.accepts
  rw [replayStream_final, replayStream_final]
  by_cases hc : (decodeAux certificate 0).length ≤ clock
  · simp only [if_pos hc]
    exact congrArg MachineState.isAccept (window_replay M input clock older later _ hc).1
  · simp only [if_neg hc]

/-- Use the exact tape returned by a real finite-state allocation run.
    Installing `M.start` here is part of the semantic interface; a universal
    replay controller must still represent that state on tape. -/
theorem constructed_window_verifyStream (M : EffNTM n) (input : BitString) (clock : Nat)
    (older : List Symbol) (certificate : BitString) :
    (replayStream M ⟨.running M.start,
      (steps ClockWindow.machine ⟨.running ClockWindow.machine.start, ClockWindow.inputTape input clock older⟩
        (ClockWindow.time clock input.length)).tape⟩ clock 0 certificate).accepts =
      verifyStream M input clock certificate := by
  rw [ClockWindow.run_exact]
  exact window_verifyStream M input clock older [] certificate

/-- The prepared construction's bound is uniform in the original encoded
    instance length. The missing parser-to-layout transport has no cost
    included here. -/
theorem parsed_window_time {encoded input : BitString} {M : EffNTM n} {clock : Nat}
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, input, clock), [])) :
    ClockWindow.time clock input.length ≤ 16 * (encoded.length + 2) ^ 2 := by
  have hs := instanceCode.parsed_length hp
  rw [instance_encode_length] at hs
  simp only [List.length_nil] at hs
  have hb : clock + input.length + 2 ≤ encoded.length + 2 := by omega
  exact Nat.le_trans (ClockWindow.time_quadratic clock input.length)
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hb 2))

theorem parsed_window_span {encoded input : BitString} {M : EffNTM n} {clock : Nat}
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, input, clock), [])) (older : List Symbol) :
    tapeSpan (TapeWindow.tape input clock older []) ≤ 2 * encoded.length + older.length + 4 := by
  have hs := instanceCode.parsed_length hp
  rw [instance_encode_length] at hs
  simp only [List.length_nil] at hs
  rw [ClockWindow.output_span]
  omega

end UniversalBoundedNP
end PNP.Complexity
