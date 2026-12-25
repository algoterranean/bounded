import PNP.TM.PositionRegister

/-!
# Write and move on a simulated tape with an external position register

The 73-state machine combines the counted cell writer with a register update.
Its write function and direction are fixed in finite control. The represented
tape theorem proves agreement with the actual `Tape.write` and `applyMove`
operations. It does not decode a transition or store its next control state.
-/

namespace PNP.TM.IndexedTapeStep

open SegmentScan

def machine (f : Symbol → Symbol) (d : Direction) : TM 73 :=
  seq (CountedAccess.editReturnMachine f) (PositionRegister.machine d)

def time (index : Nat) : Nat := CountedAccess.editTime index + 2 * index + 5

/-- A register-boundary failure follows the write, so the target remains
    updated on that rejecting exit. The register itself is restored. -/
theorem run (f : Symbol → Symbol) (d : Direction) (spare : Nat)
    (word : List Symbol) (s : Symbol) (older after : List Symbol) :
    ∃ k, k ≤ time word.length ∧
      steps (machine f d) ⟨.running (machine f d).start,
        PositionRegister.layout spare word.length older (word ++ s :: after)⟩ k =
        ⟨.halted (PositionRegister.outcome d spare word.length),
          PositionRegister.resultTape d spare word.length older (word ++ f s :: after)⟩ := by
  obtain ⟨i, hi, ht⟩ := CountedAccess.edit_return f word s (PositionRegister.frame spare older) after
  obtain ⟨j, hj, hu⟩ := PositionRegister.run d spare word.length older (word ++ f s :: after)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs (CountedAccess.editReturnMachine f) (PositionRegister.machine d)
    _ _ _ i j (PositionRegister.outcome d spare word.length) ht hu
  exact ⟨k, by unfold time; omega, hv⟩

theorem time_eq (index : Nat) : time index = 10 * index * index + 24 * index + 17 := by
  rw [time, CountedAccess.editTime_eq]
  omega

theorem time_mono {i j : Nat} (h : i ≤ j) : time i ≤ time j := by
  have hs := Nat.mul_le_mul h h
  rw [time_eq, time_eq]
  simp only [Nat.mul_assoc]
  omega

/-- `before` is in nearest-first zipper order, just like `Tape.left`.
    Only the interior prefix is encoded after the register's anchor. -/
def encode (spare : Nat) (before : List Symbol) (s : Symbol) (after older : List Symbol) : Tape :=
  PositionRegister.layout spare before.length older (before.reverse ++ s :: after)

def view (before : List Symbol) (s : Symbol) (after semanticOlder : List Symbol) : Tape :=
  fromRight (before ++ .mark :: semanticOlder) (s :: after)

def Fits : Direction → Nat → List Symbol → List Symbol → Prop
  | .left, _, before, _ => before ≠ []
  | .right, spare, _, after => 0 < spare ∧ after ≠ []
  | .stay, _, _, _ => True

theorem right_run (f : Symbol → Symbol) (spare : Nat) (before : List Symbol)
    (s a : Symbol) (after older : List Symbol) :
    ∃ k, k ≤ time before.length ∧
      steps (machine f .right) ⟨.running (machine f .right).start,
        encode (spare + 1) before s (a :: after) older⟩ k =
        ⟨.halted .accept, encode spare (f s :: before) a after older⟩ := by
  obtain ⟨k, hk, ht⟩ := run f .right (spare + 1) before.reverse s older (a :: after)
  refine ⟨k, by simpa only [List.length_reverse] using hk, ?_⟩
  simpa only [PositionRegister.outcome, PositionRegister.resultTape, PositionRegister.update,
    Option.isSome_some, ↓reduceIte, List.length_reverse, List.reverse_reverse,
    encode, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using ht

theorem left_run (f : Symbol → Symbol) (spare : Nat) (before : List Symbol)
    (s a : Symbol) (after older : List Symbol) :
    ∃ k, k ≤ time (before.length + 1) ∧
      steps (machine f .left) ⟨.running (machine f .left).start,
        encode spare (a :: before) s after older⟩ k =
        ⟨.halted .accept, encode (spare + 1) before a (f s :: after) older⟩ := by
  obtain ⟨k, hk, ht⟩ := run f .left spare (a :: before).reverse s older after
  simp only [List.length_reverse, List.length_cons] at hk ht
  refine ⟨k, hk, ?_⟩
  simpa only [PositionRegister.outcome, PositionRegister.resultTape, PositionRegister.update,
    Option.isSome_some, ↓reduceIte, encode, List.length_cons, List.reverse_cons,
    List.append_assoc, List.singleton_append] using ht

theorem stay_run (f : Symbol → Symbol) (spare : Nat) (before : List Symbol)
    (s : Symbol) (after older : List Symbol) :
    ∃ k, k ≤ time before.length ∧
      steps (machine f .stay) ⟨.running (machine f .stay).start,
        encode spare before s after older⟩ k =
        ⟨.halted .accept, encode spare before (f s) after older⟩ := by
  obtain ⟨k, hk, ht⟩ := run f .stay spare before.reverse s older after
  exact ⟨k, by simpa only [List.length_reverse] using hk, by
    simpa only [PositionRegister.outcome, PositionRegister.resultTape, PositionRegister.update,
      Option.isSome_some, ↓reduceIte, List.length_reverse, List.reverse_reverse, encode] using ht⟩

/-- The represented tape executes an actual write/move, with an accepting
    bounded TM run and the same total register capacity. The older semantic
    frame and the physical control workspace may be different. -/
theorem run_represented (f : Symbol → Symbol) (d : Direction) (spare : Nat)
    (before : List Symbol) (s : Symbol) (after older semanticOlder : List Symbol)
    (hf : Fits d spare before after) :
    ∃ k spare' before' s' after', k ≤ time before.length ∧
      spare' + before'.length = spare + before.length ∧
      view before' s' after' semanticOlder = applyMove ((view before s after semanticOlder).write (f s)) d ∧
      steps (machine f d) ⟨.running (machine f d).start, encode spare before s after older⟩ k =
        ⟨.halted .accept, encode spare' before' s' after' older⟩ := by
  cases d with
  | left =>
    cases before with
    | nil => exact False.elim (hf rfl)
    | cons a before =>
      obtain ⟨k, hk, ht⟩ := left_run f spare before s a after older
      exact ⟨k, spare + 1, before, a, f s :: after, hk, by simp; omega, rfl, ht⟩
  | right =>
    obtain ⟨hs, ha⟩ := hf
    cases spare with
    | zero => omega
    | succ spare =>
      cases after with
      | nil => exact False.elim (ha rfl)
      | cons a after =>
        obtain ⟨k, hk, ht⟩ := right_run f spare before s a after older
        exact ⟨k, spare, f s :: before, a, after, hk, by simp; omega, rfl, ht⟩
  | stay =>
    obtain ⟨k, hk, ht⟩ := stay_run f spare before s after older
    exact ⟨k, spare, before, f s, after, hk, rfl, rfl, ht⟩

theorem result_span (f : Symbol → Symbol) (d : Direction) (spare : Nat)
    (word : List Symbol) (s : Symbol) (older after : List Symbol) :
    tapeSpan (PositionRegister.resultTape d spare word.length older (word ++ f s :: after)) =
      tapeSpan (PositionRegister.layout spare word.length older (word ++ s :: after)) := by
  rw [PositionRegister.result_span]
  simp only [PositionRegister.layout_span, List.length_append, List.length_cons]

end PNP.TM.IndexedTapeStep
