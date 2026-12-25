import PNP.TM.Execution

/-!
# Dynamics respect `TapeEquiv`

`TapeEquiv` (defined in `Tape.lean`) identifies tapes that differ only by
trailing blanks (they represent the same two-way-infinite tape). This file
proves that the TM dynamics (`step`, `steps`) and acceptance are invariant
under `TapeEquiv`: a machine started on equivalent tapes passes through the
same states and equivalent tapes, hence accepts on one iff on the other.

This is the bridge needed when a gadget produces a tape that is correct up
to trailing blanks (e.g. the redesigned `counterPrepender`, whose cleanup
leaves blank cells in the right-list) and we must reason about a downstream
machine run from it as if from the minimal `initTape`.
-/

namespace PNP.TM

open PNP.TM.Tape

namespace Tape

/-- `getAt` of a `List.tail` is the original `getAt` shifted by one. -/
theorem getAt_tail (xs : List Symbol) (n : Nat) :
    getAt xs.tail n = getAt xs (n + 1) := by
  cases xs with
  | nil => rfl
  | cons _ _ => rfl

/-- Closed form for `moveLeft` in terms of `List.tail` and `getAt`. -/
theorem moveLeft_eq (t : Tape) :
    t.moveLeft = ⟨t.left.tail, getAt t.left 0, t.head :: t.right⟩ := by
  obtain ⟨L, h, R⟩ := t
  cases L with
  | nil => rfl
  | cons _ _ => rfl

/-- Closed form for `moveRight`. -/
theorem moveRight_eq (t : Tape) :
    t.moveRight = ⟨t.head :: t.left, getAt t.right 0, t.right.tail⟩ := by
  obtain ⟨L, h, R⟩ := t
  cases R with
  | nil => rfl
  | cons _ _ => rfl

/-- `moveLeft` preserves `TapeEquiv`. -/
theorem moveLeft_TapeEquiv {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    TapeEquiv t₁.moveLeft t₂.moveLeft := by
  obtain ⟨hh, hL, hR⟩ := h
  rw [moveLeft_eq, moveLeft_eq]
  refine ⟨hL 0, ?_, ?_⟩
  · intro n
    rw [getAt_tail, getAt_tail]; exact hL (n + 1)
  · intro n
    cases n with
    | zero => exact hh
    | succ m => exact hR m

/-- `moveRight` preserves `TapeEquiv`. -/
theorem moveRight_TapeEquiv {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    TapeEquiv t₁.moveRight t₂.moveRight := by
  obtain ⟨hh, hL, hR⟩ := h
  rw [moveRight_eq, moveRight_eq]
  refine ⟨hR 0, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hh
    | succ m => exact hL m
  · intro n
    rw [getAt_tail, getAt_tail]; exact hR (n + 1)

/-- `write` of the same symbol preserves `TapeEquiv`. -/
theorem write_TapeEquiv {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) (s : Symbol) :
    TapeEquiv (t₁.write s) (t₂.write s) :=
  ⟨rfl, h.2.1, h.2.2⟩

end Tape

/-- `applyMove` preserves `TapeEquiv`. -/
theorem applyMove_TapeEquiv {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) (d : Direction) :
    TapeEquiv (applyMove t₁ d) (applyMove t₂ d) := by
  cases d with
  | left  => exact Tape.moveLeft_TapeEquiv h
  | right => exact Tape.moveRight_TapeEquiv h
  | stay  => exact h

/-- **One step respects `TapeEquiv`.** From configurations with equal states
    and equivalent tapes, one step leaves the states equal and the tapes
    equivalent. -/
theorem step_TapeEquiv' (tm : TM n) {c₁ c₂ : Config n}
    (hs : c₁.state = c₂.state) (ht : TapeEquiv c₁.tape c₂.tape) :
    (step tm c₁).state = (step tm c₂).state ∧
    TapeEquiv (step tm c₁).tape (step tm c₂).tape := by
  obtain ⟨s₁, tp₁⟩ := c₁
  obtain ⟨s₂, tp₂⟩ := c₂
  simp only at hs ht
  subst hs
  cases s₁ with
  | halted hh => exact ⟨rfl, ht⟩
  | running q =>
      have hr : tp₁.read = tp₂.read := ht.1
      refine ⟨?_, ?_⟩
      · show (tm.transition q tp₁.read).nextState
            = (tm.transition q tp₂.read).nextState
        rw [hr]
      · show TapeEquiv
            (applyMove (tp₁.write (tm.transition q tp₁.read).write)
              (tm.transition q tp₁.read).move)
            (applyMove (tp₂.write (tm.transition q tp₂.read).write)
              (tm.transition q tp₂.read).move)
        rw [hr]
        exact applyMove_TapeEquiv (Tape.write_TapeEquiv ht _) _

/-- **`steps` respects `TapeEquiv`.** Same start state + equivalent tapes ⇒
    same state and equivalent tapes after any number of steps. -/
theorem steps_TapeEquiv (tm : TM n) (s : MachineState n) {t₁ t₂ : Tape}
    (h : TapeEquiv t₁ t₂) (k : Nat) :
    (steps tm ⟨s, t₁⟩ k).state = (steps tm ⟨s, t₂⟩ k).state ∧
    TapeEquiv (steps tm ⟨s, t₁⟩ k).tape (steps tm ⟨s, t₂⟩ k).tape := by
  induction k with
  | zero => exact ⟨rfl, h⟩
  | succ k ih =>
      obtain ⟨hst, htp⟩ := ih
      rw [steps_succ, steps_succ]
      exact step_TapeEquiv' tm hst htp

/-- **Acceptance is invariant under `TapeEquiv`.** A machine started (in the
    same state) on equivalent tapes accepts on one iff on the other. -/
theorem accepts_TapeEquiv (tm : TM n) (s : MachineState n) {t₁ t₂ : Tape}
    (h : TapeEquiv t₁ t₂) :
    (∃ k, (steps tm ⟨s, t₁⟩ k).state = MachineState.halted HaltState.accept) ↔
    (∃ k, (steps tm ⟨s, t₂⟩ k).state = MachineState.halted HaltState.accept) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← (steps_TapeEquiv tm s h k).1]; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [(steps_TapeEquiv tm s h k).1]; exact hk⟩

/-- **Step-bounded acceptance is invariant under `TapeEquiv`** (same step count,
    since the state at every step is equal on equivalent tapes). The forward
    direction suffices for the s-m-n step-count clause. -/
theorem acceptsFromConfigIn_TapeEquiv (tm : TM n) (s : MachineState n) {t₁ t₂ : Tape}
    (h : TapeEquiv t₁ t₂) (k : Nat) :
    acceptsFromConfigIn tm ⟨s, t₁⟩ k → acceptsFromConfigIn tm ⟨s, t₂⟩ k := by
  rintro ⟨j, hj, hacc⟩
  exact ⟨j, hj, by rw [← (steps_TapeEquiv tm s h j).1]; exact hacc⟩

end PNP.TM
