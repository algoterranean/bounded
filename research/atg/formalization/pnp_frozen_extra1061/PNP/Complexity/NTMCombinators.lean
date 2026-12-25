import PNP.Complexity.ClassNP
import PNP.TM.Combinators
import PNP.TM.TapeEquivStep
import PNP.TM.CounterPrependerSMN

/-!
# Nondeterministic TM Combinators (`nseq`, `ntmGuess`)

Reusable building blocks for assembling nondeterministic Turing machines, the
NTM analogues of the deterministic `seq` combinator (`PNP.TM.Combinators`). These
are the "new work" flagged in `doc/plan/27_remaining_axioms_plan.md` (item 2,
Route A): a guess-and-check NTM is `nseq (ntmGuess …) (TM.toNTM verify)`.

## `nseq M₁ M₂`

Nondeterministic sequential composition. Mirrors `seq`: states `0..n-1` run
`M₁` (via `liftFinLeft`), states `n..n+m-1` run `M₂` (via `liftFinRight`); a
transition of `M₁` that would `halted accept` is redirected to `M₂.start`. The
allowed-transition *relation* of `nseq` at a lifted state is exactly the lift of
the corresponding component's allowed-transition relation.

## `ntmGuess`

A single-state NTM that, at each step, nondeterministically either writes a bit
(`0`/`1`, moving right) or halt-accepts. Starting on a region of blanks it can
reach a configuration with **any** chosen bitstring `g` written, then accept —
the "guess an arbitrary certificate" primitive.

State arithmetic + lifting helpers (`liftFinLeft`, `liftStateRight`,
`liftTransitionLeftRedirect`, …) are reused verbatim from `PNP.TM.Combinators`.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Problems

-- ============================================================================
-- Section 1: `nseq` — nondeterministic sequential composition
-- ============================================================================

/-- **Nondeterministic sequential composition.** Runs `M₁`; an `M₁`-transition
    that would `halted accept` is redirected into `M₂.start` (on the tape `M₁`
    left behind); `M₂` then runs. The allowed-transition relation at a lifted
    state is the lift of the component's relation. -/
def nseq {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) : NTM (n + m) where
  start := liftFinLeft m M₁.start
  transition := fun q s tr =>
    if h : q.val < n then
      ∃ tr₁ : Transition n,
        M₁.transition ⟨q.val, h⟩ s tr₁ ∧ tr = liftTransitionLeftRedirect m M₂.start tr₁
    else
      have h2 : q.val - n < m := by have := q.isLt; omega
      ∃ tr₂ : Transition m,
        M₂.transition ⟨q.val - n, h2⟩ s tr₂ ∧ tr = liftTransitionRight n tr₂

/-- `nseq`'s allowed-transition relation in `M₁`'s state space. -/
theorem nseq_transition_left {n m : Nat} (M₁ : NTM n) (M₂ : NTM m)
    (q : Fin n) (s : Symbol) (tr : Transition (n + m)) :
    (nseq M₁ M₂).transition (liftFinLeft m q) s tr ↔
      ∃ tr₁ : Transition n,
        M₁.transition q s tr₁ ∧ tr = liftTransitionLeftRedirect m M₂.start tr₁ := by
  show (if h : (liftFinLeft m q).val < n then
          ∃ tr₁ : Transition n,
            M₁.transition ⟨(liftFinLeft m q).val, h⟩ s tr₁ ∧
              tr = liftTransitionLeftRedirect m M₂.start tr₁
        else _) ↔ _
  have h : (liftFinLeft m q).val < n := q.isLt
  rw [dif_pos h]
  have hq : (⟨(liftFinLeft m q).val, h⟩ : Fin n) = q := Fin.ext rfl
  rw [hq]

/-- `nseq`'s allowed-transition relation in `M₂`'s state space (offset `n`). -/
theorem nseq_transition_right {n m : Nat} (M₁ : NTM n) (M₂ : NTM m)
    (q : Fin m) (s : Symbol) (tr : Transition (n + m)) :
    (nseq M₁ M₂).transition (liftFinRight n q) s tr ↔
      ∃ tr₂ : Transition m,
        M₂.transition q s tr₂ ∧ tr = liftTransitionRight n tr₂ := by
  have h : ¬ (liftFinRight n q).val < n := by show ¬ n + q.val < n; omega
  show (if h : (liftFinRight n q).val < n then _
        else ∃ tr₂ : Transition m,
            M₂.transition ⟨(liftFinRight n q).val - n, _⟩ s tr₂ ∧
              tr = liftTransitionRight n tr₂) ↔ _
  rw [dif_neg h]
  have hq : (⟨(liftFinRight n q).val - n, by show n + q.val - n < m; omega⟩ : Fin m) = q := by
    apply Fin.ext; show n + q.val - n = q.val; omega
  rw [hq]

-- ============================================================================
-- Section 2: Config lifting and single-step correspondence
-- ============================================================================

/-- Lift an `M₁`-config into `nseq`'s left state space (tape unchanged). -/
def liftConfigLeft {n : Nat} (m : Nat) (c : Config n) : Config (n + m) :=
  { state := liftStateLeft m c.state, tape := c.tape }

/-- Lift an `M₂`-config into `nseq`'s right state space (tape unchanged). -/
def liftConfigRight (n : Nat) {m : Nat} (c : Config m) : Config (n + m) :=
  { state := liftStateRight n c.state, tape := c.tape }

/-- Halted configs are absorbing under `stepRel` (one step is a no-op). -/
theorem stepRel_halted {n : Nat} (ntm : NTM n) {c c' : Config n}
    (hs : ∃ h, c.state = MachineState.halted h) (hstep : NTM.stepRel ntm c c') : c' = c := by
  obtain ⟨h, hh⟩ := hs
  unfold NTM.stepRel at hstep; rw [hh] at hstep; exact hstep

/-- `stepRel` from a *running* config, as an explicit existential over the chosen
    transition. -/
theorem stepRel_running {n : Nat} (ntm : NTM n) (q : Fin n) (t : Tape) (c' : Config n) :
    NTM.stepRel ntm { state := MachineState.running q, tape := t } c' ↔
      ∃ tr, ntm.transition q t.read tr ∧
        c' = { state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } :=
  Iff.rfl

/-- A running config equals its explicit `{running q, tape}` form. -/
theorem config_running_eq {n : Nat} {c : Config n} {q : Fin n}
    (h : c.state = MachineState.running q) :
    c = { state := MachineState.running q, tape := c.tape } := by rw [← h]

/-- A halted config equals its explicit `{halted h, tape}` form. -/
theorem config_halted_eq {n : Nat} {c : Config n} {h : HaltState}
    (hh : c.state = MachineState.halted h) :
    c = { state := MachineState.halted h, tape := c.tape } := by rw [← hh]

/-- A halted config steps to itself (halted is absorbing). -/
theorem stepRel_self_halted {n : Nat} (ntm : NTM n) {c : Config n} {h : HaltState}
    (hh : c.state = MachineState.halted h) : NTM.stepRel ntm c c := by
  simp only [NTM.stepRel, hh]

/-- `liftConfigLeft` of a running config is the explicit left-lifted form. -/
theorem liftConfigLeft_running {n : Nat} (m : Nat) {c : Config n} {q : Fin n}
    (h : c.state = MachineState.running q) :
    liftConfigLeft m c = { state := MachineState.running (liftFinLeft m q), tape := c.tape } := by
  simp only [liftConfigLeft, h, liftStateLeft]

/-- **Left-phase single-step lift** (running result). An `M₁`-step between two
    running configs lifts to an `nseq`-step between their left-lifts. -/
theorem stepRel_nseq_left {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) {c c' : Config n}
    (h : ∃ q, c.state = MachineState.running q) (h' : ∃ q', c'.state = MachineState.running q')
    (hstep : NTM.stepRel M₁ c c') :
    NTM.stepRel (nseq M₁ M₂) (liftConfigLeft m c) (liftConfigLeft m c') := by
  obtain ⟨q, hq⟩ := h; obtain ⟨q', hq'⟩ := h'
  rw [liftConfigLeft_running m hq, liftConfigLeft_running m hq']
  rw [config_running_eq hq] at hstep; rw [stepRel_running] at hstep
  obtain ⟨tr₁, htr₁, hc₁'⟩ := hstep
  rw [stepRel_running]
  refine ⟨liftTransitionLeftRedirect m M₂.start tr₁, ?_, ?_⟩
  · exact (nseq_transition_left M₁ M₂ q c.tape.read _).mpr ⟨tr₁, htr₁, rfl⟩
  · have hns : tr₁.nextState = MachineState.running q' := by
      have := congrArg Config.state hc₁'; rw [hq'] at this; exact this.symm
    have htape : c'.tape = applyMove (c.tape.write tr₁.write) tr₁.move :=
      congrArg Config.tape hc₁'
    rw [Config.mk.injEq]
    exact ⟨by simp only [liftTransitionLeftRedirect, hns, liftStateLeft], htape⟩

/-- **Redirect single-step lift.** An `M₁`-step into `halted accept` lifts to an
    `nseq`-step into `M₂`'s (lifted) start state, on the same resulting tape. -/
theorem stepRel_nseq_redirect {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) {c c' : Config n}
    (h : ∃ q, c.state = MachineState.running q)
    (h' : c'.state = MachineState.halted HaltState.accept)
    (hstep : NTM.stepRel M₁ c c') :
    NTM.stepRel (nseq M₁ M₂) (liftConfigLeft m c)
      { state := MachineState.running (liftFinRight n M₂.start), tape := c'.tape } := by
  obtain ⟨q, hq⟩ := h
  rw [liftConfigLeft_running m hq]
  rw [config_running_eq hq] at hstep; rw [stepRel_running] at hstep
  obtain ⟨tr₁, htr₁, hc₁'⟩ := hstep
  rw [stepRel_running]
  refine ⟨liftTransitionLeftRedirect m M₂.start tr₁, ?_, ?_⟩
  · exact (nseq_transition_left M₁ M₂ q c.tape.read _).mpr ⟨tr₁, htr₁, rfl⟩
  · have hns : tr₁.nextState = MachineState.halted HaltState.accept := by
      have := congrArg Config.state hc₁'; rw [h'] at this; exact this.symm
    have htape : c'.tape = applyMove (c.tape.write tr₁.write) tr₁.move :=
      congrArg Config.tape hc₁'
    rw [Config.mk.injEq]
    exact ⟨by simp only [liftTransitionLeftRedirect, hns], htape⟩

/-- **Right-phase single-step lift.** Any `M₂`-step lifts to an `nseq`-step
    between right-lifted configs (no redirect in `M₂`'s phase). -/
theorem stepRel_nseq_right {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) {c c' : Config m}
    (h : ∃ q, c.state = MachineState.running q) (hstep : NTM.stepRel M₂ c c') :
    NTM.stepRel (nseq M₁ M₂) (liftConfigRight n c) (liftConfigRight n c') := by
  obtain ⟨q, hq⟩ := h
  have hlift : liftConfigRight n c =
      { state := MachineState.running (liftFinRight n q), tape := c.tape } := by
    simp only [liftConfigRight, hq, liftStateRight]
  rw [hlift]
  rw [config_running_eq hq] at hstep; rw [stepRel_running] at hstep
  obtain ⟨tr₂, htr₂, hc₂'⟩ := hstep
  rw [stepRel_running]
  refine ⟨liftTransitionRight n tr₂, ?_, ?_⟩
  · exact (nseq_transition_right M₁ M₂ q c.tape.read _).mpr ⟨tr₂, htr₂, rfl⟩
  · have htape : c'.tape = applyMove (c.tape.write tr₂.write) tr₂.move :=
      congrArg Config.tape hc₂'
    have hns : liftStateRight n c'.state = (liftTransitionRight n tr₂).nextState := by
      have := congrArg Config.state hc₂'; rw [this]; rfl
    simp only [liftConfigRight]
    rw [Config.mk.injEq]
    exact ⟨hns, htape⟩

/-- The right-phase lift works regardless of whether the predecessor is running
    (a halted predecessor lifts to a halted no-op step). -/
theorem stepRel_nseq_right_any {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) {c c' : Config m}
    (hstep : NTM.stepRel M₂ c c') :
    NTM.stepRel (nseq M₁ M₂) (liftConfigRight n c) (liftConfigRight n c') := by
  cases hc : c.state with
  | running q => exact stepRel_nseq_right M₁ M₂ ⟨q, hc⟩ hstep
  | halted hh =>
      have heq : c' = c := stepRel_halted M₂ ⟨hh, hc⟩ hstep
      rw [heq]
      show NTM.stepRel (nseq M₁ M₂) (liftConfigRight n c) (liftConfigRight n c)
      have : (liftConfigRight n c).state = MachineState.halted hh := by
        simp only [liftConfigRight, hc, liftStateRight]
      unfold NTM.stepRel; rw [this]

-- ============================================================================
-- Section 3: Multi-step (`reachIn`) lifts and the composition theorem
-- ============================================================================

/-- A `stepRel` predecessor of a running config is itself running. -/
theorem stepRel_pred_running {n : Nat} (ntm : NTM n) {c c' : Config n}
    (hstep : NTM.stepRel ntm c c') (h' : ∃ q, c'.state = MachineState.running q) :
    ∃ q, c.state = MachineState.running q := by
  cases hc : c.state with
  | running q => exact ⟨q, rfl⟩
  | halted hh =>
      exfalso
      have heq : c' = c := stepRel_halted ntm ⟨hh, hc⟩ hstep
      obtain ⟨q, hq⟩ := h'; rw [heq, hc] at hq; cases hq

/-- `reachIn` is transitive (step counts add). -/
theorem reachIn_trans {n : Nat} (ntm : NTM n) {a b d : Config n} {k₁ k₂ : Nat}
    (h₁ : NTM.reachIn ntm a b k₁) (h₂ : NTM.reachIn ntm b d k₂) :
    NTM.reachIn ntm a d (k₁ + k₂) := by
  induction k₂ generalizing d with
  | zero => simp only [NTM.reachIn] at h₂; rw [h₂]; exact h₁
  | succ k ih => obtain ⟨c'', hr, hs⟩ := h₂; exact ⟨c'', ih hr, hs⟩

/-- **Left-phase multi-step lift** (while `M₁` stays running). -/
theorem reachIn_nseq_left_running {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (c : Config n) (k : Nat) :
    ∀ (c' : Config n), NTM.reachIn M₁ c c' k → (∃ q', c'.state = MachineState.running q') →
      NTM.reachIn (nseq M₁ M₂) (liftConfigLeft m c) (liftConfigLeft m c') k := by
  induction k with
  | zero => intro c' hreach _; simp only [NTM.reachIn] at hreach ⊢; rw [hreach]
  | succ k ih =>
      intro c' hreach hrun'
      obtain ⟨c'', hreach'', hstep⟩ := hreach
      have hrun'' := stepRel_pred_running M₁ hstep hrun'
      exact ⟨liftConfigLeft m c'', ih c'' hreach'' hrun'',
             stepRel_nseq_left M₁ M₂ hrun'' hrun' hstep⟩

/-- **Right-phase multi-step lift** (no condition: `M₂` runs unchanged). -/
theorem reachIn_nseq_right {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (c : Config m) (k : Nat) :
    ∀ (c' : Config m), NTM.reachIn M₂ c c' k →
      NTM.reachIn (nseq M₁ M₂) (liftConfigRight n c) (liftConfigRight n c') k := by
  induction k with
  | zero => intro c' hr; simp only [NTM.reachIn] at hr ⊢; rw [hr]
  | succ k ih =>
      intro c' hr; obtain ⟨c'', hr'', hs⟩ := hr
      exact ⟨liftConfigRight n c'', ih c'' hr'', stepRel_nseq_right_any M₁ M₂ hs⟩

/-- **Left phase to the redirect.** If `M₁` reaches `halted accept` with final
    tape `t` from a running config `c`, then `nseq M₁ M₂` reaches `M₂`'s lifted
    start state on tape `t`. -/
theorem reachIn_nseq_to_redirect {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (t : Tape) (k : Nat) :
    ∀ (c : Config n), (∃ q, c.state = MachineState.running q) →
      NTM.reachIn M₁ c { state := MachineState.halted HaltState.accept, tape := t } k →
      ∃ k', NTM.reachIn (nseq M₁ M₂) (liftConfigLeft m c)
              { state := MachineState.running (liftFinRight n M₂.start), tape := t } k' := by
  induction k with
  | zero =>
      intro c hrun hreach
      obtain ⟨q, hq⟩ := hrun
      rw [show c = { state := MachineState.halted HaltState.accept, tape := t } from hreach.symm] at hq
      simp at hq
  | succ k ih =>
      intro c hrun hreach
      obtain ⟨c'', hreach'', hstep⟩ := hreach
      cases hcs : c''.state with
      | running q'' =>
          have hr1 := reachIn_nseq_left_running M₁ M₂ c k c'' hreach'' ⟨q'', hcs⟩
          have hstep' := stepRel_nseq_redirect M₁ M₂ (c := c'') ⟨q'', hcs⟩ rfl hstep
          exact ⟨k + 1, liftConfigLeft m c'', hr1, hstep'⟩
      | halted hh =>
          have heq : ({ state := MachineState.halted HaltState.accept, tape := t } : Config n) = c'' :=
            stepRel_halted M₁ ⟨hh, hcs⟩ hstep
          rw [← heq] at hreach''
          exact ih c hrun hreach''

/-- `nseq`'s initial config is the left-lift of `M₁`'s initial config. -/
theorem initConfig_nseq {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (input : BitString) :
    NTM.initConfig (nseq M₁ M₂) input = liftConfigLeft m (NTM.initConfig M₁ input) := rfl

/-- **Constructive composition (`←`).** If `M₁` reaches `halted accept` with tape
    `t` on `input`, and `M₂` accepts starting from `{running M₂.start, t}`, then
    `nseq M₁ M₂` accepts `input`. This is the guess-and-check direction. -/
theorem nAccepts_nseq_of {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (input : BitString) (t : Tape)
    (hM₁ : ∃ k, NTM.reachIn M₁ (NTM.initConfig M₁ input)
                  { state := MachineState.halted HaltState.accept, tape := t } k)
    (hM₂ : ∃ k c', NTM.reachIn M₂ { state := MachineState.running M₂.start, tape := t } c' k ∧
                   c'.state = MachineState.halted HaltState.accept) :
    nAccepts (nseq M₁ M₂) input := by
  obtain ⟨k₁, hk₁⟩ := hM₁
  obtain ⟨k₂, c', hk₂, hc'⟩ := hM₂
  -- Phase 1: reach the redirect target (M₂'s lifted start) on tape t.
  obtain ⟨k', hreach1⟩ :=
    reachIn_nseq_to_redirect M₁ M₂ t k₁ (NTM.initConfig M₁ input)
      ⟨M₁.start, rfl⟩ hk₁
  -- `initConfig (nseq M₁ M₂) input = liftConfigLeft m (initConfig M₁ input)` definitionally.
  -- Phase 2: lift M₂'s accepting run; its start config is exactly the redirect target.
  have hreach2 := reachIn_nseq_right M₁ M₂ { state := MachineState.running M₂.start, tape := t } k₂ c' hk₂
  have hstart : liftConfigRight n { state := MachineState.running M₂.start, tape := t }
      = { state := MachineState.running (liftFinRight n M₂.start), tape := t } := by
    simp only [liftConfigRight, liftStateRight]
  rw [hstart] at hreach2
  -- Chain the two phases.
  refine ⟨k' + k₂, liftConfigRight n c', reachIn_trans (nseq M₁ M₂) hreach1 hreach2, ?_⟩
  simp only [liftConfigRight, hc', liftStateRight]

-- ============================================================================
-- Section 3.5: Single-step REFLECTION (inverse of the forward lifts)
-- ============================================================================

/-- **Left-step reflection.** Any `nseq`-step from a left state comes from an
    `M₁`-step, with the result classified by `M₁`'s next state: a running result
    stays left-lifted, a `halted accept` is redirected to `M₂.start`, a
    `halted reject` is preserved. -/
theorem stepRel_nseq_left_inv {n m : Nat} (M₁ : NTM n) (M₂ : NTM m)
    {q : Fin n} {t : Tape} {c' : Config (n + m)}
    (hstep : NTM.stepRel (nseq M₁ M₂) { state := MachineState.running (liftFinLeft m q),
                                        tape := t } c') :
    ∃ c₁' : Config n, NTM.stepRel M₁ { state := MachineState.running q, tape := t } c₁' ∧
      ((∃ q', c₁'.state = MachineState.running q' ∧
          c' = { state := MachineState.running (liftFinLeft m q'), tape := c₁'.tape }) ∨
       (c₁'.state = MachineState.halted HaltState.accept ∧
          c' = { state := MachineState.running (liftFinRight n M₂.start), tape := c₁'.tape }) ∨
       (c₁'.state = MachineState.halted HaltState.reject ∧
          c' = { state := MachineState.halted HaltState.reject, tape := c₁'.tape })) := by
  rw [stepRel_running] at hstep
  obtain ⟨tr, htr, hc'⟩ := hstep
  rw [nseq_transition_left] at htr
  obtain ⟨tr₁, htr₁, htreq⟩ := htr
  refine ⟨{ state := tr₁.nextState, tape := applyMove (t.write tr₁.write) tr₁.move }, ?_, ?_⟩
  · rw [stepRel_running]; exact ⟨tr₁, htr₁, rfl⟩
  · subst htreq
    cases hns : tr₁.nextState with
    | running q' =>
        refine Or.inl ⟨q', rfl, ?_⟩
        rw [hc']; simp only [liftTransitionLeftRedirect, hns, liftStateLeft]
    | halted hh =>
        cases hh with
        | accept =>
            refine Or.inr (Or.inl ⟨rfl, ?_⟩)
            rw [hc']; simp only [liftTransitionLeftRedirect, hns]
        | reject =>
            refine Or.inr (Or.inr ⟨rfl, ?_⟩)
            rw [hc']; simp only [liftTransitionLeftRedirect, hns, liftStateLeft]

/-- **Right-step reflection.** Any `nseq`-step from a right state comes from an
    `M₂`-step (no redirect), so the result is the right-lift of an `M₂`-successor. -/
theorem stepRel_nseq_right_inv {n m : Nat} (M₁ : NTM n) (M₂ : NTM m)
    {q : Fin m} {t : Tape} {c' : Config (n + m)}
    (hstep : NTM.stepRel (nseq M₁ M₂) { state := MachineState.running (liftFinRight n q),
                                        tape := t } c') :
    ∃ c₂' : Config m, NTM.stepRel M₂ { state := MachineState.running q, tape := t } c₂' ∧
      c' = liftConfigRight n c₂' := by
  rw [stepRel_running] at hstep
  obtain ⟨tr, htr, hc'⟩ := hstep
  rw [nseq_transition_right] at htr
  obtain ⟨tr₂, htr₂, htreq⟩ := htr
  refine ⟨{ state := tr₂.nextState, tape := applyMove (t.write tr₂.write) tr₂.move }, ?_, ?_⟩
  · rw [stepRel_running]; exact ⟨tr₂, htr₂, rfl⟩
  · subst htreq
    rw [hc']; simp only [liftConfigRight, liftTransitionRight, liftStateRight]

/-- Right-step reflection, from any right-lifted config (halted predecessor → no-op). -/
theorem stepRel_nseq_right_inv_any {n m : Nat} (M₁ : NTM n) (M₂ : NTM m)
    {c : Config m} {c' : Config (n + m)}
    (hstep : NTM.stepRel (nseq M₁ M₂) (liftConfigRight n c) c') :
    ∃ c₂' : Config m, NTM.stepRel M₂ c c₂' ∧ c' = liftConfigRight n c₂' := by
  cases hc : c.state with
  | running q =>
      have hlift : liftConfigRight n c =
          { state := MachineState.running (liftFinRight n q), tape := c.tape } := by
        simp only [liftConfigRight, hc, liftStateRight]
      rw [hlift] at hstep
      obtain ⟨c₂', hstepM₂, hc'⟩ := stepRel_nseq_right_inv M₁ M₂ hstep
      exact ⟨c₂', by rw [config_running_eq hc]; exact hstepM₂, hc'⟩
  | halted hh =>
      refine ⟨c, stepRel_self_halted M₂ hc, ?_⟩
      have : (liftConfigRight n c).state = MachineState.halted hh := by
        simp only [liftConfigRight, hc, liftStateRight]
      exact (stepRel_halted (nseq M₁ M₂) ⟨hh, this⟩ hstep)

/-- **Right-phase multi-step reflection.** A run from a right-lifted config
    reflects an `M₂`-run. -/
theorem reachIn_nseq_right_inv {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (c : Config m) (k : Nat) :
    ∀ c', NTM.reachIn (nseq M₁ M₂) (liftConfigRight n c) c' k →
      ∃ c₂, NTM.reachIn M₂ c c₂ k ∧ c' = liftConfigRight n c₂ := by
  induction k with
  | zero => intro c' hr; simp only [NTM.reachIn] at hr; exact ⟨c, rfl, hr⟩
  | succ k ih =>
      intro c' hr
      obtain ⟨d, hrd, hstep⟩ := hr
      obtain ⟨c₂, hrM₂, hdeq⟩ := ih d hrd
      subst hdeq
      obtain ⟨c₂', hstepM₂, hc'⟩ := stepRel_nseq_right_inv_any M₁ M₂ hstep
      exact ⟨c₂', ⟨c₂, hrM₂, hstepM₂⟩, hc'⟩

/-- **Phase classification of an `nseq` run starting left.** Any run from a
    running left-lifted config reaches exactly one of: (L) still left-lifted with
    `M₁` running; (LR) crossed the redirect into a right-lifted `M₂`-config (with
    `M₁` having reached `halted accept` on some tape `t` and `M₂` having run from
    `{running M₂.start, t}`); or (Lrej) `M₁` reached `halted reject`. -/
theorem reachIn_nseq_left_class {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (c₀ : Config n)
    (hc₀ : ∃ q, c₀.state = MachineState.running q) (k : Nat) :
    ∀ c', NTM.reachIn (nseq M₁ M₂) (liftConfigLeft m c₀) c' k →
      (∃ c₁, NTM.reachIn M₁ c₀ c₁ k ∧ (∃ q, c₁.state = MachineState.running q) ∧
             c' = liftConfigLeft m c₁) ∨
      (∃ t c₂,
          (∃ k₁, NTM.reachIn M₁ c₀ ⟨MachineState.halted HaltState.accept, t⟩ k₁) ∧
          (∃ k₂, NTM.reachIn M₂ ⟨MachineState.running M₂.start, t⟩ c₂ k₂) ∧
          c' = liftConfigRight n c₂) ∨
      (∃ c₁, NTM.reachIn M₁ c₀ c₁ k ∧ c₁.state = MachineState.halted HaltState.reject ∧
             c' = { state := MachineState.halted HaltState.reject, tape := c₁.tape }) := by
  induction k with
  | zero =>
      intro c' hr
      simp only [NTM.reachIn] at hr
      obtain ⟨q, hq⟩ := hc₀
      exact Or.inl ⟨c₀, rfl, ⟨q, hq⟩, hr⟩
  | succ k ih =>
      intro c' hr
      obtain ⟨d, hrd, hstep⟩ := hr
      rcases ih d hrd with hL | hLR | hLrej
      · -- d still left-lifted, M₁ running
        obtain ⟨c₁, hrM₁, ⟨q, hq⟩, hdeq⟩ := hL
        subst hdeq
        rw [liftConfigLeft_running m hq] at hstep
        obtain ⟨c₁', hstepM₁, hcase⟩ := stepRel_nseq_left_inv M₁ M₂ hstep
        have hstepM₁' : NTM.stepRel M₁ c₁ c₁' := by rw [config_running_eq hq]; exact hstepM₁
        have hrM₁' : NTM.reachIn M₁ c₀ c₁' (k + 1) := ⟨c₁, hrM₁, hstepM₁'⟩
        rcases hcase with ⟨q', hq', hc'⟩ | ⟨hacc, hc'⟩ | ⟨hrej, hc'⟩
        · exact Or.inl ⟨c₁', hrM₁', ⟨q', hq'⟩, by rw [hc', liftConfigLeft_running m hq']⟩
        · refine Or.inr (Or.inl ⟨c₁'.tape,
            { state := MachineState.running M₂.start, tape := c₁'.tape }, ⟨k + 1, ?_⟩, ⟨0, rfl⟩, ?_⟩)
          · rw [show ({ state := MachineState.halted HaltState.accept, tape := c₁'.tape } : Config n)
                  = c₁' from (config_halted_eq hacc).symm]
            exact hrM₁'
          · rw [hc']; simp only [liftConfigRight, liftStateRight]
        · exact Or.inr (Or.inr ⟨c₁', hrM₁', hrej, by rw [hc']⟩)
      · -- d already crossed to right phase
        obtain ⟨t, c₂, hk₁, ⟨k₂, hrM₂⟩, hdeq⟩ := hLR
        subst hdeq
        obtain ⟨c₂', hstepM₂, hc'⟩ := stepRel_nseq_right_inv_any M₁ M₂ hstep
        exact Or.inr (Or.inl ⟨t, c₂', hk₁, ⟨k₂ + 1, ⟨c₂, hrM₂, hstepM₂⟩⟩, hc'⟩)
      · -- d is a left reject (absorbing)
        obtain ⟨c₁, hrM₁, hrej, hdeq⟩ := hLrej
        subst hdeq
        have hc' : c' = { state := MachineState.halted HaltState.reject, tape := c₁.tape } :=
          stepRel_halted (nseq M₁ M₂) ⟨HaltState.reject, rfl⟩ hstep
        exact Or.inr (Or.inr ⟨c₁, ⟨c₁, hrM₁, stepRel_self_halted M₁ hrej⟩, hrej, hc'⟩)

/-- **Decomposition (`→`).** If `nseq M₁ M₂` accepts `input`, then `M₁` reached
    `halted accept` leaving some tape `t`, and `M₂` accepts from
    `{running M₂.start, t}`. The converse is `nAccepts_nseq_of`. -/
theorem nAccepts_nseq_imp {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (input : BitString)
    (h : nAccepts (nseq M₁ M₂) input) :
    ∃ t, (∃ k₁, NTM.reachIn M₁ (NTM.initConfig M₁ input)
            ⟨MachineState.halted HaltState.accept, t⟩ k₁) ∧
         (∃ k₂ c₂, NTM.reachIn M₂ ⟨MachineState.running M₂.start, t⟩ c₂ k₂ ∧
            c₂.state = MachineState.halted HaltState.accept) := by
  obtain ⟨k, c_acc, hreach, hacc⟩ := h
  rw [initConfig_nseq] at hreach
  rcases reachIn_nseq_left_class M₁ M₂ (NTM.initConfig M₁ input) ⟨M₁.start, rfl⟩ k c_acc hreach
    with hL | hLR | hLrej
  · obtain ⟨c₁, _, ⟨q, hq⟩, hc⟩ := hL
    rw [hc, liftConfigLeft_running m hq] at hacc; simp at hacc
  · obtain ⟨t, c₂, hk₁, ⟨k₂, hrM₂⟩, hc⟩ := hLR
    rw [hc] at hacc
    have hc₂acc : c₂.state = MachineState.halted HaltState.accept := by
      have hs : liftStateRight n c₂.state = MachineState.halted HaltState.accept := by
        simpa only [liftConfigRight] using hacc
      cases hcs : c₂.state with
      | running q => rw [hcs] at hs; simp [liftStateRight] at hs
      | halted hh => rw [hcs] at hs; simp only [liftStateRight] at hs
                     rw [MachineState.halted.inj hs]
    exact ⟨t, hk₁, k₂, c₂, hrM₂, hc₂acc⟩
  · obtain ⟨c₁, _, _, hc⟩ := hLrej
    rw [hc] at hacc; simp at hacc

/-- **Acceptance composition (`↔`).** `nseq M₁ M₂` accepts `input` iff `M₁` reaches
    `halted accept` leaving some tape `t` and `M₂` accepts from
    `{running M₂.start, t}`. The complete guess-and-check characterization. -/
theorem nAccepts_nseq {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (input : BitString) :
    nAccepts (nseq M₁ M₂) input ↔
      ∃ t, (∃ k₁, NTM.reachIn M₁ (NTM.initConfig M₁ input)
              ⟨MachineState.halted HaltState.accept, t⟩ k₁) ∧
           (∃ k₂ c₂, NTM.reachIn M₂ ⟨MachineState.running M₂.start, t⟩ c₂ k₂ ∧
              c₂.state = MachineState.halted HaltState.accept) := by
  refine ⟨nAccepts_nseq_imp M₁ M₂ input, ?_⟩
  rintro ⟨t, hM₁, k₂, c₂, hrM₂, hc₂⟩
  exact nAccepts_nseq_of M₁ M₂ input t hM₁ ⟨k₂, c₂, hrM₂, hc₂⟩

-- ============================================================================
-- Section 4: `ntmGuess` — the nondeterministic certificate writer
-- ============================================================================

/-- **Nondeterministic certificate writer.** A single-state NTM that at every
    step may either write a `0` bit (move right), write a `1` bit (move right),
    or halt-accept. Starting anywhere it can reach a configuration in which any
    chosen bitstring has been written to the right of the head, then accept. -/
def ntmGuess : NTM 1 where
  start := 0
  transition := fun _ _ tr =>
    tr = { nextState := MachineState.running 0, write := Symbol.zero, move := Direction.right } ∨
    tr = { nextState := MachineState.running 0, write := Symbol.one,  move := Direction.right } ∨
    tr = { nextState := MachineState.halted HaltState.accept, write := Symbol.blank,
           move := Direction.stay }

/-- One nondeterministic "guess a bit `b`" step: write `bitToSymbol b`, move right,
    stay running. -/
theorem stepRel_ntmGuess_bit (b : Bit) (t : Tape) :
    NTM.stepRel ntmGuess { state := MachineState.running 0, tape := t }
      { state := MachineState.running 0, tape := (t.write (bitToSymbol b)).moveRight } := by
  rw [stepRel_running]
  refine ⟨{ nextState := MachineState.running 0, write := bitToSymbol b,
            move := Direction.right }, ?_, ?_⟩
  · show _ ∨ _ ∨ _
    cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · simp only [applyMove]

/-- One nondeterministic "stop guessing" step: halt-accept. -/
theorem stepRel_ntmGuess_halt (t : Tape) :
    NTM.stepRel ntmGuess { state := MachineState.running 0, tape := t }
      { state := MachineState.halted HaltState.accept, tape := t.write Symbol.blank } := by
  rw [stepRel_running]
  exact ⟨{ nextState := MachineState.halted HaltState.accept, write := Symbol.blank,
           move := Direction.stay }, Or.inr (Or.inr rfl), by simp only [applyMove]⟩

/-- The tape after writing bitstring `g` left-to-right (each bit then move right). -/
def writeBitsRight : BitString → Tape → Tape
  | [],     t => t
  | b :: g, t => writeBitsRight g ((t.write (bitToSymbol b)).moveRight)

/-- Writing `g` to the right of a `⟨L, blank, []⟩` tape (the shape left by walking
    to the first blank) lands `g`'s symbols (reversed) onto the left, head on a
    fresh blank. The content past `L` becomes exactly `g`. -/
theorem writeBitsRight_right_nil (g : BitString) (L : List Symbol) :
    writeBitsRight g { left := L, head := Symbol.blank, right := [] }
      = { left := (g.map bitToSymbol).reverse ++ L, head := Symbol.blank, right := [] } := by
  induction g generalizing L with
  | nil => simp [writeBitsRight]
  | cons b g ih =>
      show writeBitsRight g
        (({ left := L, head := Symbol.blank, right := [] } : Tape).write
          (bitToSymbol b)).moveRight = _
      have hmr : (({ left := L, head := Symbol.blank, right := [] } : Tape).write
          (bitToSymbol b)).moveRight
          = { left := bitToSymbol b :: L, head := Symbol.blank, right := [] } := by
        simp [Tape.write, Tape.moveRight]
      rw [hmr, ih]; simp [List.reverse_cons]

/-- `reachIn` of length one is a single `stepRel`. -/
theorem reachIn_one {n : Nat} (ntm : NTM n) (c c' : Config n) :
    NTM.reachIn ntm c c' 1 ↔ NTM.stepRel ntm c c' := by
  constructor
  · rintro ⟨c'', hr, hs⟩; simp only [NTM.reachIn] at hr; rw [hr] at hs; exact hs
  · intro hs; exact ⟨c, rfl, hs⟩

/-- **`ntmGuess` writes any chosen bitstring.** From `{running 0, t}` it reaches
    `{running 0, writeBitsRight g t}` in `|g|` steps. -/
theorem reachIn_ntmGuess_write (g : BitString) (t : Tape) :
    NTM.reachIn ntmGuess { state := MachineState.running 0, tape := t }
      { state := MachineState.running 0, tape := writeBitsRight g t } g.length := by
  induction g generalizing t with
  | nil => simp only [writeBitsRight, List.length_nil]; rfl
  | cons b g ih =>
      have hstep : NTM.reachIn ntmGuess { state := MachineState.running 0, tape := t }
          { state := MachineState.running 0, tape := (t.write (bitToSymbol b)).moveRight } 1 :=
        (reachIn_one ntmGuess _ _).mpr (stepRel_ntmGuess_bit b t)
      have htail := ih ((t.write (bitToSymbol b)).moveRight)
      have := reachIn_trans ntmGuess hstep htail
      simpa only [writeBitsRight, List.length_cons, Nat.add_comm 1 g.length] using this

/-- **`ntmGuess` can produce any certificate and accept.** From `{running 0, t}`
    it reaches a `halted accept` config after writing `g` (in `|g| + 1` steps). -/
theorem nReachAccept_ntmGuess (g : BitString) (t : Tape) :
    NTM.reachIn ntmGuess { state := MachineState.running 0, tape := t }
      { state := MachineState.halted HaltState.accept,
        tape := (writeBitsRight g t).write Symbol.blank } (g.length + 1) :=
  reachIn_trans ntmGuess (reachIn_ntmGuess_write g t)
    ((reachIn_one ntmGuess _ _).mpr (stepRel_ntmGuess_halt (writeBitsRight g t)))

/-- `ntmGuess` accepts every input (it can halt-accept immediately). -/
theorem nAccepts_ntmGuess (input : BitString) : nAccepts ntmGuess input :=
  ⟨1, _, (reachIn_one ntmGuess _ _).mpr (stepRel_ntmGuess_halt (initTape input)), rfl⟩

-- ============================================================================
-- Section 5: Verifier-phase bridge (the `M₂ = toNTM verify` half of NP=verifier)
-- ============================================================================

/-- An `nseq` right-phase "accepts from config" for a lifted deterministic verifier
    is exactly the verifier's `acceptsFromConfig`. -/
theorem reachAccept_toNTM_iff {n : Nat} (tm : TM n) (c : Config n) :
    (∃ k c', NTM.reachIn (TM.toNTM tm) c c' k ∧
        c'.state = MachineState.halted HaltState.accept) ↔
      acceptsFromConfig tm c := by
  constructor
  · rintro ⟨k, c', hreach, hacc⟩
    rw [reachIn_toNTM] at hreach
    exact ⟨k, by rw [← hreach]; exact hacc⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, steps tm c k, (reachIn_toNTM tm c _ k).mpr rfl, hk⟩

/-- **Verifier-phase bridge.** The `M₂`-phase obligation produced by `nAccepts_nseq`
    for `M₂ = toNTM tm` started on a tape `t` that is `TapeEquiv` to `initTape y`
    is exactly `accepts tm y`. This is the lemma that turns the `nseq`
    characterization into a statement about the verifier `tm` accepting
    `input ++ cert`. -/
theorem reachAccept_toNTM_TapeEquiv {n : Nat} (tm : TM n) {t : Tape} {y : BitString}
    (h : TapeEquiv t (initTape y)) :
    (∃ k c', NTM.reachIn (TM.toNTM tm)
        { state := MachineState.running tm.start, tape := t } c' k ∧
        c'.state = MachineState.halted HaltState.accept) ↔ accepts tm y := by
  rw [reachAccept_toNTM_iff]
  rw [accepts_iff_acceptsFromConfig]
  exact accepts_TapeEquiv tm (MachineState.running tm.start) h

/-- A trailing blank is invisible to `getAt` (list-side equivalence). -/
theorem listEquiv_append_blank (ss : List Symbol) :
    ListEquiv (ss ++ [Symbol.blank]) ss := by
  intro n
  induction ss generalizing n with
  | nil => cases n <;> rfl
  | cons a t ih => cases n with | zero => rfl | succ n => exact ih n

/-- **The culminating layout equivalence.** The tape produced by the M₁ layout
    machine — `⟨[blank], s, ss ++ [blank]⟩` (head back at position 0 after the
    mark/walk/guess/walk/erase/reposition sequence) — is `TapeEquiv` to
    `⟨[], s, ss⟩ = initTape` of the content `s :: ss = (input ++ cert) symbols`.
    This is the tape obligation `reachAccept_toNTM_TapeEquiv` consumes. -/
theorem layoutFinal_TapeEquiv (s : Symbol) (ss : List Symbol) :
    TapeEquiv { left := [Symbol.blank], head := s, right := ss ++ [Symbol.blank] }
              { left := [], head := s, right := ss } :=
  ⟨rfl, ListEquiv.blank_nil, listEquiv_append_blank ss⟩

/-- `initTape` of a non-empty bitstring in explicit zipper form. -/
theorem initTape_cons (b : Bit) (rest : BitString) :
    initTape (b :: rest) = { left := [], head := bitToSymbol b, right := rest.map bitToSymbol } :=
  rfl

-- ============================================================================
-- Section 6: The deterministic mark-prelude of the M₁ layout machine
-- ============================================================================

/-- A deterministic-TM run that halts-accept leaving a specific tape, running
    throughout (the form `seq_run_compose` composes). -/
def RunTo {n : Nat} (M : TM n) (t tout : Tape) : Prop :=
  ∃ N, steps M ⟨MachineState.running M.start, t⟩ N =
        ⟨MachineState.halted HaltState.accept, tout⟩ ∧
    ∀ i < N, ∃ q, (steps M ⟨MachineState.running M.start, t⟩ i).state = MachineState.running q

theorem RunTo.seq {n m : Nat} {M₁ : TM n} {M₂ : TM m} {t tmid tfin : Tape}
    (h1 : RunTo M₁ t tmid) (h2 : RunTo M₂ tmid tfin) : RunTo (PNP.TM.seq M₁ M₂) t tfin :=
  seq_run_compose M₁ M₂ t tmid tfin h1 h2

theorem RunTo.ofStep {n : Nat} (M : TM n) {t tout : Tape}
    (h : step M ⟨MachineState.running M.start, t⟩ =
          ⟨MachineState.halted HaltState.accept, tout⟩) : RunTo M t tout := by
  refine ⟨1, h, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨M.start, rfl⟩

/-- A `RunTo` is `RunBounded` by its own (witnessed) halt count — useful for fixed-size
    corner machines whose exact step count is irrelevant (absorbed into a constant later). -/
theorem runTo_runBounded {n : Nat} {M : TM n} {t tout : Tape} (h : RunTo M t tout) :
    ∃ B, RunBounded M t tout B := by
  obtain ⟨N, hhalt, hrun⟩ := h
  exact ⟨N, N, Nat.le_refl N, hhalt, hrun⟩

/-- **Mark-prelude**: place a `mark` just left of the input, then return the head
    to position 0. `seq moveLeftOnce (seq (writeAndHalt mark) moveRightOnce)`. -/
def markPrelude : TM (1 + (1 + 1)) :=
  PNP.TM.seq moveLeftOnce (PNP.TM.seq (writeAndHalt Symbol.mark Direction.stay) moveRightOnce)

/-- The mark-prelude turns `⟨[], b₀, rest⟩` (= `initTape` of nonempty input) into
    `⟨[mark], b₀, rest⟩` — the input unchanged, a `mark` sentinel at position −1,
    head back at position 0. -/
theorem markPrelude_run (b₀ : Symbol) (rest : List Symbol) :
    RunTo markPrelude { left := [], head := b₀, right := rest }
      { left := [Symbol.mark], head := b₀, right := rest } := by
  have hA : RunTo moveLeftOnce { left := [], head := b₀, right := rest }
      { left := [], head := Symbol.blank, right := b₀ :: rest } := by
    have h := RunTo.ofStep moveLeftOnce
      (step_moveLeftOnce { left := [], head := b₀, right := rest })
    simpa [Tape.moveLeft] using h
  have hB : RunTo (writeAndHalt Symbol.mark Direction.stay)
      { left := [], head := Symbol.blank, right := b₀ :: rest }
      { left := [], head := Symbol.mark, right := b₀ :: rest } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        { left := [], head := Symbol.blank, right := b₀ :: rest })
    simpa [applyMove, Tape.write] using h
  have hC : RunTo moveRightOnce
      { left := [], head := Symbol.mark, right := b₀ :: rest }
      { left := [Symbol.mark], head := b₀, right := rest } := by
    have h := RunTo.ofStep moveRightOnce
      (step_moveRightOnce { left := [], head := Symbol.mark, right := b₀ :: rest })
    simpa [Tape.moveRight] using h
  exact RunTo.seq hA (RunTo.seq hB hC)

/-- Run-form of `walkRightToBlank` over a `mark`-prefixed, blank-free input:
    from `⟨[mark], b₀, rest⟩` it walks past `b₀ :: rest` to the first blank,
    leaving `⟨(b₀ :: rest).reverse ++ [mark], blank, []⟩`. -/
theorem walkRightToBlank_run (b₀ : Symbol) (rest : List Symbol)
    (h_b₀ : b₀ ≠ Symbol.blank) (h_rest : ∀ s ∈ rest, s ≠ Symbol.blank) :
    RunTo walkRightToBlank { left := [Symbol.mark], head := b₀, right := rest }
      { left := rest.reverse ++ [b₀] ++ [Symbol.mark], head := Symbol.blank, right := [] } :=
  run_of_parts walkRightToBlank
    ⟨MachineState.running ⟨0, by omega⟩, { left := [Symbol.mark], head := b₀, right := rest }⟩
    (rest.length + 2) _
    (walkRightToBlank_acceptsAt rest h_b₀ h_rest)
    (walkRightToBlank_tape_at rest h_b₀ h_rest)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkRightToBlank_running_at i [Symbol.mark] rest b₀ h_b₀ h_rest (by omega)⟩)

/-- **Postlude**: from the post-guess tape (head on the trailing blank, a `mark`
    sentinel at position −1, content `s₀ :: ss` in between), walk left to the
    mark, erase it, and step right to position 0 — leaving `⟨[blank], s₀,
    ss ++ [blank]⟩`. `seq walkLeftToMark (seq (writeAndHalt blank) moveRightOnce)`. -/
def postlude : TM (1 + (1 + 1)) :=
  PNP.TM.seq walkLeftToMark
    (PNP.TM.seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce)

theorem postlude_run (s₀ : Symbol) (ss : List Symbol)
    (h_no_mark : ∀ s ∈ (s₀ :: ss), s ≠ Symbol.mark) :
    RunTo postlude
      { left := (s₀ :: ss).reverse ++ [Symbol.mark], head := Symbol.blank, right := [] }
      { left := [Symbol.blank], head := s₀, right := ss ++ [Symbol.blank] } := by
  have h_pre : ∀ s ∈ (s₀ :: ss).reverse, s ≠ Symbol.mark :=
    fun s hs => h_no_mark s (List.mem_reverse.mp hs)
  have hWalk : RunTo walkLeftToMark
      { left := (s₀ :: ss).reverse ++ [Symbol.mark], head := Symbol.blank, right := [] }
      { left := [], head := Symbol.mark, right := (s₀ :: ss) ++ [Symbol.blank] } := by
    have h := walkLeftToMark_run (s₀ :: ss).reverse [] Symbol.blank [] (by simp) h_pre
    rw [List.reverse_reverse] at h
    exact h
  have hErase : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := [], head := Symbol.mark, right := (s₀ :: ss) ++ [Symbol.blank] }
      { left := [], head := Symbol.blank, right := (s₀ :: ss) ++ [Symbol.blank] } :=
    RunTo.ofStep _ (step_writeAndHalt Symbol.blank Direction.stay _)
  have hMove : RunTo moveRightOnce
      { left := [], head := Symbol.blank, right := (s₀ :: ss) ++ [Symbol.blank] }
      { left := [Symbol.blank], head := s₀, right := ss ++ [Symbol.blank] } :=
    RunTo.ofStep _ (step_moveRightOnce _)
  exact RunTo.seq hWalk (RunTo.seq hErase hMove)

-- ============================================================================
-- Section 7: `ntmGuessBounded` — the BUDGET-CONSUMING certificate writer
--
-- The unbounded `ntmGuess` recognizes the WRONG language for the verifier→NTM
-- direction: it can guess an arbitrarily long certificate, so `nseq ntmGuess
-- verify` accepts `input` iff SOME cert (any length) is accepted by `verify`,
-- whereas `inNP_verifier` membership requires a cert of length ≤ `eval p |input|`.
-- See `doc/plan/30_bounded_np_construction.md` §0 for the concrete counterexample.
--
-- `ntmGuessBounded` fixes this: it writes a certificate bit ONLY when reading a
-- `mark` (a "budget" cell), overwriting it and moving right. So a contiguous
-- block of `k` budget marks bounds the guessed certificate to length `≤ k`.
-- Laying down exactly `k = eval p |input|` budget marks (the deterministic
-- arithmetic phase, plan 30 §4) is what enforces the certificate-length bound.
-- ============================================================================

/-- **Budget-consuming certificate writer.** Single-state NTM. Reading a `mark`
    (a budget cell) it may write a `0` or `1` certificate bit and move right
    (consuming the budget cell); from any cell it may instead halt-accept. A
    block of `k` budget marks therefore caps the guessed certificate at length
    `k`. The budget-free analogue is `ntmGuess`. -/
def ntmGuessBounded : NTM 1 where
  start := 0
  transition := fun _ s tr =>
    (s = Symbol.mark ∧
      (tr = { nextState := MachineState.running 0, write := Symbol.zero, move := Direction.right } ∨
       tr = { nextState := MachineState.running 0, write := Symbol.one,  move := Direction.right })) ∨
    tr = { nextState := MachineState.halted HaltState.accept, write := Symbol.blank,
           move := Direction.stay }

/-- One "consume a budget mark, guess bit `b`" step — available only when the head
    reads a `mark`. -/
theorem stepRel_ntmGuessBounded_bit (b : Bit) {t : Tape} (ht : t.head = Symbol.mark) :
    NTM.stepRel ntmGuessBounded { state := MachineState.running 0, tape := t }
      { state := MachineState.running 0, tape := (t.write (bitToSymbol b)).moveRight } := by
  rw [stepRel_running]
  refine ⟨{ nextState := MachineState.running 0, write := bitToSymbol b,
            move := Direction.right }, ?_, ?_⟩
  · show (t.read = Symbol.mark ∧ _) ∨ _
    refine Or.inl ⟨ht, ?_⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [applyMove]

/-- One "stop guessing" step: halt-accept (always available). -/
theorem stepRel_ntmGuessBounded_halt (t : Tape) :
    NTM.stepRel ntmGuessBounded { state := MachineState.running 0, tape := t }
      { state := MachineState.halted HaltState.accept, tape := t.write Symbol.blank } := by
  rw [stepRel_running]
  exact ⟨{ nextState := MachineState.halted HaltState.accept, write := Symbol.blank,
           move := Direction.stay }, Or.inr rfl, by simp only [applyMove]⟩

/-- **`ntmGuessBounded` writes any certificate that fits the budget.** From a tape
    `⟨L, mark, (mark)^m ++ tail⟩` whose head is a budget mark followed by `m` more
    budget marks (so `m + 1` budget cells), it can write any `g` with
    `|g| ≤ m + 1`, reaching `⟨writeBitsRight g …⟩` in `|g|` steps. The shared tape
    transformation `writeBitsRight` is the same as for the unbounded `ntmGuess`;
    only the availability of each bit-step (head must read a budget mark) differs,
    which is exactly the `|g| ≤ m + 1` hypothesis. -/
theorem reachIn_ntmGuessBounded_write :
    ∀ (g : BitString) (L tail : List Symbol) (m : Nat), g.length ≤ m + 1 →
      NTM.reachIn ntmGuessBounded
        { state := MachineState.running 0,
          tape := { left := L, head := Symbol.mark,
                    right := List.replicate m Symbol.mark ++ tail } }
        { state := MachineState.running 0,
          tape := writeBitsRight g
            { left := L, head := Symbol.mark,
              right := List.replicate m Symbol.mark ++ tail } }
        g.length := by
  intro g
  induction g with
  | nil => intro L tail m _; simp only [writeBitsRight, List.length_nil]; rfl
  | cons b g' ih =>
      intro L tail m h
      cases m with
      | zero =>
          cases g' with
          | cons c g'' =>
              exfalso; rw [List.length_cons, List.length_cons] at h; omega
          | nil =>
              simp only [writeBitsRight]
              exact (reachIn_one _ _ _).mpr (stepRel_ntmGuessBounded_bit b rfl)
      | succ m' =>
          -- Reshape the post-step tape: consuming the head mark exposes the
          -- remaining `(mark)^m' ++ tail` budget block.
          have hmove :
              (({ left := L, head := Symbol.mark,
                  right := List.replicate (m' + 1) Symbol.mark ++ tail } : Tape).write
                (bitToSymbol b)).moveRight
              = { left := bitToSymbol b :: L, head := Symbol.mark,
                  right := List.replicate m' Symbol.mark ++ tail } := by
            simp [Tape.write, Tape.moveRight, List.replicate_succ]
          have hbit : NTM.stepRel ntmGuessBounded
              { state := MachineState.running 0,
                tape := { left := L, head := Symbol.mark,
                          right := List.replicate (m' + 1) Symbol.mark ++ tail } }
              { state := MachineState.running 0,
                tape := { left := bitToSymbol b :: L, head := Symbol.mark,
                          right := List.replicate m' Symbol.mark ++ tail } } := by
            have hs := stepRel_ntmGuessBounded_bit b
              (t := { left := L, head := Symbol.mark,
                      right := List.replicate (m' + 1) Symbol.mark ++ tail }) rfl
            rwa [hmove] at hs
          have hreach1 := (reachIn_one ntmGuessBounded _ _).mpr hbit
          have hih := ih (bitToSymbol b :: L) tail m' (by
            rw [List.length_cons] at h; omega)
          have hcombined := reachIn_trans ntmGuessBounded hreach1 hih
          have htarget :
              writeBitsRight (b :: g')
                  { left := L, head := Symbol.mark,
                    right := List.replicate (m' + 1) Symbol.mark ++ tail }
                = writeBitsRight g'
                  { left := bitToSymbol b :: L, head := Symbol.mark,
                    right := List.replicate m' Symbol.mark ++ tail } := by
            simp only [writeBitsRight]; rw [hmove]
          have hlen : (b :: g').length = 1 + g'.length := by
            rw [List.length_cons]; omega
          rw [htarget, hlen]; exact hcombined

/-- **`ntmGuessBounded` can produce any budget-fitting certificate and accept.**
    From the budget tape it reaches a `halted accept` config after writing `g`
    (in `|g| + 1` steps), provided `|g| ≤ m + 1`. -/
theorem nReachAccept_ntmGuessBounded (g : BitString) (L tail : List Symbol) (m : Nat)
    (h : g.length ≤ m + 1) :
    NTM.reachIn ntmGuessBounded
      { state := MachineState.running 0,
        tape := { left := L, head := Symbol.mark,
                  right := List.replicate m Symbol.mark ++ tail } }
      { state := MachineState.halted HaltState.accept,
        tape := (writeBitsRight g
          { left := L, head := Symbol.mark,
            right := List.replicate m Symbol.mark ++ tail }).write Symbol.blank }
      (g.length + 1) :=
  reachIn_trans ntmGuessBounded (reachIn_ntmGuessBounded_write g L tail m h)
    ((reachIn_one ntmGuessBounded _ _).mpr (stepRel_ntmGuessBounded_halt _))

/-- **Closed form of the post-guess (halt) tape.** Writing `g` into a budget block
    `(mark)^(m+1)` then blanking the head (the `ntmGuessBounded` halt step) lands
    `g`'s symbols (reversed) on the left, the head blanked, and `m − |g|` budget
    marks remaining on the right. Bridges `nReachAccept_ntmGuessBounded` to
    `cleanupReposition_run` (which consumes exactly this shape). -/
theorem writeBitsRight_mark_block :
    ∀ (g : BitString) (L : List Symbol) (m : Nat), g.length ≤ m + 1 →
      (writeBitsRight g { left := L, head := Symbol.mark,
                          right := List.replicate m Symbol.mark }).write Symbol.blank
        = { left := (g.map bitToSymbol).reverse ++ L, head := Symbol.blank,
            right := List.replicate (m - g.length) Symbol.mark } := by
  intro g
  induction g with
  | nil => intro L m _; simp [writeBitsRight, Tape.write]
  | cons b g' ih =>
      intro L m h
      cases m with
      | zero =>
          cases g' with
          | cons c g'' => exfalso; rw [List.length_cons, List.length_cons] at h; omega
          | nil => simp [writeBitsRight, Tape.write, Tape.moveRight]
      | succ m' =>
          have hmove :
              (({ left := L, head := Symbol.mark,
                  right := List.replicate (m' + 1) Symbol.mark } : Tape).write
                (bitToSymbol b)).moveRight
              = { left := bitToSymbol b :: L, head := Symbol.mark,
                  right := List.replicate m' Symbol.mark } := by
            simp [Tape.write, Tape.moveRight, List.replicate_succ]
          rw [writeBitsRight, hmove, ih (bitToSymbol b :: L) m' (by rw [List.length_cons] at h; omega)]
          simp [List.map_cons, List.reverse_cons, List.append_assoc, List.length_cons,
            Nat.succ_sub_succ]

-- ============================================================================
-- Section 8: `eraseRightMarks` — deterministic erasure of a budget-mark block
--
-- After the bounded guess + halt, the tape is
-- `⟨content.reverse ++ [sentinel], blank, mark^r⟩` (the halt step blanks the
-- head; `r` budget marks remain to the right). `eraseRightMarks` walks right
-- overwriting `mark`→`blank` until it reads a `blank`, then halt-accepts. It is
-- the first stage of `cleanupReposition` (plan 30 §6 task 2).
-- ============================================================================

/-- Walk right overwriting each `mark` with `blank`; halt-accept on any non-`mark`. -/
def eraseRightMarks : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    match r with
    | Symbol.mark =>
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.blank, move := Direction.right }
    | Symbol.blank =>
        { nextState := MachineState.halted HaltState.accept
          write := Symbol.blank, move := Direction.stay }
    | Symbol.zero =>
        { nextState := MachineState.halted HaltState.accept
          write := Symbol.zero, move := Direction.stay }
    | Symbol.one =>
        { nextState := MachineState.halted HaltState.accept
          write := Symbol.one, move := Direction.stay }

/-- `eraseRightMarks` on a `mark`: blank it, move right, stay running. -/
theorem step_eraseRightMarks_mark (t : Tape) (h : t.head = Symbol.mark) :
    step eraseRightMarks { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := (t.write Symbol.blank).moveRight } := by
  unfold step
  simp only
  show (let tr := eraseRightMarks.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.mark from h]
  rfl

/-- `eraseRightMarks` on a `blank`: halt-accept, tape unchanged. -/
theorem step_eraseRightMarks_blank (t : Tape) (h : t.head = Symbol.blank) :
    step eraseRightMarks { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  show (let tr := eraseRightMarks.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.halted HaltState.accept, tape := t.write Symbol.blank } : Config 1) = _
  rw [show t.write Symbol.blank = t by rw [← h]; exact Tape.write_read t]

/-- Configuration after `i ≤ r` erase steps: `i` marks turned to blanks (pushed
    left), `r − i` budget marks remain, still running. -/
theorem eraseRightMarks_config_at (r : Nat) (L : List Symbol) :
    ∀ i, i ≤ r →
      steps eraseRightMarks
          { state := MachineState.running ⟨0, by omega⟩,
            tape := { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark } } i
        = { state := MachineState.running ⟨0, by omega⟩,
            tape := { left := List.replicate i Symbol.blank ++ L, head := Symbol.mark,
                      right := List.replicate (r - i) Symbol.mark } } := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
      intro hle
      rw [steps_succ, ih (by omega)]
      have hr : List.replicate (r - i) Symbol.mark
          = Symbol.mark :: List.replicate (r - (i + 1)) Symbol.mark := by
        rw [show r - i = (r - (i + 1)) + 1 from by omega, List.replicate_succ]
      rw [hr, step_eraseRightMarks_mark _ rfl]
      simp [Tape.write, Tape.moveRight, List.replicate_succ]

/-- **`eraseRightMarks` full run.** From `⟨L, mark, mark^r⟩` it halt-accepts at
    `⟨blank^(r+1) ++ L, blank, []⟩` (running throughout): all `r + 1` budget marks
    (head + right) are erased and pushed left as blanks. -/
theorem eraseRightMarks_run (r : Nat) (L : List Symbol) :
    RunTo eraseRightMarks
      { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark }
      { left := List.replicate (r + 1) Symbol.blank ++ L, head := Symbol.blank, right := [] } := by
  -- step count r: at the last budget mark, no marks remain on the right
  have hr : steps eraseRightMarks
      { state := MachineState.running ⟨0, by omega⟩,
        tape := { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark } } r
      = { state := MachineState.running ⟨0, by omega⟩,
          tape := { left := List.replicate r Symbol.blank ++ L, head := Symbol.mark, right := [] } } := by
    have := eraseRightMarks_config_at r L r (Nat.le_refl r)
    simpa using this
  -- step r+1: blank the last mark, move right onto the trailing blank
  have hrp1 : steps eraseRightMarks
      { state := MachineState.running ⟨0, by omega⟩,
        tape := { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark } } (r + 1)
      = { state := MachineState.running ⟨0, by omega⟩,
          tape := { left := List.replicate (r + 1) Symbol.blank ++ L, head := Symbol.blank, right := [] } } := by
    rw [steps_succ, hr, step_eraseRightMarks_mark _ rfl]
    simp [Tape.write, Tape.moveRight, List.replicate_succ]
  refine run_of_parts eraseRightMarks
    { state := MachineState.running ⟨0, by omega⟩,
      tape := { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark } }
    (r + 2) _ ?_ ?_ ?_
  · rw [show r + 2 = (r + 1) + 1 from rfl, steps_succ, hrp1, step_eraseRightMarks_blank _ rfl]
  · rw [show r + 2 = (r + 1) + 1 from rfl, steps_succ, hrp1, step_eraseRightMarks_blank _ rfl]
  · intro i hi
    rcases Nat.lt_or_ge i (r + 1) with hlt | hge
    · rw [eraseRightMarks_config_at r L i (by omega)]; exact ⟨_, rfl⟩
    · obtain rfl : i = r + 1 := by omega
      rw [hrp1]; exact ⟨_, rfl⟩

/-- `eraseRightMarks` on a `blank`-headed tape: halt immediately, unchanged (the
    `r = 0` budget case after the leading `moveRight`). -/
theorem eraseRightMarks_run_blank (L R : List Symbol) :
    RunTo eraseRightMarks { left := L, head := Symbol.blank, right := R }
      { left := L, head := Symbol.blank, right := R } :=
  RunTo.ofStep eraseRightMarks (step_eraseRightMarks_blank _ rfl)

/-- `blank^m ++ (blank :: Y) = blank^(m+1) ++ Y` (cons/snoc shuffle of a blank block). -/
theorem replicate_blank_cons_eq (m : Nat) (Y : List Symbol) :
    List.replicate m Symbol.blank ++ Symbol.blank :: Y
      = List.replicate (m + 1) Symbol.blank ++ Y := by
  have hrs : ∀ k, List.replicate k Symbol.blank ++ [Symbol.blank]
      = List.replicate (k + 1) Symbol.blank := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih =>
        show (Symbol.blank :: List.replicate n Symbol.blank) ++ [Symbol.blank]
            = Symbol.blank :: List.replicate (n + 1) Symbol.blank
        rw [List.cons_append, ih]
  rw [show Symbol.blank :: Y = [Symbol.blank] ++ Y from rfl, ← List.append_assoc, hrs m]

/-- **`seq moveRightOnce eraseRightMarks` run.** From a `blank`-headed tape with a
    `mark^r` block to the right (the post-guess shape, the head having been blanked
    by the guess halt), step right onto the block then erase it: lands at
    `⟨blank^(r+1) ++ X, blank, []⟩`. Handles `r = 0` (head already blank) uniformly. -/
theorem moveRightErase_run (r : Nat) (X : List Symbol) :
    RunTo (seq moveRightOnce eraseRightMarks)
      { left := X, head := Symbol.blank, right := List.replicate r Symbol.mark }
      { left := List.replicate (r + 1) Symbol.blank ++ X, head := Symbol.blank, right := [] } := by
  cases r with
  | zero =>
      have hMove : RunTo moveRightOnce
          { left := X, head := Symbol.blank, right := [] }
          { left := Symbol.blank :: X, head := Symbol.blank, right := [] } := by
        have h := RunTo.ofStep moveRightOnce
          (step_moveRightOnce { left := X, head := Symbol.blank, right := [] })
        simpa [Tape.moveRight] using h
      have hcomp := RunTo.seq hMove (eraseRightMarks_run_blank (Symbol.blank :: X) [])
      simpa using hcomp
  | succ r' =>
      have hMove : RunTo moveRightOnce
          { left := X, head := Symbol.blank, right := List.replicate (r' + 1) Symbol.mark }
          { left := Symbol.blank :: X, head := Symbol.mark, right := List.replicate r' Symbol.mark } := by
        have h := RunTo.ofStep moveRightOnce
          (step_moveRightOnce { left := X, head := Symbol.blank,
                                right := List.replicate (r' + 1) Symbol.mark })
        simpa [Tape.moveRight, List.replicate_succ] using h
      have hcomp := RunTo.seq hMove (eraseRightMarks_run r' (Symbol.blank :: X))
      rw [replicate_blank_cons_eq (r' + 1) X] at hcomp
      exact hcomp

-- ============================================================================
-- Section 9: `cleanupReposition` + the symbolic init-tape target
-- ============================================================================

/-- The "initial tape" of a symbol list (the symbolic image of `initTape`): head
    on the first symbol, rest to the right. `symInitTape (bits.map bitToSymbol)
    = initTape bits` (see `symInitTape_map`). -/
def symInitTape : List Symbol → Tape
  | []      => { left := [], head := Symbol.blank, right := [] }
  | s :: ss => { left := [], head := s, right := ss }

/-- `getAt` of an all-`blank` block is `blank` everywhere. -/
theorem getAt_replicate_blank : ∀ (k n : Nat),
    Tape.getAt (List.replicate k Symbol.blank) n = Symbol.blank
  | 0,     _     => rfl
  | _ + 1, 0     => rfl
  | k + 1, n + 1 => getAt_replicate_blank k n

/-- Trailing `blank`s are invisible to `getAt` (block version of
    `listEquiv_append_blank`). -/
theorem listEquiv_append_blanks : ∀ (xs : List Symbol) (k : Nat),
    ListEquiv (xs ++ List.replicate k Symbol.blank) xs
  | [],     k => by intro n; rw [List.nil_append, getAt_replicate_blank]; rfl
  | _ :: t, k => by
      intro n; cases n with
      | zero => rfl
      | succ n => exact listEquiv_append_blanks t k n

/-- Padding a content list with trailing `blank`s leaves its `symInitTape`
    unchanged up to `TapeEquiv`. -/
theorem symInitTape_append_blanks (content : List Symbol) (k : Nat) :
    TapeEquiv (symInitTape (content ++ List.replicate k Symbol.blank)) (symInitTape content) := by
  cases content with
  | nil =>
      rw [List.nil_append]
      cases k with
      | zero => exact TapeEquiv.refl _
      | succ k => exact ⟨rfl, ListEquiv.refl _, listEquiv_append_blanks [] k⟩
  | cons c cs => exact ⟨rfl, ListEquiv.refl _, listEquiv_append_blanks cs k⟩

/-- `symInitTape` on the symbol image of a bitstring is its `initTape`. -/
theorem symInitTape_map (bits : BitString) :
    symInitTape (bits.map bitToSymbol) = initTape bits := by
  cases bits with
  | nil => rfl
  | cons b rest => rfl

/-- **Cleanup + reposition.** Erase the trailing budget marks and walk back to
    position 0. `seq (seq moveRightOnce eraseRightMarks) postlude`. -/
def cleanupReposition : TM ((1 + 1) + (1 + (1 + 1))) :=
  seq (seq moveRightOnce eraseRightMarks) postlude

/-- **`cleanupReposition` run (to `TapeEquiv`).** From the post-guess tape
    `⟨content.reverse ++ [sentinel mark], blank, mark^r⟩` (content mark-free, e.g.
    `(input ++ cert)` bit-symbols) it halt-accepts at a tape `TapeEquiv` to
    `symInitTape content`. Composes `moveRightErase_run` with the existing
    `postlude_run` (the budget marks erased, the sentinel removed, head at 0). -/
theorem cleanupReposition_run (content : List Symbol) (r : Nat)
    (h_no_mark : ∀ s ∈ content, s ≠ Symbol.mark) :
    ∃ tout, RunTo cleanupReposition
        { left := content.reverse ++ [Symbol.mark], head := Symbol.blank,
          right := List.replicate r Symbol.mark } tout
      ∧ TapeEquiv tout (symInitTape content) := by
  -- Phase 1+2: step right onto the budget block and erase it.
  have hME := moveRightErase_run r (content.reverse ++ [Symbol.mark])
  -- The padded content (with the r+1 erased blanks) is non-empty.
  obtain ⟨s₀, ss, hpad⟩ :
      ∃ s₀ ss, content ++ List.replicate (r + 1) Symbol.blank = s₀ :: ss := by
    cases content with
    | nil => exact ⟨Symbol.blank, List.replicate r Symbol.blank, by
        rw [List.nil_append, List.replicate_succ]⟩
    | cons c cs => exact ⟨c, cs ++ List.replicate (r + 1) Symbol.blank, rfl⟩
  have hnm : ∀ s ∈ content ++ List.replicate (r + 1) Symbol.blank, s ≠ Symbol.mark := by
    intro s hs
    rw [List.mem_append] at hs
    rcases hs with hs | hs
    · exact h_no_mark s hs
    · rw [List.eq_of_mem_replicate hs]; decide
  -- Phase 3: the postlude on the padded layout.
  have hPost := postlude_run s₀ ss (by rw [← hpad]; exact hnm)
  have htin_eq : (s₀ :: ss).reverse ++ [Symbol.mark]
      = List.replicate (r + 1) Symbol.blank ++ (content.reverse ++ [Symbol.mark]) := by
    rw [← hpad, List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [htin_eq] at hPost
  refine ⟨_, RunTo.seq hME hPost, ?_⟩
  -- TapeEquiv ⟨[blank], s₀, ss ++ [blank]⟩ (symInitTape content)
  have key := symInitTape_append_blanks content (r + 1)
  rw [hpad] at key
  exact TapeEquiv.trans (layoutFinal_TapeEquiv s₀ ss) key

-- ============================================================================
-- Section 10: assembly — `boundedGuessCheck` + correctness `←`
--
-- The full verifier→NTM machine (plan 30 §2), parameterized over a
-- `measureAndBudget` machine `Mb` (the deterministic arithmetic phase, plan 30
-- §4, not built here). `nseq_reachAccept_of` generalizes `nAccepts_nseq_of` to an
-- arbitrary running start config, so the four phases chain by nesting it.
-- ============================================================================

/-- **Constructive `nseq` composition from an arbitrary running config.**
    Generalizes `nAccepts_nseq_of` (which fixes the start at `initConfig`): if
    `M₁` reaches `halted accept` leaving `t` from a running config `c`, and `M₂`
    accepts from `{running M₂.start, t}`, then `nseq M₁ M₂` reaches `halted accept`
    from `liftConfigLeft m c`. -/
theorem nseq_reachAccept_of {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (c : Config n) (t : Tape)
    (hc : ∃ q, c.state = MachineState.running q)
    (h1 : ∃ k, NTM.reachIn M₁ c { state := MachineState.halted HaltState.accept, tape := t } k)
    (h2 : ∃ k cf, NTM.reachIn M₂ { state := MachineState.running M₂.start, tape := t } cf k ∧
                  cf.state = MachineState.halted HaltState.accept) :
    ∃ k cf, NTM.reachIn (nseq M₁ M₂) (liftConfigLeft m c) cf k ∧
            cf.state = MachineState.halted HaltState.accept := by
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, cf, hk₂, hcf⟩ := h2
  obtain ⟨k', hreach1⟩ := reachIn_nseq_to_redirect M₁ M₂ t k₁ c hc hk₁
  have hreach2 := reachIn_nseq_right M₁ M₂
    { state := MachineState.running M₂.start, tape := t } k₂ cf hk₂
  have hstart : liftConfigRight n { state := MachineState.running M₂.start, tape := t }
      = { state := MachineState.running (liftFinRight n M₂.start), tape := t } := by
    simp only [liftConfigRight, liftStateRight]
  rw [hstart] at hreach2
  exact ⟨k' + k₂, liftConfigRight n cf, reachIn_trans (nseq M₁ M₂) hreach1 hreach2, by
    simp only [liftConfigRight, hcf, liftStateRight]⟩

-- ============================================================================
-- NTM dynamics respect `TapeEquiv`
--
-- The nondeterministic analog of `TM/TapeEquivStep.lean`. Lets a downstream NTM
-- (the guess/cleanup/verify phases) be reasoned about from a tape that is only
-- `TapeEquiv` to the canonical one — so the budget machine `Mb` need only reach
-- `budgetTapeFor B input` UP TO trailing blanks (dissolving the postlude's
-- exact-`right = []` trap; see doc/plan/33 §3c option 2).
-- ============================================================================

/-- **One NTM step respects `TapeEquiv`** (bisimulation). From configs with equal
    states and equivalent tapes, every successor of one is matched by a successor
    of the other with equal state and equivalent tape. -/
theorem stepRel_TapeEquiv {n : Nat} (ntm : NTM n) {c₁ c₂ c₁' : Config n}
    (hs : c₁.state = c₂.state) (ht : TapeEquiv c₁.tape c₂.tape)
    (hstep : NTM.stepRel ntm c₁ c₁') :
    ∃ c₂', NTM.stepRel ntm c₂ c₂' ∧
      c₁'.state = c₂'.state ∧ TapeEquiv c₁'.tape c₂'.tape := by
  obtain ⟨s₁, tp₁⟩ := c₁
  obtain ⟨s₂, tp₂⟩ := c₂
  simp only at hs ht
  subst hs
  cases s₁ with
  | halted hh =>
      have hc1' : c₁' = { state := MachineState.halted hh, tape := tp₁ } := hstep
      exact ⟨{ state := MachineState.halted hh, tape := tp₂ }, rfl,
             by rw [hc1'], by rw [hc1']; exact ht⟩
  | running q =>
      obtain ⟨tr, htr, hc1'⟩ := hstep
      have hr : tp₁.read = tp₂.read := ht.1
      refine ⟨{ state := tr.nextState, tape := applyMove (tp₂.write tr.write) tr.move },
        ⟨tr, by rw [← hr]; exact htr, rfl⟩, ?_, ?_⟩
      · rw [hc1']
      · rw [hc1']; exact applyMove_TapeEquiv (write_TapeEquiv ht _) _

/-- **`reachIn` respects `TapeEquiv`.** A `k`-step path from one tape is matched,
    step for step, by a `k`-step path from an equivalent tape, ending in an
    equal-state, equivalent-tape config. -/
theorem reachIn_TapeEquiv {n : Nat} (ntm : NTM n) (s : MachineState n) {t₁ t₂ : Tape}
    (ht : TapeEquiv t₁ t₂) (cf : Config n) (k : Nat)
    (h : NTM.reachIn ntm { state := s, tape := t₁ } cf k) :
    ∃ cf', NTM.reachIn ntm { state := s, tape := t₂ } cf' k ∧
      cf.state = cf'.state ∧ TapeEquiv cf.tape cf'.tape := by
  induction k generalizing cf with
  | zero =>
      have : cf = { state := s, tape := t₁ } := h
      exact ⟨{ state := s, tape := t₂ }, rfl, by rw [this], by rw [this]; exact ht⟩
  | succ k ih =>
      obtain ⟨c'', hreach, hstep⟩ := h
      obtain ⟨c2'', hreach2, hst2, htp2⟩ := ih c'' hreach
      obtain ⟨cf', hstepf, hstf, htpf⟩ := stepRel_TapeEquiv ntm hst2 htp2 hstep
      exact ⟨cf', ⟨c2'', hreach2, hstepf⟩, hstf, htpf⟩

/-- **NTM acceptance from a config is `TapeEquiv`-invariant.** The form consumed
    when swapping `Mb`'s exact output for any `TapeEquiv` representative. -/
theorem nReachAccept_TapeEquiv {n : Nat} (ntm : NTM n) (s : MachineState n) {t₁ t₂ : Tape}
    (ht : TapeEquiv t₁ t₂) :
    (∃ k cf, NTM.reachIn ntm { state := s, tape := t₁ } cf k ∧
        cf.state = MachineState.halted HaltState.accept) ↔
    (∃ k cf, NTM.reachIn ntm { state := s, tape := t₂ } cf k ∧
        cf.state = MachineState.halted HaltState.accept) := by
  constructor
  · rintro ⟨k, cf, hr, hacc⟩
    obtain ⟨cf', hr', hst, _⟩ := reachIn_TapeEquiv ntm s ht cf k hr
    exact ⟨k, cf', hr', by rw [← hst]; exact hacc⟩
  · rintro ⟨k, cf, hr, hacc⟩
    obtain ⟨cf', hr', hst, _⟩ := reachIn_TapeEquiv ntm s ht.symm cf k hr
    exact ⟨k, cf', hr', by rw [← hst]; exact hacc⟩

/-- **The bounded verifier→NTM machine** (plan 30 §2): measure & lay the budget
    block (`Mb`), nondeterministically guess a budget-bounded certificate, clean
    up & reposition, then run the verifier `tm`. -/
def boundedGuessCheck {Nb N : Nat} (Mb : TM Nb) (tm : TM N) :=
  nseq (TM.toNTM Mb)
    (nseq ntmGuessBounded
      (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))

/-- **Correctness, construction direction (`←`).** If the measure machine `Mb`
    lays the budget block `⟨input.reverse ++ [mark], mark, mark^m⟩` from
    `initTape input`, and some certificate `cert` with `|cert| ≤ m + 1` makes the
    verifier `tm` accept `input ++ cert`, then `boundedGuessCheck Mb tm` accepts
    `input`. (The full `↔` and the exact-budget `m + 1 = eval p |input|`
    bookkeeping for the `→` direction are plan-30 tasks 4–6.) -/
theorem boundedGuessCheck_accepts_of {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input : BitString) (m : Nat) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : TapeEquiv tf
      { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate m Symbol.mark })
    (cert : BitString) (hfit : cert.length ≤ m + 1)
    (hacc : accepts tm (input ++ cert)) :
    nAccepts (boundedGuessCheck Mb tm) input := by
  -- Post-guess (clean) tape: cert + input bits reversed on the left, head blanked,
  -- the unused budget marks on the right.
  have hpg : (writeBitsRight cert
        { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
          right := List.replicate m Symbol.mark }).write Symbol.blank
      = { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
          head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } := by
    rw [writeBitsRight_mark_block cert ((input.map bitToSymbol).reverse ++ [Symbol.mark]) m hfit]
    congr 1
    rw [List.map_append, List.reverse_append, List.append_assoc]
  -- Certificate/input bit-symbols are mark-free.
  have hmarkfree : ∀ s ∈ (input ++ cert).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs
    rw [List.mem_map] at hs
    obtain ⟨b, _, rfl⟩ := hs
    cases b <;> decide
  -- Phase 3 (cleanup): reach a tape `TapeEquiv` to `initTape (input ++ cert)`.
  obtain ⟨tout, hRunClean, hTE⟩ :=
    cleanupReposition_run ((input ++ cert).map bitToSymbol) (m - cert.length) hmarkfree
  have hTapeEq : TapeEquiv tout (initTape (input ++ cert)) := by
    rw [← symInitTape_map (input ++ cert)]; exact hTE
  -- Phase 4 (verify).
  have hVerify : ∃ k cf, NTM.reachIn (TM.toNTM tm)
      { state := MachineState.running tm.start, tape := tout } cf k ∧
      cf.state = MachineState.halted HaltState.accept :=
    (reachAccept_toNTM_TapeEquiv tm hTapeEq).mpr hacc
  -- Phase 3 as a `reachIn` of the lifted deterministic machine.
  obtain ⟨Nc, hNc, _⟩ := hRunClean
  have hClean : ∃ k, NTM.reachIn (TM.toNTM cleanupReposition)
      { state := MachineState.running cleanupReposition.start,
        tape := { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                  head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
      { state := MachineState.halted HaltState.accept, tape := tout } k :=
    ⟨Nc, (reachIn_toNTM cleanupReposition _ _ Nc).mpr hNc.symm⟩
  -- Phase 2 (guess).
  have hGuess : ∃ k, NTM.reachIn ntmGuessBounded
      { state := MachineState.running 0,
        tape := { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                  right := List.replicate m Symbol.mark } }
      { state := MachineState.halted HaltState.accept,
        tape := { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                  head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
      k := by
    have h := nReachAccept_ntmGuessBounded cert
      ((input.map bitToSymbol).reverse ++ [Symbol.mark]) [] m hfit
    rw [List.append_nil] at h
    rw [hpg] at h
    exact ⟨cert.length + 1, h⟩
  -- Phase 1 (measure) as a `reachIn` — to `Mb`'s exact output `tf`.
  obtain ⟨Nm, hNm, _⟩ := hMb
  have hMeasure : ∃ k, NTM.reachIn (TM.toNTM Mb) (NTM.initConfig (TM.toNTM Mb) input)
      { state := MachineState.halted HaltState.accept, tape := tf } k :=
    ⟨Nm, (reachIn_toNTM Mb _ _ Nm).mpr (by exact hNm.symm)⟩
  -- Chain the four phases via `nseq_reachAccept_of` (inner → outer).
  have hRest2 := nseq_reachAccept_of (TM.toNTM cleanupReposition) (TM.toNTM tm)
    { state := MachineState.running cleanupReposition.start,
      tape := { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
    tout ⟨_, rfl⟩ hClean hVerify
  have hRest1 := nseq_reachAccept_of ntmGuessBounded
    (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
    { state := MachineState.running 0,
      tape := { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                right := List.replicate m Symbol.mark } }
    { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
      head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark }
    ⟨_, rfl⟩ hGuess hRest2
  -- Transport the rest's run from the canonical budget tape back to `Mb`'s output `tf`.
  replace hRest1 := (nReachAccept_TapeEquiv _ _ hTEb).mpr hRest1
  have hTop := nseq_reachAccept_of (TM.toNTM Mb)
    (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
    (NTM.initConfig (TM.toNTM Mb) input) tf
    ⟨_, rfl⟩ hMeasure hRest1
  exact hTop

-- ============================================================================
-- Section 11: bounded-guess INVERSE (toward correctness `→`, plan 30 task 4)
-- ============================================================================

/-- **Single-step reflection of `ntmGuessBounded`.** Any step from `{running 0, t}`
    is either a bit-write (only possible when the head reads a `mark`) or a
    halt-accept (always available). -/
theorem stepRel_ntmGuessBounded_inv {t : Tape} {c' : Config 1}
    (h : NTM.stepRel ntmGuessBounded { state := MachineState.running 0, tape := t } c') :
    (t.head = Symbol.mark ∧
       (c' = { state := MachineState.running 0, tape := (t.write Symbol.zero).moveRight } ∨
        c' = { state := MachineState.running 0, tape := (t.write Symbol.one).moveRight })) ∨
    c' = { state := MachineState.halted HaltState.accept, tape := t.write Symbol.blank } := by
  rw [stepRel_running] at h
  obtain ⟨tr, htr, hc'⟩ := h
  rcases htr with ⟨hmark, hbit⟩ | hhalt
  · refine Or.inl ⟨hmark, ?_⟩
    rcases hbit with h0 | h1
    · exact Or.inl (by rw [hc', h0]; simp only [applyMove])
    · exact Or.inr (by rw [hc', h1]; simp only [applyMove])
  · exact Or.inr (by rw [hc', hhalt]; simp only [applyMove])

/-- **Run classification of `ntmGuessBounded` from a budget block.** Every config
    reachable from `⟨L, mark, mark^m⟩` is one of: (running, head on a remaining
    budget mark) having written `cert` with `|cert| + j = m`; (running, budget
    exhausted) with `|cert| = m + 1`; or (halted) with `|cert| ≤ m + 1` and tape
    `(writeBitsRight cert …).write blank`. The certificate length is `≤ m + 1` in
    every case — this is what bounds the guess. -/
theorem reachIn_ntmGuessBounded_class (L : List Symbol) (m : Nat) :
    ∀ (k : Nat) (c' : Config 1),
      NTM.reachIn ntmGuessBounded
        { state := MachineState.running 0,
          tape := { left := L, head := Symbol.mark, right := List.replicate m Symbol.mark } } c' k →
      (∃ (cert : BitString) (j : Nat), cert.length + j = m ∧
         c' = { state := MachineState.running 0,
                tape := { left := (cert.map bitToSymbol).reverse ++ L, head := Symbol.mark,
                          right := List.replicate j Symbol.mark } }) ∨
      (∃ cert : BitString, cert.length = m + 1 ∧
         c' = { state := MachineState.running 0,
                tape := { left := (cert.map bitToSymbol).reverse ++ L, head := Symbol.blank,
                          right := [] } }) ∨
      (∃ cert : BitString, cert.length ≤ m + 1 ∧
         c' = { state := MachineState.halted HaltState.accept,
                tape := (writeBitsRight cert
                  { left := L, head := Symbol.mark,
                    right := List.replicate m Symbol.mark }).write Symbol.blank }) := by
  intro k
  induction k with
  | zero =>
      intro c' hr; simp only [NTM.reachIn] at hr; subst hr
      exact Or.inl ⟨[], m, by simp, by simp⟩
  | succ k ih =>
      intro c' hr
      obtain ⟨c'', hrk, hstep⟩ := hr
      rcases ih c'' hrk with hMark | hBlank | hHalt
      · obtain ⟨cert, j, hlen, hc''⟩ := hMark
        subst hc''
        rcases stepRel_ntmGuessBounded_inv hstep with ⟨_, hbit⟩ | hhalt
        · rcases hbit with h0 | h1
          · cases j with
            | succ j' =>
                refine Or.inl ⟨cert ++ [false], j', by
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
                rw [h0]
                simp [Tape.write, Tape.moveRight, List.replicate_succ, List.map_append,
                  List.reverse_append, bitToSymbol]
            | zero =>
                refine Or.inr (Or.inl ⟨cert ++ [false], by
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩)
                rw [h0]
                simp [Tape.write, Tape.moveRight, List.map_append, List.reverse_append, bitToSymbol]
          · cases j with
            | succ j' =>
                refine Or.inl ⟨cert ++ [true], j', by
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
                rw [h1]
                simp [Tape.write, Tape.moveRight, List.replicate_succ, List.map_append,
                  List.reverse_append, bitToSymbol]
            | zero =>
                refine Or.inr (Or.inl ⟨cert ++ [true], by
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩)
                rw [h1]
                simp [Tape.write, Tape.moveRight, List.map_append, List.reverse_append, bitToSymbol]
        · refine Or.inr (Or.inr ⟨cert, by omega, ?_⟩)
          rw [hhalt, writeBitsRight_mark_block cert L m (by omega)]
          simp only [Tape.write]
          rw [show j = m - cert.length from by omega]
      · obtain ⟨cert, hlen, hc''⟩ := hBlank
        subst hc''
        rcases stepRel_ntmGuessBounded_inv hstep with ⟨hmark, _⟩ | hhalt
        · simp at hmark
        · refine Or.inr (Or.inr ⟨cert, by omega, ?_⟩)
          rw [hhalt, writeBitsRight_mark_block cert L m (by omega)]
          rw [show m - cert.length = 0 from by omega]
          simp [Tape.write]
      · obtain ⟨cert, hlen, hc''⟩ := hHalt
        refine Or.inr (Or.inr ⟨cert, hlen, ?_⟩)
        rw [stepRel_halted ntmGuessBounded ⟨HaltState.accept, by rw [hc'']⟩ hstep, hc'']

/-- **Halt inverse.** Any accepting run of `ntmGuessBounded` from the budget block
    `⟨L, mark, mark^m⟩` wrote some certificate `cert` with `|cert| ≤ m + 1`, and
    the final tape is exactly the post-guess tape for that `cert`. -/
theorem reachIn_ntmGuessBounded_halt_inv (L : List Symbol) (m : Nat) (tf : Tape) (k : Nat)
    (h : NTM.reachIn ntmGuessBounded
      { state := MachineState.running 0,
        tape := { left := L, head := Symbol.mark, right := List.replicate m Symbol.mark } }
      { state := MachineState.halted HaltState.accept, tape := tf } k) :
    ∃ cert : BitString, cert.length ≤ m + 1 ∧
      tf = (writeBitsRight cert
        { left := L, head := Symbol.mark, right := List.replicate m Symbol.mark }).write Symbol.blank := by
  rcases reachIn_ntmGuessBounded_class L m k _ h with hMark | hBlank | hHalt
  · obtain ⟨_, _, _, heq⟩ := hMark; simp at heq
  · obtain ⟨_, _, heq⟩ := hBlank; simp at heq
  · obtain ⟨cert, hlen, heq⟩ := hHalt
    exact ⟨cert, hlen, congrArg Config.tape heq⟩

/-- **Deterministic halt tape is unique.** If `M` (deterministic) has a `RunTo`
    to `tout` from `t`, then any halt-accept config it reaches from `t` leaves
    exactly `tout`. -/
theorem RunTo_halt_tape_unique {n : Nat} {M : TM n} {t tout t1 : Tape} {k : Nat}
    (hrun : RunTo M t tout)
    (hk : steps M { state := MachineState.running M.start, tape := t } k
          = { state := MachineState.halted HaltState.accept, tape := t1 }) :
    t1 = tout := by
  obtain ⟨Nr, hN, _⟩ := hrun
  have hfix : ∀ (cc : Config n) (j : Nat), cc.IsHalted → steps M cc j = cc := by
    intro cc j hcc
    induction j with
    | zero => rfl
    | succ j ih => rw [steps_succ, ih, halted_stays hcc]
  have e1 : steps M { state := MachineState.running M.start, tape := t } (k + Nr)
      = { state := MachineState.halted HaltState.accept, tape := t1 } := by
    rw [steps_add, hk, hfix _ Nr ⟨HaltState.accept, rfl⟩]
  have e2 : steps M { state := MachineState.running M.start, tape := t } (Nr + k)
      = { state := MachineState.halted HaltState.accept, tape := tout } := by
    rw [steps_add, hN, hfix _ k ⟨HaltState.accept, rfl⟩]
  rw [Nat.add_comm, e1] at e2
  exact congrArg Config.tape e2

/-- **Decomposition (`→`) from an arbitrary running config.** Generalizes
    `nAccepts_nseq_imp` (which fixes the start at `initConfig`): if `nseq M₁ M₂`
    reaches `halted accept` from `liftConfigLeft m c₀`, then `M₁` reached
    `halted accept` leaving some tape `t` and `M₂` accepts from
    `{running M₂.start, t}`. -/
theorem nseq_reachAccept_imp {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (c₀ : Config n)
    (hc₀ : ∃ q, c₀.state = MachineState.running q)
    (h : ∃ k cf, NTM.reachIn (nseq M₁ M₂) (liftConfigLeft m c₀) cf k ∧
                 cf.state = MachineState.halted HaltState.accept) :
    ∃ t, (∃ k₁, NTM.reachIn M₁ c₀ { state := MachineState.halted HaltState.accept, tape := t } k₁) ∧
         (∃ k₂ c₂, NTM.reachIn M₂ { state := MachineState.running M₂.start, tape := t } c₂ k₂ ∧
            c₂.state = MachineState.halted HaltState.accept) := by
  obtain ⟨k, c_acc, hreach, hacc⟩ := h
  rcases reachIn_nseq_left_class M₁ M₂ c₀ hc₀ k c_acc hreach with hL | hLR | hLrej
  · obtain ⟨c₁, _, ⟨q, hq⟩, hc⟩ := hL
    rw [hc, liftConfigLeft_running m hq] at hacc; simp at hacc
  · obtain ⟨t, c₂, hk₁, ⟨k₂, hrM₂⟩, hc⟩ := hLR
    rw [hc] at hacc
    have hc₂acc : c₂.state = MachineState.halted HaltState.accept := by
      have hs : liftStateRight n c₂.state = MachineState.halted HaltState.accept := by
        simpa only [liftConfigRight] using hacc
      cases hcs : c₂.state with
      | running q => rw [hcs] at hs; simp [liftStateRight] at hs
      | halted hh => rw [hcs] at hs; simp only [liftStateRight] at hs
                     rw [MachineState.halted.inj hs]
    exact ⟨t, hk₁, k₂, c₂, hrM₂, hc₂acc⟩
  · obtain ⟨c₁, _, _, hc⟩ := hLrej
    rw [hc] at hacc; simp at hacc

-- ============================================================================
-- Section 11.5: unary-arithmetic foundations (plan 31 / plan-30 task 6)
--
-- Bottom-up building blocks for `unaryMul` (on-tape unary multiplication, the
-- arithmetic core that instantiates `m + 1 = eval p |input|`). See
-- `doc/plan/31_unaryMul.md`. First gadget: append one tally symbol.
-- ============================================================================

/-- **General `walkRightToBlank` run-form.** From any config whose head and right
    side are blank-free, walk right to the first (trailing) blank, leaving the
    walked content reversed onto the left. Packages the
    `acceptsAt`/`tape_at`/`running_at` triple via `run_of_parts`. -/
theorem walkRightToBlank_run_gen (left right : List Symbol) (head : Symbol)
    (h_head : head ≠ Symbol.blank) (h_right : ∀ s ∈ right, s ≠ Symbol.blank) :
    RunTo walkRightToBlank { left := left, head := head, right := right }
      { left := right.reverse ++ [head] ++ left, head := Symbol.blank, right := [] } :=
  run_of_parts walkRightToBlank
    ⟨MachineState.running ⟨0, by omega⟩, { left := left, head := head, right := right }⟩
    (right.length + 2) _
    (walkRightToBlank_acceptsAt right h_head h_right)
    (walkRightToBlank_tape_at right h_head h_right)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkRightToBlank_running_at i left right head h_head h_right (by omega)⟩)

/-- **Append one tally symbol.** `seq walkRightToBlank (writeAndHalt one stay)`:
    walk to the trailing blank past a blank-free unary block and write a `one`,
    growing the block by one. The atomic increment of the multiply's output
    accumulator (plan 31 §2 sub-gadget 1). -/
def appendOneRight : TM (1 + 1) :=
  PNP.TM.seq walkRightToBlank (writeAndHalt Symbol.one Direction.stay)

theorem appendOneRight_run (left right : List Symbol) (head : Symbol)
    (h_head : head ≠ Symbol.blank) (h_right : ∀ s ∈ right, s ≠ Symbol.blank) :
    RunTo appendOneRight { left := left, head := head, right := right }
      { left := right.reverse ++ [head] ++ left, head := Symbol.one, right := [] } := by
  have h2 : RunTo (writeAndHalt Symbol.one Direction.stay)
      { left := right.reverse ++ [head] ++ left, head := Symbol.blank, right := [] }
      { left := right.reverse ++ [head] ++ left, head := Symbol.one, right := [] } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        { left := right.reverse ++ [head] ++ left, head := Symbol.blank, right := [] })
    simpa [applyMove, Tape.write] using h
  exact RunTo.seq (walkRightToBlank_run_gen left right head h_head h_right) h2

/-- **Clean unary-block layer** (no trailing separator). Unlike `addCOnes` (which appends
    a `mark`), `layOnes c` lays `c + 1` `one`s growing rightward and leaves the head ON the
    rightmost `one` with an empty right — the budget-prelude / empty-input block-source that
    `flipOnesToMarkLeft` then relabels with NO leftover separator mark. Built by iterating
    `appendOneRight`; size depends on `c`, hence `Σ n, TM n`. -/
def layOnes : Nat → Σ n, TM n
  | 0 => ⟨_, writeAndHalt Symbol.one Direction.stay⟩
  | c + 1 => ⟨_, PNP.TM.seq (layOnes c).2 appendOneRight⟩

theorem layOnes_run (c : Nat) (left : List Symbol) :
    RunTo (layOnes c).2 { left := left, head := Symbol.blank, right := [] }
      { left := List.replicate c Symbol.one ++ left, head := Symbol.one, right := [] } := by
  induction c generalizing left with
  | zero =>
      have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
        (step_writeAndHalt Symbol.one Direction.stay
          { left := left, head := Symbol.blank, right := [] })
      simpa [applyMove, Tape.write] using h
  | succ c ih =>
      show RunTo (PNP.TM.seq (layOnes c).2 appendOneRight) _ _
      have h_app := appendOneRight_run (List.replicate c Symbol.one ++ left) [] Symbol.one
        (by decide) (by simp)
      rw [show ([] : List Symbol).reverse ++ [Symbol.one] ++ (List.replicate c Symbol.one ++ left)
            = List.replicate (c + 1) Symbol.one ++ left from by
            rw [List.reverse_nil, List.nil_append, List.singleton_append,
                List.replicate_succ, List.cons_append]] at h_app
      exact RunTo.seq (ih left) h_app

/-- **General `walkLeftToNonblank` run-form.** From a `blank`-headed config with
    `K` blanks then a non-blank `firstNonblank` to the left, walk left over the
    blanks and stop on `firstNonblank` (the consumed-cell skip used by the
    multiply's inner-loop return; plan 31 §2 sub-gadget 3). -/
theorem walkLeftToNonblank_run_gen (K : Nat) (firstNonblank : Symbol)
    (rest right : List Symbol) (h : firstNonblank ≠ Symbol.blank) :
    RunTo walkLeftToNonblank
      { left := List.replicate K Symbol.blank ++ [firstNonblank] ++ rest,
        head := Symbol.blank, right := right }
      { left := rest, head := firstNonblank,
        right := List.replicate (K + 1) Symbol.blank ++ right } :=
  run_of_parts walkLeftToNonblank
    ⟨MachineState.running ⟨0, by omega⟩,
      { left := List.replicate K Symbol.blank ++ [firstNonblank] ++ rest,
        head := Symbol.blank, right := right }⟩
    (K + 2) _
    (walkLeftToNonblank_acceptsAt K firstNonblank rest h)
    (walkLeftToNonblank_tape_at K firstNonblank rest h)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkLeftToNonblank_running_at i right K firstNonblank rest h (by omega)⟩)

/-- Snoc onto a unary block: `aⁿ ++ [a] = aⁿ⁺¹`. -/
theorem replicate_snoc {α : Type} (a : α) (n : Nat) :
    List.replicate n a ++ [a] = List.replicate (n + 1) a := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, ← List.replicate_succ]

/-- Concatenate two unary blocks: `aᵐ ++ aⁿ = aᵐ⁺ⁿ`. -/
theorem replicate_append_replicate {α : Type} (a : α) (m n : Nat) :
    List.replicate m a ++ List.replicate n a = List.replicate (m + n) a := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, ih, replicate_snoc]; rfl

/-- **`rest5`**: the 5 gadgets after the leading `writeAndHalt blank stay` of the
    inner-copy body — skip the consumed blanks to `mark_R`, cross `out` to its
    trailing blank, append a `one`, walk back to `mark_R`, step left onto the
    consumed-blank region. From the blank-headed post-consume tape it reaches the
    blank-headed tape just left of `mark_R`, with `out` grown by one. (Uniform over
    the certificate count.) -/
def rest5 : TM (1 + (1 + (1 + (1 + 1)))) :=
  PNP.TM.seq walkRightToMark
    (PNP.TM.seq walkRightToBlank
      (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay)
        (PNP.TM.seq walkLeftToMark moveLeftOnce)))

theorem rest5_run (j c out : Nat) (Lc : List Symbol) :
    RunTo rest5
      { left := List.replicate j Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate c Symbol.blank ++ (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.blank,
        right := Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
  -- step 2: walk right over the consumed blanks to mark_R
  have h2 : RunTo walkRightToMark
      { left := List.replicate j Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.mark, right := List.replicate out Symbol.one } := by
    have h := walkRightToMark_run (List.replicate j Symbol.one ++ Symbol.mark :: Lc)
      (List.replicate c Symbol.blank) Symbol.blank (List.replicate out Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rwa [List.reverse_replicate] at h
  -- step 3: walk right (skipping mark_R + out) to out's trailing blank
  have h3 := walkRightToBlank_run_gen
    (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc))
    (List.replicate out Symbol.one) Symbol.mark (by decide)
    (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
  simp only [List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append] at h3
  -- step 4: append a one to out
  have h4 : RunTo (writeAndHalt Symbol.one Direction.stay)
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc)),
        head := Symbol.blank, right := [] }
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc)),
        head := Symbol.one, right := [] } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc)),
          head := Symbol.blank, right := [] })
    simpa [applyMove, Tape.write] using h
  -- step 5: walk left back to mark_R
  have h5 := walkLeftToMark_run (List.replicate out Symbol.one) ([] : List Symbol) Symbol.one
    (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc))
    (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
  rw [List.reverse_replicate, replicate_snoc] at h5
  -- step 6: step left onto the consumed-blank region
  have h6 : RunTo moveLeftOnce
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.mark, right := List.replicate (out + 1) Symbol.one }
      { left := List.replicate c Symbol.blank ++ (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
    have heq : Tape.moveLeft
          { left := List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
            head := Symbol.mark, right := List.replicate (out + 1) Symbol.one }
        = { left := List.replicate c Symbol.blank ++ (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
            head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
      rw [replicate_blank_cons_eq]
      simp [Tape.moveLeft, List.replicate_succ, List.cons_append]
    have h := RunTo.ofStep moveLeftOnce
      (step_moveLeftOnce
        { left := List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
          head := Symbol.mark, right := List.replicate (out + 1) Symbol.one })
    rw [heq] at h
    exact h
  exact RunTo.seq h2 (RunTo.seq h3 (RunTo.seq h4 (RunTo.seq h5 h6)))

/-- **`rest5` step bound (§4e/L1).** The `rest5` composite (walk-to-mark · walk-to-blank ·
    append-one · walk-back · step-left) halt-accepts in `≤ c + 2·out + 8` steps — linear in the gap
    `c` and the output length `out`. Mirrors `rest5_run` with the `walk*_runBounded` leaves
    (`CounterPrependerSteps`) and `seq_runBounded_compose`. -/
theorem rest5_runBounded (j c out : Nat) (Lc : List Symbol) {B : Nat} (hB : c + 2 * out + 8 ≤ B) :
    RunBounded rest5
      { left := List.replicate j Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate c Symbol.blank ++ (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.blank,
        right := Symbol.mark :: List.replicate (out + 1) Symbol.one } B := by
  have h2 : RunBounded walkRightToMark
      { left := List.replicate j Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.mark, right := List.replicate out Symbol.one } (c + 2) := by
    have h := walkRightToMark_runBounded (List.replicate j Symbol.one ++ Symbol.mark :: Lc)
      (List.replicate c Symbol.blank) Symbol.blank (List.replicate out Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
      (B := c + 2) (by simp)
    rwa [List.reverse_replicate] at h
  have h3 : RunBounded walkRightToBlank
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.mark, right := List.replicate out Symbol.one }
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc)),
        head := Symbol.blank, right := [] } (out + 2) := by
    have h := walkRightToBlank_runBounded
      (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc))
      (List.replicate out Symbol.one) Symbol.mark (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := out + 2) (by simp)
    simpa [List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append] using h
  have h4 : RunBounded (writeAndHalt Symbol.one Direction.stay)
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc)),
        head := Symbol.blank, right := [] }
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc)),
        head := Symbol.one, right := [] } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.one Direction.stay _) (Nat.le_refl 1)
  have h5 : RunBounded walkLeftToMark
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc)),
        head := Symbol.one, right := [] }
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.mark, right := List.replicate (out + 1) Symbol.one } (out + 2) := by
    have h := walkLeftToMark_runBounded (List.replicate out Symbol.one) ([] : List Symbol) Symbol.one
      (List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc))
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := out + 2) (by simp)
    rwa [List.reverse_replicate, replicate_snoc] at h
  have h6 : RunBounded moveLeftOnce
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.mark, right := List.replicate (out + 1) Symbol.one }
      { left := List.replicate c Symbol.blank ++ (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate c Symbol.blank ++ Symbol.blank :: (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
            head := Symbol.mark, right := List.replicate (out + 1) Symbol.one }
        = { left := List.replicate c Symbol.blank ++ (List.replicate j Symbol.one ++ Symbol.mark :: Lc),
            head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
      rw [replicate_blank_cons_eq]
      simp [Tape.moveLeft, List.replicate_succ, List.cons_append]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have hc := seq_runBounded_compose walkRightToMark
    (PNP.TM.seq walkRightToBlank (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay)
      (PNP.TM.seq walkLeftToMark moveLeftOnce))) _ _ _ (c + 2)
    ((out + 2) + (1 + ((out + 2) + 1))) h2
    (seq_runBounded_compose walkRightToBlank _ _ _ _ (out + 2) (1 + ((out + 2) + 1)) h3
      (seq_runBounded_compose (writeAndHalt Symbol.one Direction.stay) _ _ _ _ 1 ((out + 2) + 1) h4
        (seq_runBounded_compose walkLeftToMark moveLeftOnce _ _ _ (out + 2) 1 h5 h6)))
  exact runBounded_mono (by omega) hc

/-- **`rest5_runBounded` generalized to an arbitrary left tail `L`** (§4e/L1). `rest5` only walks
    RIGHT, carrying `L` verbatim, so the `≤ c + 2·out + 8` bound is independent of `L`. Needed for the
    gappy `compactBody` (whose left is `gapLeftPairs`, not `one^j ++ mark::Lc`). -/
theorem rest5_runBounded_gen (L : List Symbol) (c out : Nat) {B : Nat} (hB : c + 2 * out + 8 ≤ B) :
    RunBounded rest5
      { left := L, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate c Symbol.blank ++ L, head := Symbol.blank,
        right := Symbol.mark :: List.replicate (out + 1) Symbol.one } B := by
  have h2 : RunBounded walkRightToMark
      { left := L, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: L,
        head := Symbol.mark, right := List.replicate out Symbol.one } (c + 2) := by
    have h := walkRightToMark_runBounded L
      (List.replicate c Symbol.blank) Symbol.blank (List.replicate out Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
      (B := c + 2) (by simp)
    rwa [List.reverse_replicate] at h
  have h3 : RunBounded walkRightToBlank
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: L,
        head := Symbol.mark, right := List.replicate out Symbol.one }
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: L),
        head := Symbol.blank, right := [] } (out + 2) := by
    have h := walkRightToBlank_runBounded
      (List.replicate c Symbol.blank ++ Symbol.blank :: L)
      (List.replicate out Symbol.one) Symbol.mark (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := out + 2) (by simp)
    simpa [List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append] using h
  have h4 : RunBounded (writeAndHalt Symbol.one Direction.stay)
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: L),
        head := Symbol.blank, right := [] }
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: L),
        head := Symbol.one, right := [] } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.one Direction.stay _) (Nat.le_refl 1)
  have h5 : RunBounded walkLeftToMark
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: L),
        head := Symbol.one, right := [] }
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: L,
        head := Symbol.mark, right := List.replicate (out + 1) Symbol.one } (out + 2) := by
    have h := walkLeftToMark_runBounded (List.replicate out Symbol.one) ([] : List Symbol) Symbol.one
      (List.replicate c Symbol.blank ++ Symbol.blank :: L)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := out + 2) (by simp)
    rwa [List.reverse_replicate, replicate_snoc] at h
  have h6 : RunBounded moveLeftOnce
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: L,
        head := Symbol.mark, right := List.replicate (out + 1) Symbol.one }
      { left := List.replicate c Symbol.blank ++ L,
        head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate c Symbol.blank ++ Symbol.blank :: L,
            head := Symbol.mark, right := List.replicate (out + 1) Symbol.one }
        = { left := List.replicate c Symbol.blank ++ L,
            head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
      rw [replicate_blank_cons_eq]
      simp [Tape.moveLeft, List.replicate_succ, List.cons_append]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have hc := seq_runBounded_compose walkRightToMark
    (PNP.TM.seq walkRightToBlank (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay)
      (PNP.TM.seq walkLeftToMark moveLeftOnce))) _ _ _ (c + 2)
    ((out + 2) + (1 + ((out + 2) + 1))) h2
    (seq_runBounded_compose walkRightToBlank _ _ _ _ (out + 2) (1 + ((out + 2) + 1)) h3
      (seq_runBounded_compose (writeAndHalt Symbol.one Direction.stay) _ _ _ _ 1 ((out + 2) + 1) h4
        (seq_runBounded_compose walkLeftToMark moveLeftOnce _ _ _ (out + 2) 1 h5 h6)))
  exact runBounded_mono (by omega) hc

/-- **`rest5_run` generalized to an arbitrary left tail `L`.** `rest5` only walks
    RIGHT (to `mark_R`, across `out`, append, back to `mark_R`, step left onto the
    consumed blanks); it carries the left `L` verbatim, prepending the `c` consumed
    blanks. Needed for `compactGap`, whose gappy source has a `blank`-headed left (not
    `one^j ++ mark::Lc`). `rest5_run` is the special case `L = one^j ++ mark::Lc`. -/
theorem rest5_run_gen (L : List Symbol) (c out : Nat) :
    RunTo rest5
      { left := L, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate c Symbol.blank ++ L, head := Symbol.blank,
        right := Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
  have h2 : RunTo walkRightToMark
      { left := L, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: L,
        head := Symbol.mark, right := List.replicate out Symbol.one } := by
    have h := walkRightToMark_run L
      (List.replicate c Symbol.blank) Symbol.blank (List.replicate out Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rwa [List.reverse_replicate] at h
  have h3 := walkRightToBlank_run_gen
    (List.replicate c Symbol.blank ++ Symbol.blank :: L)
    (List.replicate out Symbol.one) Symbol.mark (by decide)
    (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
  simp only [List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append] at h3
  have h4 : RunTo (writeAndHalt Symbol.one Direction.stay)
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: L),
        head := Symbol.blank, right := [] }
      { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: L),
        head := Symbol.one, right := [] } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        { left := List.replicate out Symbol.one ++ Symbol.mark :: (List.replicate c Symbol.blank ++ Symbol.blank :: L),
          head := Symbol.blank, right := [] })
    simpa [applyMove, Tape.write] using h
  have h5 := walkLeftToMark_run (List.replicate out Symbol.one) ([] : List Symbol) Symbol.one
    (List.replicate c Symbol.blank ++ Symbol.blank :: L)
    (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
  rw [List.reverse_replicate, replicate_snoc] at h5
  have h6 : RunTo moveLeftOnce
      { left := List.replicate c Symbol.blank ++ Symbol.blank :: L,
        head := Symbol.mark, right := List.replicate (out + 1) Symbol.one }
      { left := List.replicate c Symbol.blank ++ L,
        head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
    have heq : Tape.moveLeft
          { left := List.replicate c Symbol.blank ++ Symbol.blank :: L,
            head := Symbol.mark, right := List.replicate (out + 1) Symbol.one }
        = { left := List.replicate c Symbol.blank ++ L,
            head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
      rw [replicate_blank_cons_eq]
      simp [Tape.moveLeft, List.replicate_succ, List.cons_append]
    have h := RunTo.ofStep moveLeftOnce
      (step_moveLeftOnce
        { left := List.replicate c Symbol.blank ++ Symbol.blank :: L,
          head := Symbol.mark, right := List.replicate (out + 1) Symbol.one })
    rw [heq] at h
    exact h
  exact RunTo.seq h2 (RunTo.seq h3 (RunTo.seq h4 (RunTo.seq h5 h6)))

/-- **Inner-copy body** (flat: leading 1-step `writeAndHalt blank stay`, so
    `seq_state_ne_start_after_one` applies for the loop's no-exit clause). One
    iteration consumes the head `b`-`one` (copying it to `out`) and walks left to
    the next unconsumed `b`-`one` (or `mark_L`). -/
def innerCopyBody : TM (1 + ((1 + (1 + (1 + (1 + 1)))) + 1)) :=
  PNP.TM.seq (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq rest5 walkLeftToNonblank)

/-- **`innerCopyBody` step bound (§4e/L1).** One copy iteration (`writeAndHalt · rest5 ·
    walkLeftToNonblank`) halt-accepts in `≤ 2c + 2·out + 11` steps — linear in the gap `c` and the
    output length `out`. The per-iteration bound the `innerCopy` loop sum will use. -/
theorem innerCopyBody_runBounded_step (n c out : Nat) (Lc : List Symbol) {B : Nat}
    (hB : 2 * c + 2 * out + 11 ≤ B) :
    RunBounded innerCopyBody
      { left := List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate n Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate (c + 1) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } B := by
  have h1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have h2 := rest5_runBounded (n + 1) c out Lc (Nat.le_refl (c + 2 * out + 8))
  have h3 : RunBounded walkLeftToNonblank
      { left := List.replicate c Symbol.blank ++ (List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one }
      { left := List.replicate n Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate (c + 1) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } (c + 2) := by
    have h := walkLeftToNonblank_runBounded (Symbol.mark :: List.replicate (out + 1) Symbol.one)
      c Symbol.one (List.replicate n Symbol.one ++ Symbol.mark :: Lc) (by decide) (B := c + 2) (by simp)
    rw [show List.replicate c Symbol.blank ++ [Symbol.one] ++ (List.replicate n Symbol.one ++ Symbol.mark :: Lc)
          = List.replicate c Symbol.blank ++ (List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc) from by
        rw [List.append_assoc]; simp [List.replicate_succ]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq rest5 walkLeftToNonblank) _ _ _ 1 ((c + 2 * out + 8) + (c + 2)) h1
    (seq_runBounded_compose rest5 walkLeftToNonblank _ _ _ (c + 2 * out + 8) (c + 2) h2 h3)
  exact runBounded_mono (by omega) hc

/-- **`innerCopyBody` last-iteration bound (§4e/L1).** The exit iteration (head on the last `b`-one,
    only `mark_L` above) halt-accepts in `≤ 2c + 2·out + 11` steps — same bound as the step case
    (`j = 0`, `fnb = mark_L`). -/
theorem innerCopyBody_runBounded_last (c out : Nat) (Lc : List Symbol) {B : Nat}
    (hB : 2 * c + 2 * out + 11 ≤ B) :
    RunBounded innerCopyBody
      { left := Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c + 1) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } B := by
  have h1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have h2 : RunBounded rest5
      { left := Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate c Symbol.blank ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := Symbol.mark :: List.replicate (out + 1) Symbol.one } (c + 2 * out + 8) := by
    have h := rest5_runBounded 0 c out Lc (Nat.le_refl _)
    simpa using h
  have h3 : RunBounded walkLeftToNonblank
      { left := List.replicate c Symbol.blank ++ Symbol.mark :: Lc,
        head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c + 1) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } (c + 2) := by
    have h := walkLeftToNonblank_runBounded (Symbol.mark :: List.replicate (out + 1) Symbol.one)
      c Symbol.mark Lc (by decide) (B := c + 2) (by simp)
    rw [show List.replicate c Symbol.blank ++ [Symbol.mark] ++ Lc
          = List.replicate c Symbol.blank ++ Symbol.mark :: Lc from by
        rw [List.append_assoc, List.singleton_append]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq rest5 walkLeftToNonblank) _ _ _ 1 ((c + 2 * out + 8) + (c + 2)) h1
    (seq_runBounded_compose rest5 walkLeftToNonblank _ _ _ (c + 2 * out + 8) (c + 2) h2 h3)
  exact runBounded_mono (by omega) hc

/-- Blank the head `b`-`one` (stay): the leading step of `innerCopyBody`. -/
theorem innerCopyBody_h1 (j c out : Nat) (Lc : List Symbol) :
    RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate j Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate j Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one } := by
  have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
    (step_writeAndHalt Symbol.blank Direction.stay
      { left := List.replicate j Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one })
  simpa [applyMove, Tape.write] using h

/-- **Inner-copy body, recursive step.** `inv (n+1) → inv n` with
    `inv k c out = ⟨one^k ++ mark :: Lc, one, blank^c ++ mark :: one^out⟩`. -/
theorem innerCopyBody_run_step (n c out : Nat) (Lc : List Symbol) :
    RunTo innerCopyBody
      { left := List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := List.replicate n Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate (c + 1) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
  have hr5 := rest5_run (n + 1) c out Lc
  have htleft : List.replicate c Symbol.blank ++ (List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc)
      = List.replicate c Symbol.blank ++ [Symbol.one] ++ (List.replicate n Symbol.one ++ Symbol.mark :: Lc) := by
    simp [List.replicate_succ, List.append_assoc]
  rw [htleft] at hr5
  exact RunTo.seq (innerCopyBody_h1 (n + 1) c out Lc) (RunTo.seq hr5
    (walkLeftToNonblank_run_gen c Symbol.one (List.replicate n Symbol.one ++ Symbol.mark :: Lc)
      (Symbol.mark :: List.replicate (out + 1) Symbol.one) (by decide)))

/-- **Inner-copy body, last step.** From the final `b`-`one` (only `mark_L` above),
    one iteration consumes it and lands on `mark_L` (the loop-exit symbol). -/
theorem innerCopyBody_run_last (c out : Nat) (Lc : List Symbol) :
    RunTo innerCopyBody
      { left := Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c + 1) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
  have hr5 := rest5_run 0 c out Lc
  have htleft : List.replicate c Symbol.blank ++ (List.replicate 0 Symbol.one ++ Symbol.mark :: Lc)
      = List.replicate c Symbol.blank ++ [Symbol.mark] ++ Lc := by
    simp [List.append_assoc]
  rw [htleft] at hr5
  simp only [List.replicate, List.nil_append] at hr5
  have h1 := innerCopyBody_h1 0 c out Lc
  simp only [List.replicate, List.nil_append] at h1
  exact RunTo.seq h1 (RunTo.seq hr5
    (walkLeftToNonblank_run_gen c Symbol.mark Lc
      (Symbol.mark :: List.replicate (out + 1) Symbol.one) (by decide)))

/-- **Inner-copy body never re-enters its start reading `mark`.** From any tape
    with head `≠ mark`, the body is at `body.start` only at step 0 (where the head
    is not `mark`) and never afterward (its leading gadget is the 1-step
    `writeAndHalt blank stay`, so `seq_state_ne_start_after_one` applies). This is
    the loop's no-exit clause. -/
theorem innerCopyBody_noexit (t : Tape) (h_head : t.head ≠ Symbol.mark) (i : Nat) :
    ¬((steps innerCopyBody ⟨MachineState.running innerCopyBody.start, t⟩ i).state
        = MachineState.running innerCopyBody.start ∧
      (steps innerCopyBody ⟨MachineState.running innerCopyBody.start, t⟩ i).tape.read = Symbol.mark) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact seq_state_ne_start_after_one (writeAndHalt Symbol.blank Direction.stay)
        (PNP.TM.seq rest5 walkLeftToNonblank) t
        (congrArg Config.state (step_writeAndHalt Symbol.blank Direction.stay t)) k hstate

/-- `innerCopyBody_run_step` packaged for `loop_with_exit` (halt at `N+1`, running
    for `i ≤ N`, never re-hits the start reading `mark`). -/
theorem innerCopyBody_running_step (n c out : Nat) (Lc : List Symbol) :
    ∃ N, steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩
        (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          { left := List.replicate n Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate (c + 1) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one }⟩
    ∧ (∀ i ≤ N, ∃ q, (steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).state
        = MachineState.running innerCopyBody.start ∧
      (steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := List.replicate (n + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := innerCopyBody_run_step n c out Lc
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => innerCopyBody_noexit _ (by simp) i⟩

/-- `innerCopyBody_run_last` packaged for `loop_with_exit`. -/
theorem innerCopyBody_running_last (c out : Nat) (Lc : List Symbol) :
    ∃ N, steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩
        (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          { left := Lc, head := Symbol.mark,
            right := List.replicate (c + 1) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one }⟩
    ∧ (∀ i ≤ N, ∃ q, (steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).state
        = MachineState.running innerCopyBody.start ∧
      (steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := innerCopyBody_run_last c out Lc
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => innerCopyBody_noexit _ (by simp) i⟩

/-- **The inner copy loop.** Copies the whole `b`-block into `out`, consuming `b`,
    exiting on `mark_L`. -/
def innerCopy : TM (1 + ((1 + (1 + (1 + (1 + 1)))) + 1)) :=
  loop_with_exit innerCopyBody Symbol.mark

/-- **`innerCopy` full run.** From the head on the rightmost `b`-`one` with `N` more
    above (i.e. `N + 1` `b`-`one`s to copy), the loop consumes all of them, growing
    `out` by `N + 1`, and exits on `mark_L`. By induction on `N` (one body iteration
    per `b`-`one`). -/
theorem innerCopy_run (N c0 out0 : Nat) (Lc : List Symbol) :
    ∃ M, steps innerCopy
        ⟨MachineState.running innerCopyBody.start,
          { left := List.replicate N Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩ M
      = ⟨MachineState.halted HaltState.accept,
          { left := Lc, head := Symbol.mark,
            right := List.replicate (c0 + N + 1) Symbol.blank ++
              Symbol.mark :: List.replicate (out0 + N + 1) Symbol.one }⟩ := by
  induction N generalizing c0 out0 with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := innerCopyBody_running_last c0 out0 Lc
      refine ⟨(N' + 1) + 1, ?_⟩
      unfold innerCopy
      simp only [List.replicate, List.nil_append]
      rw [steps_add, loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      exact step_loop_with_exit_exit innerCopyBody Symbol.mark _ rfl
  | succ N ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := innerCopyBody_running_step N c0 out0 Lc
      obtain ⟨M, hM⟩ := ih (c0 + 1) (out0 + 1)
      refine ⟨(N' + 1) + M, ?_⟩
      unfold innerCopy
      rw [steps_add, loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      rw [show c0 + (N + 1) + 1 = (c0 + 1) + N + 1 from by omega,
          show out0 + (N + 1) + 1 = (out0 + 1) + N + 1 from by omega]
      exact hM

/-- **`innerCopy` as a `RunTo`** (halt *and* running-throughout). Same transform as
    `innerCopy_run`, but with the running invariant the outer loop needs to compose
    it via `RunTo.seq`. Proof mirrors `innerCopy_run`, threading the running clause
    through `loop_with_exit_running_single` (cf. `phase1Loop_running`). -/
theorem innerCopy_runTo (N c0 out0 : Nat) (Lc : List Symbol) :
    RunTo innerCopy
      { left := List.replicate N Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c0 + N + 1) Symbol.blank ++
          Symbol.mark :: List.replicate (out0 + N + 1) Symbol.one } := by
  induction N generalizing c0 out0 with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := innerCopyBody_running_last c0 out0 Lc
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit innerCopyBody Symbol.mark)
              ⟨MachineState.running innerCopyBody.start,
                { left := List.replicate 0 Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
                  right := List.replicate c0 Symbol.blank ++
                    Symbol.mark :: List.replicate out0 Symbol.one }⟩ ((N' + 1) + 1)
            = ⟨MachineState.halted HaltState.accept,
                { left := Lc, head := Symbol.mark,
                  right := List.replicate (c0 + 0 + 1) Symbol.blank ++
                    Symbol.mark :: List.replicate (out0 + 0 + 1) Symbol.one }⟩
        simp only [List.replicate, List.nil_append]
        rw [steps_add, loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit innerCopyBody Symbol.mark _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit innerCopyBody Symbol.mark)
            ⟨MachineState.running innerCopyBody.start,
              { left := List.replicate 0 Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
                right := List.replicate c0 Symbol.blank ++
                  Symbol.mark :: List.replicate out0 Symbol.one }⟩ i).state
            = MachineState.running q
        simp only [List.replicate, List.nil_append]
        exact loop_with_exit_running_single innerCopyBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | succ N ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := innerCopyBody_running_step N c0 out0 Lc
      obtain ⟨M, hMhalt, hMrun⟩ := ih (c0 + 1) (out0 + 1)
      have h_iter : steps (loop_with_exit innerCopyBody Symbol.mark)
          ⟨MachineState.running innerCopyBody.start,
            { left := List.replicate (N + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
              right := List.replicate c0 Symbol.blank ++
                Symbol.mark :: List.replicate out0 Symbol.one }⟩ (N' + 1)
          = ⟨MachineState.running innerCopyBody.start,
              { left := List.replicate N Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
                right := List.replicate (c0 + 1) Symbol.blank ++
                  Symbol.mark :: List.replicate (out0 + 1) Symbol.one }⟩ := by
        rw [loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + M, ?_, ?_⟩
      · show steps (loop_with_exit innerCopyBody Symbol.mark)
              ⟨MachineState.running innerCopyBody.start,
                { left := List.replicate (N + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
                  right := List.replicate c0 Symbol.blank ++
                    Symbol.mark :: List.replicate out0 Symbol.one }⟩ ((N' + 1) + M)
            = ⟨MachineState.halted HaltState.accept,
                { left := Lc, head := Symbol.mark,
                  right := List.replicate (c0 + (N + 1) + 1) Symbol.blank ++
                    Symbol.mark :: List.replicate (out0 + (N + 1) + 1) Symbol.one }⟩
        rw [steps_add, h_iter,
            show c0 + (N + 1) + 1 = (c0 + 1) + N + 1 from by omega,
            show out0 + (N + 1) + 1 = (out0 + 1) + N + 1 from by omega]
        exact hMhalt
      · intro i hi
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · show ∃ q, (steps (loop_with_exit innerCopyBody Symbol.mark)
              ⟨MachineState.running innerCopyBody.start,
                { left := List.replicate (N + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
                  right := List.replicate c0 Symbol.blank ++
                    Symbol.mark :: List.replicate out0 Symbol.one }⟩ i).state
              = MachineState.running q
          exact loop_with_exit_running_single innerCopyBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          show ∃ q, (steps (loop_with_exit innerCopyBody Symbol.mark)
              ⟨MachineState.running innerCopyBody.start,
                { left := List.replicate (N + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
                  right := List.replicate c0 Symbol.blank ++
                    Symbol.mark :: List.replicate out0 Symbol.one }⟩ ((N' + 1) + i')).state
              = MachineState.running q
          rw [steps_add, h_iter]
          exact hMrun i' (by omega)

/-- **`innerCopy` step bound (§4e/L1) — first full loop bound.** Copying `N+1` `b`-ones (gap `c0`,
    output `out0`) halt-accepts in `≤ (N+1)·(2c0+2out0+4N+11) + 1` steps — `O(N² + N·(c0+out0))`,
    one body iteration per `b`-one (each `≤ 2c+2out+11`, `c`/`out` growing by 1 per step). Reuses
    `innerCopy_runTo`'s running clause via `runBounded_of_run_halted`; only a halt-only bound
    induction (mirror of `innerCopy_run`) is needed. -/
theorem innerCopy_runBounded (N c0 out0 : Nat) (Lc : List Symbol) :
    RunBounded innerCopy
      { left := List.replicate N Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c0 + N + 1) Symbol.blank ++
          Symbol.mark :: List.replicate (out0 + N + 1) Symbol.one }
      ((N + 1) * (2 * c0 + 2 * out0 + 4 * N + 11) + 1) := by
  have hbound : ∃ M, M ≤ (N + 1) * (2 * c0 + 2 * out0 + 4 * N + 11) + 1 ∧
      steps innerCopy
        ⟨MachineState.running innerCopyBody.start,
          { left := List.replicate N Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
            right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩ M
      = ⟨MachineState.halted HaltState.accept,
          { left := Lc, head := Symbol.mark,
            right := List.replicate (c0 + N + 1) Symbol.blank ++
              Symbol.mark :: List.replicate (out0 + N + 1) Symbol.one }⟩ := by
    induction N generalizing c0 out0 with
    | zero =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := innerCopyBody_running_last c0 out0 Lc
        have hcount : N' + 1 ≤ 2 * c0 + 2 * out0 + 11 :=
          run_count_le_runBounded innerCopyBody
            (innerCopyBody_runBounded_last c0 out0 Lc (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        refine ⟨(N' + 1) + 1, by omega, ?_⟩
        unfold innerCopy
        simp only [List.replicate, List.nil_append]
        rw [steps_add, loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit innerCopyBody Symbol.mark _ rfl
    | succ N ih =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := innerCopyBody_running_step N c0 out0 Lc
        have hcount : N' + 1 ≤ 2 * c0 + 2 * out0 + 11 :=
          run_count_le_runBounded innerCopyBody
            (innerCopyBody_runBounded_step N c0 out0 Lc (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        obtain ⟨M, hMle, hM⟩ := ih (c0 + 1) (out0 + 1)
        refine ⟨(N' + 1) + M, ?_, ?_⟩
        · have hmul : (N + 1 + 1) * (2 * c0 + 2 * out0 + 4 * (N + 1) + 11)
              = (N + 1) * (2 * (c0 + 1) + 2 * (out0 + 1) + 4 * N + 11)
                + (2 * (c0 + 1) + 2 * (out0 + 1) + 4 * N + 11) := by
            rw [show 2 * c0 + 2 * out0 + 4 * (N + 1) + 11
                  = 2 * (c0 + 1) + 2 * (out0 + 1) + 4 * N + 11 from by omega, Nat.add_one_mul]
          rw [hmul]; omega
        · unfold innerCopy
          rw [steps_add, loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
                hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
          rw [show c0 + (N + 1) + 1 = (c0 + 1) + N + 1 from by omega,
              show out0 + (N + 1) + 1 = (out0 + 1) + N + 1 from by omega]
          exact hM
  obtain ⟨M, hMle, hMcfg⟩ := hbound
  exact runBounded_of_run_halted innerCopy _ _ _ (innerCopy_runTo N c0 out0 Lc)
    (steps_accept_mono innerCopy _ hMle (congrArg Config.state hMcfg))

-- ============================================================================
-- §11.5 (reset pass): restore the consumed `b`-block after an inner copy
-- ============================================================================

/-- Prepend one *same-state* step to a `RunTo` of the same machine: if the first
    step leaves the head running at `M.start` with tape `t'`, splice it before a
    `RunTo M t' tout`. Used to drive the 1-state self-loop `flipBlanksToOne`. -/
theorem RunTo.consStep {n : Nat} (M : TM n) {t t' tout : Tape}
    (h : step M ⟨MachineState.running M.start, t⟩ = ⟨MachineState.running M.start, t'⟩)
    (hrun : RunTo M t' tout) : RunTo M t tout := by
  obtain ⟨N, hN, hrunN⟩ := hrun
  refine ⟨N + 1, ?_, ?_⟩
  · rw [show N + 1 = 1 + N from by omega, steps_add]
    show steps M (step M ⟨MachineState.running M.start, t⟩) N = _
    rw [h]; exact hN
  · intro i hi
    cases i with
    | zero => exact ⟨M.start, rfl⟩
    | succ j =>
        rw [show j + 1 = 1 + j from by omega, steps_add]
        show ∃ q, (steps M (step M ⟨MachineState.running M.start, t⟩) j).state
            = MachineState.running q
        rw [h]; exact hrunN j (by omega)

/-- **`RunBounded` analog of `RunTo.consStep`.** Prepend a same-start self-loop step to a
    `RunBounded`, paying `+1` on the bound. -/
theorem runBounded_consStep {n : Nat} (M : TM n) {t t' tout : Tape} {B : Nat}
    (h : step M ⟨MachineState.running M.start, t⟩ = ⟨MachineState.running M.start, t'⟩)
    (hrun : RunBounded M t' tout B) : RunBounded M t tout (B + 1) := by
  obtain ⟨N, hN, hcfg, hrunN⟩ := hrun
  refine ⟨N + 1, by omega, ?_, ?_⟩
  · rw [show N + 1 = 1 + N from by omega, steps_add]
    show steps M (step M ⟨MachineState.running M.start, t⟩) N = _
    rw [h]; exact hcfg
  · intro i hi
    cases i with
    | zero => exact ⟨M.start, rfl⟩
    | succ j =>
        rw [show j + 1 = 1 + j from by omega, steps_add]
        show ∃ q, (steps M (step M ⟨MachineState.running M.start, t⟩) j).state
            = MachineState.running q
        rw [h]; exact hrunN j (by omega)

/-- **Reset gadget** (1-state): on `blank` write `one` and move right; on any other
    symbol halt-accept (stay). Run from just right of `mark_L` over the consumed
    `b`-block (a run of `blank`s left by `innerCopy`), it flips them back to `one`s,
    halting on `mark_R`. Restores `b` for the next outer iteration. -/
def flipBlanksToOne : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.blank => { nextState := MachineState.running ⟨0, by omega⟩,
                        write := Symbol.one, move := Direction.right }
    | s => { nextState := MachineState.halted HaltState.accept,
             write := s, move := Direction.stay }

/-- `flipBlanksToOne` at `blank`: write `one`, move right, stay running. -/
theorem step_flipBlanksToOne_blank (left r : List Symbol) :
    step flipBlanksToOne
        { state := MachineState.running ⟨0, by omega⟩, tape := ⟨left, Symbol.blank, r⟩ } =
      { state := MachineState.running ⟨0, by omega⟩,
        tape := (⟨left, Symbol.one, r⟩ : Tape).moveRight } := by
  unfold step; simp only
  show (let tr := flipBlanksToOne.transition ⟨0, by omega⟩ (⟨left, Symbol.blank, r⟩ : Tape).read
        ({ state := tr.nextState,
           tape := applyMove ((⟨left, Symbol.blank, r⟩ : Tape).write tr.write) tr.move } : Config 1)) = _
  show ({ state := MachineState.running ⟨0, by omega⟩,
          tape := applyMove ((⟨left, Symbol.blank, r⟩ : Tape).write Symbol.one) Direction.right }
            : Config 1) = _
  rfl

/-- `flipBlanksToOne` at `mark`: halt-accept, stay. -/
theorem step_flipBlanksToOne_mark (t : Tape) (h : t.head = Symbol.mark) :
    step flipBlanksToOne
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := flipBlanksToOne.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 1) = _
  have h_write : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- **Reset pass run.** From the first consumed blank (head on `blank`, then `n`
    more blanks, then `mark_R`), `flipBlanksToOne` flips all `n + 1` blanks to `one`s,
    halting on `mark_R`. By induction on `n` via `RunTo.consStep`. -/
theorem flipBlanksToOne_run (n : Nat) (left rest : List Symbol) :
    RunTo flipBlanksToOne
      ⟨left, Symbol.blank, List.replicate n Symbol.blank ++ Symbol.mark :: rest⟩
      ⟨List.replicate (n + 1) Symbol.one ++ left, Symbol.mark, rest⟩ := by
  induction n generalizing left with
  | zero =>
      refine RunTo.consStep flipBlanksToOne
        (t' := ⟨Symbol.one :: left, Symbol.mark, rest⟩) ?_ ?_
      · exact step_flipBlanksToOne_blank left _
      · exact RunTo.ofStep flipBlanksToOne
          (step_flipBlanksToOne_mark ⟨Symbol.one :: left, Symbol.mark, rest⟩ rfl)
  | succ n ih =>
      refine RunTo.consStep flipBlanksToOne
        (t' := ⟨Symbol.one :: left, Symbol.blank,
                 List.replicate n Symbol.blank ++ Symbol.mark :: rest⟩) ?_ ?_
      · exact step_flipBlanksToOne_blank left _
      · have hih := ih (Symbol.one :: left)
        rw [show List.replicate (n + 1 + 1) Symbol.one ++ left
              = List.replicate (n + 1) Symbol.one ++ Symbol.one :: left from by
              rw [← replicate_snoc Symbol.one (n + 1), List.append_assoc,
                  List.singleton_append]]
        exact hih

/-- **`flipBlanksToOne` step bound (§4e/L1).** The reset sweep flips `n+1` blanks to `one`s and
    halts on `mark_R` in exactly `n + 2` steps (LINEAR). Exact-count induction + the existing
    `flipBlanksToOne_run` (run-form) via `runBounded_of_run_halted`. -/
theorem flipBlanksToOne_runBounded (n : Nat) (left rest : List Symbol) {B : Nat} (hB : n + 2 ≤ B) :
    RunBounded flipBlanksToOne
      ⟨left, Symbol.blank, List.replicate n Symbol.blank ++ Symbol.mark :: rest⟩
      ⟨List.replicate (n + 1) Symbol.one ++ left, Symbol.mark, rest⟩ B := by
  have hexact : ∀ (m : Nat) (L : List Symbol),
      steps flipBlanksToOne
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨L, Symbol.blank, List.replicate m Symbol.blank ++ Symbol.mark :: rest⟩⟩ (m + 2)
      = ⟨MachineState.halted HaltState.accept,
            ⟨List.replicate (m + 1) Symbol.one ++ L, Symbol.mark, rest⟩⟩ := by
    intro m
    induction m with
    | zero =>
        intro L
        simp only [List.replicate_zero, List.nil_append]
        rw [show (0 + 2 : Nat) = 0 + 1 + 1 from rfl, steps_succ, steps_succ, steps_zero,
            step_flipBlanksToOne_blank L (Symbol.mark :: rest),
            show (⟨L, Symbol.one, Symbol.mark :: rest⟩ : Tape).moveRight
              = ⟨Symbol.one :: L, Symbol.mark, rest⟩ from by simp [Tape.moveRight],
            step_flipBlanksToOne_mark ⟨Symbol.one :: L, Symbol.mark, rest⟩ rfl]
        rfl
    | succ m ih =>
        intro L
        have hstep1 : steps flipBlanksToOne
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨L, Symbol.blank, List.replicate (m + 1) Symbol.blank ++ Symbol.mark :: rest⟩⟩ 1
          = ⟨MachineState.running ⟨0, by omega⟩,
              ⟨Symbol.one :: L, Symbol.blank, List.replicate m Symbol.blank ++ Symbol.mark :: rest⟩⟩ := by
          show step flipBlanksToOne
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨L, Symbol.blank, List.replicate (m + 1) Symbol.blank ++ Symbol.mark :: rest⟩⟩ = _
          rw [step_flipBlanksToOne_blank L (List.replicate (m + 1) Symbol.blank ++ Symbol.mark :: rest)]
          simp [Tape.moveRight, List.replicate_succ]
        rw [show m + 1 + 2 = 1 + (m + 2) from by omega, steps_add, hstep1, ih (Symbol.one :: L),
            show List.replicate (m + 1 + 1) Symbol.one ++ L
              = List.replicate (m + 1) Symbol.one ++ Symbol.one :: L from by
              rw [← replicate_snoc Symbol.one (m + 1), List.append_assoc, List.singleton_append]]
  exact runBounded_of_run_halted flipBlanksToOne _ _ B (flipBlanksToOne_run n left rest)
    (steps_accept_mono flipBlanksToOne _ hB (congrArg Config.state (hexact n left)))

/-- **Reset pass** = step off `mark_L` then flip the consumed blanks. Composes the
    inner-copy output directly: from `⟨Lc, mark_L, blank^(k+1) ++ mark_R::out⟩` it
    restores `⟨one^(k+1) ++ mark_L::Lc, mark_R, out⟩` (`b` rebuilt, head on `mark_R`). -/
def resetBBlock : TM (1 + 1) := PNP.TM.seq moveRightOnce flipBlanksToOne

/-- **`resetBBlock` full run.** Mirror image of `innerCopy_run`'s output. -/
theorem resetBBlock_run (k out : Nat) (Lc : List Symbol) :
    RunTo resetBBlock
      ⟨Lc, Symbol.mark,
        List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one⟩
      ⟨List.replicate (k + 1) Symbol.one ++ Symbol.mark :: Lc, Symbol.mark,
        List.replicate out Symbol.one⟩ := by
  have h1 : RunTo moveRightOnce
      ⟨Lc, Symbol.mark,
        List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one⟩
      ⟨Symbol.mark :: Lc, Symbol.blank,
        List.replicate k Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one⟩ :=
    RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨Lc, Symbol.mark,
        List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one⟩)
  exact RunTo.seq h1
    (flipBlanksToOne_run k (Symbol.mark :: Lc) (List.replicate out Symbol.one))

/-- **`resetBBlock` step bound (§4e/L1).** `moveRightOnce · flipBlanksToOne` rebuilds the `b`-block
    in `≤ k + 3` steps (linear in the consumed-gap `k`). -/
theorem resetBBlock_runBounded (k out : Nat) (Lc : List Symbol) {B : Nat} (hB : k + 3 ≤ B) :
    RunBounded resetBBlock
      ⟨Lc, Symbol.mark,
        List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one⟩
      ⟨List.replicate (k + 1) Symbol.one ++ Symbol.mark :: Lc, Symbol.mark,
        List.replicate out Symbol.one⟩ B := by
  have h1 : RunBounded moveRightOnce
      ⟨Lc, Symbol.mark,
        List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one⟩
      ⟨Symbol.mark :: Lc, Symbol.blank,
        List.replicate k Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one⟩ 1 :=
    runBounded_of_step moveRightOnce _ _ 1 (step_moveRightOnce
      ⟨Lc, Symbol.mark,
        List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one⟩)
      (Nat.le_refl 1)
  have h2 := flipBlanksToOne_runBounded k (Symbol.mark :: Lc) (List.replicate out Symbol.one)
    (Nat.le_refl (k + 2))
  exact runBounded_mono (by omega)
    (seq_runBounded_compose moveRightOnce flipBlanksToOne _ _ _ 1 (k + 2) h1 h2)

-- ============================================================================
-- §11.5 (outer loop): repeat `innerCopy`+reset once per `a`-`one` ⇒ `out += a·b`
-- ============================================================================

/-- `aⁿ ++ a :: Y = aⁿ⁺¹ ++ Y` (generic cons-absorb). -/
theorem replicate_cons_eq {α : Type} (a : α) (m : Nat) (Y : List α) :
    List.replicate m a ++ a :: Y = List.replicate (m + 1) a ++ Y := by
  rw [← replicate_snoc a m, List.append_assoc, List.singleton_append]

/-- `aⁿ ++ a :: Y = a :: (aⁿ ++ Y)` (generic cons-commute). -/
theorem replicate_cons_comm {α : Type} (a : α) (m : Nat) (Y : List α) :
    List.replicate m a ++ a :: Y = a :: (List.replicate m a ++ Y) := by
  rw [replicate_cons_eq, List.replicate_succ, List.cons_append]

/-- **Outer navigation** (stages 2–9 of `outerBody`): from the just-consumed a-cell
    (blank), seek to the rightmost `b`-`one`, run `innerCopy` + `resetBBlock`, then
    return to `mark_L`. Independent of whether more a-`one`s remain (that split is
    only in the trailing `walkLeftToNonblank`). -/
def outerNav :=
  PNP.TM.seq walkRightToMark
    (PNP.TM.seq moveRightOnce
      (PNP.TM.seq walkRightToMark
        (PNP.TM.seq moveLeftOnce
          (PNP.TM.seq innerCopy
            (PNP.TM.seq resetBBlock
              (PNP.TM.seq moveLeftOnce walkLeftToMark))))))

theorem outerNav_run (bb r k acc : Nat) (La : List Symbol) :
    RunTo outerNav
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++
          Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one } := by
  -- stage 2: walk right over the consumed blanks to mark_L
  have h2 : RunTo walkRightToMark
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one } := by
    have h := walkRightToMark_run (List.replicate r Symbol.one ++ Symbol.mark :: La)
      (List.replicate k Symbol.blank) Symbol.blank
      (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_blank_cons_eq] at h
    exact h
  -- stage 3: step right onto the leftmost b-one
  have h3 : RunTo moveRightOnce
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one }
      { left := Symbol.mark :: (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one,
        right := List.replicate bb Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one } := by
    have heq : Tape.moveRight
          { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
            head := Symbol.mark,
            right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one }
        = { left := Symbol.mark :: (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.one,
            right := List.replicate bb Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one } := by
      simp [Tape.moveRight, List.replicate_succ, List.cons_append]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one })
    rw [heq] at h; exact h
  -- stage 4: walk right over the rest of the b-block to mark_R
  have h4 : RunTo walkRightToMark
      { left := Symbol.mark :: (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one,
        right := List.replicate bb Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one }
      { left := List.replicate bb Symbol.one ++ Symbol.one :: Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.mark, right := List.replicate acc Symbol.one } := by
    have h := walkRightToMark_run
      (Symbol.mark :: (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)))
      (List.replicate bb Symbol.one) Symbol.one (List.replicate acc Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate] at h
    exact h
  -- stage 5: step left onto the rightmost b-one (innerCopy's start)
  have h5 : RunTo moveLeftOnce
      { left := List.replicate bb Symbol.one ++ Symbol.one :: Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.mark, right := List.replicate acc Symbol.one }
      { left := List.replicate bb Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one, right := Symbol.mark :: List.replicate acc Symbol.one } := by
    have heq : Tape.moveLeft
          { left := List.replicate bb Symbol.one ++ Symbol.one :: Symbol.mark ::
              (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.mark, right := List.replicate acc Symbol.one }
        = { left := List.replicate bb Symbol.one ++ Symbol.mark ::
              (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.one, right := Symbol.mark :: List.replicate acc Symbol.one } := by
      rw [replicate_cons_comm]; simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate bb Symbol.one ++ Symbol.one :: Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.mark, right := List.replicate acc Symbol.one })
    rw [heq] at h; exact h
  -- stage 6: innerCopy (copies b into out, head → mark_L)
  have h6 := innerCopy_runTo bb 0 acc
    (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La))
  simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at h6
  -- stage 7: resetBBlock (restores b, head → mark_R)
  have h7 := resetBBlock_run bb (acc + bb + 1)
    (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La))
  -- stage 8: step left onto the rightmost b-one
  have h8 : RunTo moveLeftOnce
      { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.mark, right := List.replicate (acc + bb + 1) Symbol.one }
      { left := List.replicate bb Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one, right := Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one } := by
    have heq : Tape.moveLeft
          { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.mark, right := List.replicate (acc + bb + 1) Symbol.one }
        = { left := List.replicate bb Symbol.one ++ Symbol.mark ::
              (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.one, right := Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.mark, right := List.replicate (acc + bb + 1) Symbol.one })
    rw [heq] at h; exact h
  -- stage 9: walk left over the b-block back to mark_L
  have h9 : RunTo walkLeftToMark
      { left := List.replicate bb Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one, right := Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one } := by
    have h := walkLeftToMark_run (List.replicate bb Symbol.one)
      (Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) Symbol.one
      (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La))
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_cons_eq] at h
    exact h
  exact RunTo.seq h2 (RunTo.seq h3 (RunTo.seq h4 (RunTo.seq h5
    (RunTo.seq h6 (RunTo.seq h7 (RunTo.seq h8 h9))))))

/-- **`outerNav` step bound (§4e/L1).** Stages 2–9 of one outer iteration (seek the `b`-block, copy
    it into `out` via `innerCopy`, reset `b`, return to `mark_L`) halt-accept in
    `≤ (bb+1)·(2·0+2·acc+4·bb+11) + (k+3·bb+13)` steps — dominated by the nested `innerCopy`
    (`O(bb²+bb·acc)`). Mirrors `outerNav_run` with the `*_runBounded` leaves + `innerCopy_runBounded`
    + `resetBBlock_runBounded`. -/
theorem outerNav_runBounded (bb r k acc : Nat) (La : List Symbol) {B : Nat}
    (hB : (bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + (k + 3 * bb + 13) ≤ B) :
    RunBounded outerNav
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++
          Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one } B := by
  have h2 : RunBounded walkRightToMark
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one }
      (k + 2) := by
    have h := walkRightToMark_runBounded (List.replicate r Symbol.one ++ Symbol.mark :: La)
      (List.replicate k Symbol.blank) Symbol.blank
      (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := k + 2) (by simp)
    rw [List.reverse_replicate, replicate_blank_cons_eq] at h
    exact h
  have h3 : RunBounded moveRightOnce
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one }
      { left := Symbol.mark :: (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one,
        right := List.replicate bb Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one } 1 := by
    have heq : Tape.moveRight
          { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
            head := Symbol.mark,
            right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one }
        = { left := Symbol.mark :: (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.one,
            right := List.replicate bb Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one } := by
      simp [Tape.moveRight, List.replicate_succ, List.cons_append]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h4 : RunBounded walkRightToMark
      { left := Symbol.mark :: (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one,
        right := List.replicate bb Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one }
      { left := List.replicate bb Symbol.one ++ Symbol.one :: Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.mark, right := List.replicate acc Symbol.one } (bb + 2) := by
    have h := walkRightToMark_runBounded
      (Symbol.mark :: (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)))
      (List.replicate bb Symbol.one) Symbol.one (List.replicate acc Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := bb + 2) (by simp)
    rw [List.reverse_replicate] at h
    exact h
  have h5 : RunBounded moveLeftOnce
      { left := List.replicate bb Symbol.one ++ Symbol.one :: Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.mark, right := List.replicate acc Symbol.one }
      { left := List.replicate bb Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one, right := Symbol.mark :: List.replicate acc Symbol.one } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate bb Symbol.one ++ Symbol.one :: Symbol.mark ::
              (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.mark, right := List.replicate acc Symbol.one }
        = { left := List.replicate bb Symbol.one ++ Symbol.mark ::
              (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.one, right := Symbol.mark :: List.replicate acc Symbol.one } := by
      rw [replicate_cons_comm]; simp [Tape.moveLeft]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h6 : RunBounded innerCopy
      { left := List.replicate bb Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one, right := Symbol.mark :: List.replicate acc Symbol.one }
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.blank ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
      ((bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + 1) := by
    have h := innerCopy_runBounded bb 0 acc
      (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La))
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at h
    exact h
  have h7 := resetBBlock_runBounded bb (acc + bb + 1)
    (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La))
    (Nat.le_refl (bb + 3))
  have h8 : RunBounded moveLeftOnce
      { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.mark, right := List.replicate (acc + bb + 1) Symbol.one }
      { left := List.replicate bb Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one, right := Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.mark, right := List.replicate (acc + bb + 1) Symbol.one }
        = { left := List.replicate bb Symbol.one ++ Symbol.mark ::
              (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
            head := Symbol.one, right := Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h9 : RunBounded walkLeftToMark
      { left := List.replicate bb Symbol.one ++ Symbol.mark ::
          (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)),
        head := Symbol.one, right := Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
      (bb + 2) := by
    have h := walkLeftToMark_runBounded (List.replicate bb Symbol.one)
      (Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) Symbol.one
      (List.replicate (k + 1) Symbol.blank ++ (List.replicate r Symbol.one ++ Symbol.mark :: La))
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := bb + 2) (by simp)
    rw [List.reverse_replicate, replicate_cons_eq] at h
    exact h
  have hc := seq_runBounded_compose walkRightToMark _ _ _ _ (k + 2) _ h2
    (seq_runBounded_compose moveRightOnce _ _ _ _ 1 _ h3
      (seq_runBounded_compose walkRightToMark _ _ _ _ (bb + 2) _ h4
        (seq_runBounded_compose moveLeftOnce _ _ _ _ 1 _ h5
          (seq_runBounded_compose innerCopy _ _ _ _ ((bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + 1) _ h6
            (seq_runBounded_compose resetBBlock _ _ _ _ (bb + 3) _ h7
              (seq_runBounded_compose moveLeftOnce walkLeftToMark _ _ _ 1 (bb + 2) h8 h9))))))
  exact runBounded_mono (by omega) hc

/-- **Outer-loop body** (flat: leading 1-step `writeAndHalt blank stay` so
    `seq_state_ne_start_after_one` gives the loop's no-exit clause). One iteration
    consumes the head a-`one`, runs `outerNav` (innerCopy + reset, `out += b`), then
    walks left to the next a-`one` (or `mark_a`, the loop-exit symbol). -/
def outerBody :=
  PNP.TM.seq (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq outerNav (PNP.TM.seq moveLeftOnce walkLeftToNonblank))

/-- **Outer body, recursive step.** From the rightmost a-`one` (`r + 1` a-`one`s
    above), one iteration copies `b` into `out` (`out += b`) and lands on the next
    a-`one` (`r` above), with one more consumed blank. -/
theorem outerBody_run_step (bb r k acc : Nat) (La : List Symbol) :
    RunTo outerBody
      { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
  -- stage 1: consume the head a-one
  have h1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
          right := List.replicate k Symbol.blank ++ Symbol.mark ::
            (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) })
    simpa [applyMove, Tape.write] using h
  -- stages 2-9: outerNav
  have hnav := outerNav_run bb (r + 1) k acc La
  -- stage 10: step left off mark_L onto the first consumed blank
  have h10 : RunTo moveLeftOnce
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
      { left := List.replicate k Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
        head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
    have heq : Tape.moveLeft
          { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
            head := Symbol.mark,
            right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
        = { left := List.replicate k Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
            head := Symbol.blank,
            right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one })
    rw [heq] at h; exact h
  -- stage 11: walk left over the consumed blanks to the next a-one
  have h11 : RunTo walkLeftToNonblank
      { left := List.replicate k Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
        head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) }
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
    have h := walkLeftToNonblank_run_gen k Symbol.one (List.replicate r Symbol.one ++ Symbol.mark :: La)
      (Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one))
      (by decide)
    rw [show List.replicate k Symbol.blank ++ [Symbol.one] ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)
          = List.replicate k Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La) from by
        rw [List.append_assoc, List.singleton_append, ← List.cons_append, ← List.replicate_succ]] at h
    exact h
  exact RunTo.seq h1 (RunTo.seq hnav (RunTo.seq h10 h11))

/-- **`outerBody` step bound (§4e/L1).** One outer iteration (consume an a-one, copy `b` into
    `out`, advance) halt-accepts in `≤ (bb+1)·(2·0+2·acc+4·bb+11) + (2·k+3·bb+17)` steps. Mirrors
    `outerBody_run_step` with `outerNav_runBounded` + leaves. -/
theorem outerBody_runBounded_step (bb r k acc : Nat) (La : List Symbol) {B : Nat}
    (hB : (bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + (2 * k + 3 * bb + 17) ≤ B) :
    RunBounded outerBody
      { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } B := by
  have h1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have hnav := outerNav_runBounded bb (r + 1) k acc La (Nat.le_refl _)
  have h10 : RunBounded moveLeftOnce
      { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
        head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
      { left := List.replicate k Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
        head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate (k + 1) Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
            head := Symbol.mark,
            right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
        = { left := List.replicate k Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
            head := Symbol.blank,
            right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h11 : RunBounded walkLeftToNonblank
      { left := List.replicate k Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La),
        head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) }
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } (k + 2) := by
    have h := walkLeftToNonblank_runBounded
      (Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one))
      k Symbol.one (List.replicate r Symbol.one ++ Symbol.mark :: La) (by decide) (B := k + 2) (by simp)
    rw [show List.replicate k Symbol.blank ++ [Symbol.one] ++ (List.replicate r Symbol.one ++ Symbol.mark :: La)
          = List.replicate k Symbol.blank ++ (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La) from by
        rw [List.append_assoc, List.singleton_append, ← List.cons_append, ← List.replicate_succ]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ 1 _ h1
    (seq_runBounded_compose outerNav _ _ _ _
      ((bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + (k + 3 * bb + 13)) _ hnav
      (seq_runBounded_compose moveLeftOnce walkLeftToNonblank _ _ _ 1 (k + 2) h10 h11))
  exact runBounded_mono (by omega) hc

/-- **Outer body, last step.** From the final a-`one` (only `mark_a` above), one
    iteration copies `b` into `out` and lands on `mark_a` (the loop-exit symbol). -/
theorem outerBody_run_last (bb k acc : Nat) (La : List Symbol) :
    RunTo outerBody
      { left := Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := La, head := Symbol.mark,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
  -- stage 1: consume the last a-one
  have h1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := Symbol.mark :: La, head := Symbol.one,
          right := List.replicate k Symbol.blank ++ Symbol.mark ::
            (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) })
    simpa [applyMove, Tape.write] using h
  -- stages 2-9: outerNav (r = 0; normalize the empty a-block above)
  have hnav := outerNav_run bb 0 k acc La
  simp only [List.replicate_zero, List.nil_append] at hnav
  -- stage 10: step left off mark_L onto the first consumed blank
  have h10 : RunTo moveLeftOnce
      { left := List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
      { left := List.replicate k Symbol.blank ++ Symbol.mark :: La, head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
    have heq : Tape.moveLeft
          { left := List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
            right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
        = { left := List.replicate k Symbol.blank ++ Symbol.mark :: La, head := Symbol.blank,
            right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one })
    rw [heq] at h; exact h
  -- stage 11: walk left over the consumed blanks to mark_a (the loop exit)
  have h11 : RunTo walkLeftToNonblank
      { left := List.replicate k Symbol.blank ++ Symbol.mark :: La, head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) }
      { left := La, head := Symbol.mark,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
    have h := walkLeftToNonblank_run_gen k Symbol.mark La
      (Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one))
      (by decide)
    rw [show List.replicate k Symbol.blank ++ [Symbol.mark] ++ La
          = List.replicate k Symbol.blank ++ Symbol.mark :: La from by
        rw [List.append_assoc, List.singleton_append]] at h
    exact h
  exact RunTo.seq h1 (RunTo.seq hnav (RunTo.seq h10 h11))

/-- **`outerBody` last-iteration bound (§4e/L1).** The exit iteration (`r = 0`, lands on `mark_a`)
    halt-accepts in `≤ (bb+1)·(2·0+2·acc+4·bb+11) + (2·k+3·bb+17)` steps — same bound as the step
    case. -/
theorem outerBody_runBounded_last (bb k acc : Nat) (La : List Symbol) {B : Nat}
    (hB : (bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + (2 * k + 3 * bb + 17) ≤ B) :
    RunBounded outerBody
      { left := Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := La, head := Symbol.mark,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } B := by
  have h1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have hnav := outerNav_runBounded bb 0 k acc La (Nat.le_refl _)
  simp only [List.replicate_zero, List.nil_append] at hnav
  have h10 : RunBounded moveLeftOnce
      { left := List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
      { left := List.replicate k Symbol.blank ++ Symbol.mark :: La, head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate (k + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
            right := List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one }
        = { left := List.replicate k Symbol.blank ++ Symbol.mark :: La, head := Symbol.blank,
            right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h11 : RunBounded walkLeftToNonblank
      { left := List.replicate k Symbol.blank ++ Symbol.mark :: La, head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) }
      { left := La, head := Symbol.mark,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) } (k + 2) := by
    have h := walkLeftToNonblank_runBounded
      (Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one))
      k Symbol.mark La (by decide) (B := k + 2) (by simp)
    rw [show List.replicate k Symbol.blank ++ [Symbol.mark] ++ La
          = List.replicate k Symbol.blank ++ Symbol.mark :: La from by
        rw [List.append_assoc, List.singleton_append]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ 1 _ h1
    (seq_runBounded_compose outerNav _ _ _ _
      ((bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + (k + 3 * bb + 13)) _ hnav
      (seq_runBounded_compose moveLeftOnce walkLeftToNonblank _ _ _ 1 (k + 2) h10 h11))
  exact runBounded_mono (by omega) hc

/-- The outer body never re-hits its start reading `mark` (leading 1-step gadget). -/
theorem outerBody_noexit (t : Tape) (h_head : t.head ≠ Symbol.mark) (i : Nat) :
    ¬((steps outerBody ⟨MachineState.running outerBody.start, t⟩ i).state
        = MachineState.running outerBody.start ∧
      (steps outerBody ⟨MachineState.running outerBody.start, t⟩ i).tape.read = Symbol.mark) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact seq_state_ne_start_after_one (writeAndHalt Symbol.blank Direction.stay)
        (PNP.TM.seq outerNav (PNP.TM.seq moveLeftOnce walkLeftToNonblank)) t
        (congrArg Config.state (step_writeAndHalt Symbol.blank Direction.stay t)) k hstate

/-- `outerBody_run_step` packaged for `loop_with_exit` (halt at `N+1`, running for
    `i ≤ N`, never re-hits the start reading `mark`). -/
theorem outerBody_running_step (bb r k acc : Nat) (La : List Symbol) :
    ∃ N, steps outerBody
        ⟨MachineState.running outerBody.start,
          { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
            right := List.replicate k Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩
        (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
            right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) }⟩
    ∧ (∀ i ≤ N, ∃ q, (steps outerBody
        ⟨MachineState.running outerBody.start,
          { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
            right := List.replicate k Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps outerBody
        ⟨MachineState.running outerBody.start,
          { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
            right := List.replicate k Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ i).state
        = MachineState.running outerBody.start ∧
      (steps outerBody
        ⟨MachineState.running outerBody.start,
          { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
            right := List.replicate k Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := outerBody_run_step bb r k acc La
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => outerBody_noexit _ (by simp) i⟩

/-- `outerBody_run_last` packaged for `loop_with_exit`. -/
theorem outerBody_running_last (bb k acc : Nat) (La : List Symbol) :
    ∃ N, steps outerBody
        ⟨MachineState.running outerBody.start,
          { left := Symbol.mark :: La, head := Symbol.one,
            right := List.replicate k Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩
        (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          { left := La, head := Symbol.mark,
            right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) }⟩
    ∧ (∀ i ≤ N, ∃ q, (steps outerBody
        ⟨MachineState.running outerBody.start,
          { left := Symbol.mark :: La, head := Symbol.one,
            right := List.replicate k Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps outerBody
        ⟨MachineState.running outerBody.start,
          { left := Symbol.mark :: La, head := Symbol.one,
            right := List.replicate k Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ i).state
        = MachineState.running outerBody.start ∧
      (steps outerBody
        ⟨MachineState.running outerBody.start,
          { left := Symbol.mark :: La, head := Symbol.one,
            right := List.replicate k Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := outerBody_run_last bb k acc La
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => outerBody_noexit _ (by simp) i⟩

/-- **The outer multiply loop.** Repeats `innerCopy`+reset once per a-`one`, exiting
    on `mark_a`. -/
def outerLoop := loop_with_exit outerBody Symbol.mark

/-- **`outerLoop` full run** (as a `RunTo`). From the rightmost a-`one` (`r` a-`one`s
    above, so `r + 1` to process), the loop copies `b` into `out` once per a-`one`:
    `out += (r + 1) · b`, with `b = bb + 1`. Head exits on `mark_a`. By induction on
    `r` (one body iteration per a-`one`) — structurally identical to `innerCopy_runTo`. -/
theorem outerLoop_run (bb r k acc : Nat) (La : List Symbol) :
    RunTo outerLoop
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := La, head := Symbol.mark,
        right := List.replicate (k + r + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++
            Symbol.mark :: List.replicate (acc + (r + 1) * (bb + 1)) Symbol.one) } := by
  induction r generalizing k acc with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := outerBody_running_last bb k acc La
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit outerBody Symbol.mark)
              ⟨MachineState.running outerBody.start,
                { left := List.replicate 0 Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
                  right := List.replicate k Symbol.blank ++ Symbol.mark ::
                    (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩
              ((N' + 1) + 1)
            = ⟨MachineState.halted HaltState.accept,
                { left := La, head := Symbol.mark,
                  right := List.replicate (k + 0 + 1) Symbol.blank ++ Symbol.mark ::
                    (List.replicate (bb + 1) Symbol.one ++
                      Symbol.mark :: List.replicate (acc + (0 + 1) * (bb + 1)) Symbol.one) }⟩
        simp only [List.replicate_zero, List.nil_append]
        rw [show acc + (0 + 1) * (bb + 1) = acc + bb + 1 from by omega,
            show k + 0 + 1 = k + 1 from by omega]
        rw [steps_add, loop_with_exit_runs_body_then_loops outerBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit outerBody Symbol.mark _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit outerBody Symbol.mark)
            ⟨MachineState.running outerBody.start,
              { left := List.replicate 0 Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
                right := List.replicate k Symbol.blank ++ Symbol.mark ::
                  (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ i).state
            = MachineState.running q
        simp only [List.replicate, List.nil_append]
        exact loop_with_exit_running_single outerBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | succ r ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := outerBody_running_step bb r k acc La
      obtain ⟨M, hMhalt, hMrun⟩ := ih (k + 1) (acc + bb + 1)
      have h_iter : steps (loop_with_exit outerBody Symbol.mark)
          ⟨MachineState.running outerBody.start,
            { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
              right := List.replicate k Symbol.blank ++ Symbol.mark ::
                (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ (N' + 1)
          = ⟨MachineState.running outerBody.start,
              { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
                right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
                  (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) }⟩ := by
        rw [loop_with_exit_runs_body_then_loops outerBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + M, ?_, ?_⟩
      · show steps (loop_with_exit outerBody Symbol.mark)
              ⟨MachineState.running outerBody.start,
                { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
                  right := List.replicate k Symbol.blank ++ Symbol.mark ::
                    (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩
              ((N' + 1) + M)
            = ⟨MachineState.halted HaltState.accept,
                { left := La, head := Symbol.mark,
                  right := List.replicate (k + (r + 1) + 1) Symbol.blank ++ Symbol.mark ::
                    (List.replicate (bb + 1) Symbol.one ++
                      Symbol.mark :: List.replicate (acc + ((r + 1) + 1) * (bb + 1)) Symbol.one) }⟩
        rw [steps_add, h_iter,
            show k + (r + 1) + 1 = (k + 1) + r + 1 from by omega,
            show acc + ((r + 1) + 1) * (bb + 1) = (acc + bb + 1) + (r + 1) * (bb + 1) from by
              rw [Nat.add_mul, Nat.one_mul]; omega]
        exact hMhalt
      · intro i hi
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · show ∃ q, (steps (loop_with_exit outerBody Symbol.mark)
              ⟨MachineState.running outerBody.start,
                { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
                  right := List.replicate k Symbol.blank ++ Symbol.mark ::
                    (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ i).state
              = MachineState.running q
          exact loop_with_exit_running_single outerBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          show ∃ q, (steps (loop_with_exit outerBody Symbol.mark)
              ⟨MachineState.running outerBody.start,
                { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
                  right := List.replicate k Symbol.blank ++ Symbol.mark ::
                    (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩
                ((N' + 1) + i')).state = MachineState.running q
          rw [steps_add, h_iter]
          exact hMrun i' (by omega)

/-- **`outerLoop` step bound (§4e/L1) — the unary multiplier loop.** Copying `b = bb+1` into `out`
    once per a-one (`r+1` iterations, `acc` growing by `bb+1` each) halt-accepts in
    `≤ (r+1)·K0 + 1` steps, `K0 := (bb+1)·(2·0+2·(acc+r·(bb+1))+4·bb+11) + (2·(k+r)+3·bb+17)` (the
    worst-case per-iteration body bound). `O(r·bb·(acc+r·bb))`. Recipe: halt-bound induction on `r`
    (each iter ≤ body bound via `run_count_le_runBounded`) + `runBounded_of_run_halted` reusing
    `outerLoop_run`. `K0` is invariant under the `(r,k+1,acc+bb+1)` recursion. -/
theorem outerLoop_runBounded (bb r k acc : Nat) (La : List Symbol) :
    RunBounded outerLoop
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }
      { left := La, head := Symbol.mark,
        right := List.replicate (k + r + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++
            Symbol.mark :: List.replicate (acc + (r + 1) * (bb + 1)) Symbol.one) }
      ((r + 1) * ((bb + 1) * (2 * 0 + 2 * (acc + r * (bb + 1)) + 4 * bb + 11)
        + (2 * (k + r) + 3 * bb + 17)) + 1) := by
  have hbound : ∃ M, M ≤ (r + 1) * ((bb + 1) * (2 * 0 + 2 * (acc + r * (bb + 1)) + 4 * bb + 11)
        + (2 * (k + r) + 3 * bb + 17)) + 1 ∧
      steps outerLoop
        ⟨MachineState.running outerBody.start,
          { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
            right := List.replicate k Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ M
      = ⟨MachineState.halted HaltState.accept,
          { left := La, head := Symbol.mark,
            right := List.replicate (k + r + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.one ++
                Symbol.mark :: List.replicate (acc + (r + 1) * (bb + 1)) Symbol.one) }⟩ := by
    induction r generalizing k acc with
    | zero =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := outerBody_running_last bb k acc La
        have hcount : N' + 1 ≤ (bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + (2 * k + 3 * bb + 17) :=
          run_count_le_runBounded outerBody
            (outerBody_runBounded_last bb k acc La (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        refine ⟨(N' + 1) + 1, ?_, ?_⟩
        · rw [show acc + 0 * (bb + 1) = acc from by omega]
          omega
        · unfold outerLoop
          simp only [List.replicate_zero, List.nil_append]
          rw [show acc + (0 + 1) * (bb + 1) = acc + bb + 1 from by omega,
              show k + 0 + 1 = k + 1 from by omega]
          rw [steps_add, loop_with_exit_runs_body_then_loops outerBody Symbol.mark _ N'
                hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
          exact step_loop_with_exit_exit outerBody Symbol.mark _ rfl
    | succ r ih =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := outerBody_running_step bb r k acc La
        have hcount : N' + 1 ≤ (bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + (2 * k + 3 * bb + 17) :=
          run_count_le_runBounded outerBody
            (outerBody_runBounded_step bb r k acc La (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        obtain ⟨M, hMle, hM⟩ := ih (k + 1) (acc + bb + 1)
        have h_iter : steps (loop_with_exit outerBody Symbol.mark)
            ⟨MachineState.running outerBody.start,
              { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
                right := List.replicate k Symbol.blank ++ Symbol.mark ::
                  (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩ (N' + 1)
            = ⟨MachineState.running outerBody.start,
                { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
                  right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
                    (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate (acc + bb + 1) Symbol.one) }⟩ := by
          rw [loop_with_exit_runs_body_then_loops outerBody Symbol.mark _ N'
                hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        refine ⟨(N' + 1) + M, ?_, ?_⟩
        · -- the per-iteration uniform bound K0 is invariant under the recursion.
          have hKeq : (bb + 1) * (2 * 0 + 2 * (acc + bb + 1 + r * (bb + 1)) + 4 * bb + 11)
                + (2 * (k + 1 + r) + 3 * bb + 17)
              = (bb + 1) * (2 * 0 + 2 * (acc + (r + 1) * (bb + 1)) + 4 * bb + 11)
                + (2 * (k + (r + 1)) + 3 * bb + 17) := by
            rw [show acc + bb + 1 + r * (bb + 1) = acc + (r + 1) * (bb + 1) from by
                  rw [Nat.add_one_mul]; omega, show k + 1 + r = k + (r + 1) from by omega]
          rw [hKeq] at hMle
          have hBK : (bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11) + (2 * k + 3 * bb + 17)
              ≤ (bb + 1) * (2 * 0 + 2 * (acc + (r + 1) * (bb + 1)) + 4 * bb + 11)
                + (2 * (k + (r + 1)) + 3 * bb + 17) := by
            have hP : (bb + 1) * (2 * 0 + 2 * acc + 4 * bb + 11)
                ≤ (bb + 1) * (2 * 0 + 2 * (acc + (r + 1) * (bb + 1)) + 4 * bb + 11) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          -- generalize the (invariant) per-iter bound to an atom for the telescoping.
          generalize hK : (bb + 1) * (2 * 0 + 2 * (acc + (r + 1) * (bb + 1)) + 4 * bb + 11)
            + (2 * (k + (r + 1)) + 3 * bb + 17) = P at hMle hBK ⊢
          rw [Nat.add_one_mul]
          omega
        · show steps (loop_with_exit outerBody Symbol.mark)
                ⟨MachineState.running outerBody.start,
                  { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
                    right := List.replicate k Symbol.blank ++ Symbol.mark ::
                      (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate acc Symbol.one) }⟩
                ((N' + 1) + M)
              = ⟨MachineState.halted HaltState.accept,
                  { left := La, head := Symbol.mark,
                    right := List.replicate (k + (r + 1) + 1) Symbol.blank ++ Symbol.mark ::
                      (List.replicate (bb + 1) Symbol.one ++
                        Symbol.mark :: List.replicate (acc + ((r + 1) + 1) * (bb + 1)) Symbol.one) }⟩
          rw [steps_add, h_iter,
              show k + (r + 1) + 1 = (k + 1) + r + 1 from by omega,
              show acc + ((r + 1) + 1) * (bb + 1) = (acc + bb + 1) + (r + 1) * (bb + 1) from by
                rw [Nat.add_mul, Nat.one_mul]; omega]
          exact hM
  obtain ⟨M, hMle, hMcfg⟩ := hbound
  exact runBounded_of_run_halted outerLoop _ _ _ (outerLoop_run bb r k acc La)
    (steps_accept_mono outerLoop _ hMle (congrArg Config.state hMcfg))

/-- **`unaryMul` = the outer multiply loop.** -/
def unaryMul := outerLoop

/-- **`unaryMul` correctness: `out = a · b`** (with `a = r + 1`, `b = bb + 1`).
    From `[a: one^a] mark_L [b: one^b] mark_R` (head on the rightmost a-`one`, empty
    output region after `mark_R`) it produces `out = one^(a·b)`, leaving the a-block
    consumed to blanks and the b-block intact. Specializes `outerLoop_run` at
    `k = acc = 0`. -/
theorem unaryMul_run (bb r : Nat) (La : List Symbol) :
    RunTo unaryMul
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ [Symbol.mark]) }
      { left := La, head := Symbol.mark,
        right := List.replicate (r + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++
            Symbol.mark :: List.replicate ((r + 1) * (bb + 1)) Symbol.one) } := by
  have h := outerLoop_run bb r 0 0 La
  simpa only [List.replicate_zero, List.nil_append, Nat.zero_add] using h

/-- **`unaryMul` step bound (§4e/L1).** The multiplier `a·b` (`a = r+1`, `b = bb+1`)
    halt-accepts in `≤ (r+1)·((bb+1)·(2·(r·(bb+1))+4·bb+11) + (2·r+3·bb+17)) + 1` steps
    (`O(a·b·(a·b))`). Specializes `outerLoop_runBounded` at `k = acc = 0` (same `simpa` as
    `unaryMul_run`; the `2*0`/`0+` survive in the bound but the caller bounds it anyway). -/
theorem unaryMul_runBounded (bb r : Nat) (La : List Symbol) :
    RunBounded unaryMul
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ [Symbol.mark]) }
      { left := La, head := Symbol.mark,
        right := List.replicate (r + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bb + 1) Symbol.one ++ Symbol.mark :: List.replicate ((r + 1) * (bb + 1)) Symbol.one) }
      ((r + 1) * ((bb + 1) * (2 * 0 + 2 * (0 + r * (bb + 1)) + 4 * bb + 11)
        + (2 * (0 + r) + 3 * bb + 17)) + 1) := by
  have h := outerLoop_runBounded bb r 0 0 La
  simpa only [List.replicate_zero, List.nil_append, Nat.zero_add] using h

/-- **`unaryMul` on an empty a-block (`a = 0`).** Head on `mark_a` ⇒ the loop exits
    at once, tape unchanged (`out` stays `0 = 0·b`). The `a = 0` (i.e. `r = 0`) multiply
    case for Horner. -/
theorem outerLoop_exit (La R : List Symbol) :
    RunTo outerLoop { left := La, head := Symbol.mark, right := R }
      { left := La, head := Symbol.mark, right := R } :=
  RunTo.ofStep outerLoop
    (step_loop_with_exit_exit outerBody Symbol.mark
      { left := La, head := Symbol.mark, right := R } rfl)

/-- **`addCOnes` as a `RunTo`.** From `⟨left, h, []⟩` (head at the right end of scratch,
    empty right) it writes `c` `one`s then a separator `mark`, landing on that mark.
    The Horner prelude (`acc = a_d`), the `+ a_i` step, and the empty-input `a₀` block
    all lay `one`-blocks this way. (Wraps the existing `addCOnes_*` lemmas.) -/
theorem addCOnes_run (c : Nat) (left : List Symbol) (h : Symbol) :
    RunTo (addCOnes c) { left := left, head := h, right := [] }
      { left := List.replicate c Symbol.one ++ left, head := Symbol.mark, right := [] } :=
  ⟨c + 1, addCOnes_config_remaining c c 0 (by omega) left h, addCOnes_running c left h⟩

/-- **`addCOnes` step bound (§4e/L1).** Laying `c` `one`s + a separator `mark` takes exactly
    `c + 1` steps. (General-`left`/`h` packaging of `addCOnes_acceptsAt`/`_tape`/`_running`.) -/
theorem addCOnes_runBounded (c : Nat) (left : List Symbol) (h : Symbol) {B : Nat} (hB : c + 1 ≤ B) :
    RunBounded (addCOnes c) { left := left, head := h, right := [] }
      { left := List.replicate c Symbol.one ++ left, head := Symbol.mark, right := [] } B :=
  runBounded_of_parts (addCOnes c) _ (c + 1) _ B
    (addCOnes_acceptsAt c _ _) (addCOnes_tape c _ _) (addCOnes_running c _ _) hB

/-- **Postlude relabel gadget** (1-state): `one → mark` move right, else halt. The
    exact mirror of `flipBlanksToOne`. Sweeps the final unary result `one^B` into the
    `mark^B` budget cells of `budgetTapeFor`. -/
def flipOnesToMark : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.one => { nextState := MachineState.running ⟨0, by omega⟩,
                      write := Symbol.mark, move := Direction.right }
    | s => { nextState := MachineState.halted HaltState.accept,
             write := s, move := Direction.stay }

/-- `flipOnesToMark` at `one`: write `mark`, move right, stay running. -/
theorem step_flipOnesToMark_one (left r : List Symbol) :
    step flipOnesToMark
        { state := MachineState.running ⟨0, by omega⟩, tape := ⟨left, Symbol.one, r⟩ } =
      { state := MachineState.running ⟨0, by omega⟩,
        tape := (⟨left, Symbol.mark, r⟩ : Tape).moveRight } := by
  unfold step; simp only
  show (let tr := flipOnesToMark.transition ⟨0, by omega⟩ (⟨left, Symbol.one, r⟩ : Tape).read
        ({ state := tr.nextState,
           tape := applyMove ((⟨left, Symbol.one, r⟩ : Tape).write tr.write) tr.move } : Config 1)) = _
  show ({ state := MachineState.running ⟨0, by omega⟩,
          tape := applyMove ((⟨left, Symbol.one, r⟩ : Tape).write Symbol.mark) Direction.right }
            : Config 1) = _
  rfl

/-- `flipOnesToMark` at `mark`: halt-accept, stay. -/
theorem step_flipOnesToMark_mark (t : Tape) (h : t.head = Symbol.mark) :
    step flipOnesToMark
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := flipOnesToMark.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 1) = _
  have h_write : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- **Relabel run.** From the head `one` with `n` more `one`s then a `mark`, flip all
    `n + 1` `one`s to `mark`s, halting on that trailing `mark`. By induction on `n` via
    `RunTo.consStep` (mirror of `flipBlanksToOne_run`). -/
theorem flipOnesToMark_run (n : Nat) (left rest : List Symbol) :
    RunTo flipOnesToMark
      ⟨left, Symbol.one, List.replicate n Symbol.one ++ Symbol.mark :: rest⟩
      ⟨List.replicate (n + 1) Symbol.mark ++ left, Symbol.mark, rest⟩ := by
  induction n generalizing left with
  | zero =>
      refine RunTo.consStep flipOnesToMark
        (t' := ⟨Symbol.mark :: left, Symbol.mark, rest⟩) ?_ ?_
      · exact step_flipOnesToMark_one left _
      · exact RunTo.ofStep flipOnesToMark
          (step_flipOnesToMark_mark ⟨Symbol.mark :: left, Symbol.mark, rest⟩ rfl)
  | succ n ih =>
      refine RunTo.consStep flipOnesToMark
        (t' := ⟨Symbol.mark :: left, Symbol.one,
                 List.replicate n Symbol.one ++ Symbol.mark :: rest⟩) ?_ ?_
      · exact step_flipOnesToMark_one left _
      · have hih := ih (Symbol.mark :: left)
        rw [show List.replicate (n + 1 + 1) Symbol.mark ++ left
              = List.replicate (n + 1) Symbol.mark ++ Symbol.mark :: left from by
              rw [← replicate_snoc Symbol.mark (n + 1), List.append_assoc,
                  List.singleton_append]]
        exact hih

/-- **Leftward relabel gadget** (1-state): `one → mark` move **left**, else halt. The
    LEFT-moving mirror of `flipOnesToMark`. Sweeps an accumulator `one^B` (head on its
    RIGHTMOST `one`) into `mark^B` cells deposited to the head's RIGHT — the orientation
    `budgetTapeFor` needs (budget marks right of the head). -/
def flipOnesToMarkLeft : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.one => { nextState := MachineState.running ⟨0, by omega⟩,
                      write := Symbol.mark, move := Direction.left }
    | s => { nextState := MachineState.halted HaltState.accept,
             write := s, move := Direction.stay }

/-- `flipOnesToMarkLeft` at `one`: write `mark`, move left, stay running. -/
theorem step_flipOnesToMarkLeft_one (left r : List Symbol) :
    step flipOnesToMarkLeft
        { state := MachineState.running ⟨0, by omega⟩, tape := ⟨left, Symbol.one, r⟩ } =
      { state := MachineState.running ⟨0, by omega⟩,
        tape := (⟨left, Symbol.mark, r⟩ : Tape).moveLeft } := by
  unfold step; simp only
  show (let tr := flipOnesToMarkLeft.transition ⟨0, by omega⟩ (⟨left, Symbol.one, r⟩ : Tape).read
        ({ state := tr.nextState,
           tape := applyMove ((⟨left, Symbol.one, r⟩ : Tape).write tr.write) tr.move } : Config 1)) = _
  show ({ state := MachineState.running ⟨0, by omega⟩,
          tape := applyMove ((⟨left, Symbol.one, r⟩ : Tape).write Symbol.mark) Direction.left }
            : Config 1) = _
  rfl

/-- `flipOnesToMarkLeft` at any non-`one` symbol `s`: halt-accept, stay. -/
theorem step_flipOnesToMarkLeft_halt (left right : List Symbol) (s : Symbol)
    (h : s ≠ Symbol.one) :
    step flipOnesToMarkLeft
        { state := MachineState.running ⟨0, by omega⟩, tape := ⟨left, s, right⟩ } =
      { state := MachineState.halted HaltState.accept, tape := ⟨left, s, right⟩ } := by
  cases s with
  | one => exact absurd rfl h
  | zero => rfl
  | blank => rfl
  | mark => rfl

/-- **Leftward relabel run.** From the head on the RIGHTMOST `one` of a block `one^(n+1)`
    (with `n` more `one`s to the left, then a non-`one` boundary `s`), flip all `n + 1`
    `one`s to `mark`s moving left, depositing `mark^(n+1)` onto the head's right and
    halting on `s`. By induction on `n` via `RunTo.consStep` (mirror of `flipOnesToMark_run`). -/
theorem flipOnesToMarkLeft_run (n : Nat) (s : Symbol) (pre right : List Symbol)
    (h_s : s ≠ Symbol.one) :
    RunTo flipOnesToMarkLeft
      ⟨List.replicate n Symbol.one ++ s :: pre, Symbol.one, right⟩
      ⟨pre, s, List.replicate (n + 1) Symbol.mark ++ right⟩ := by
  induction n generalizing right with
  | zero =>
      refine RunTo.consStep flipOnesToMarkLeft
        (t' := ⟨pre, s, Symbol.mark :: right⟩) ?_ ?_
      · have h := step_flipOnesToMarkLeft_one (s :: pre) right
        simpa [Tape.moveLeft] using h
      · exact RunTo.ofStep flipOnesToMarkLeft
          (step_flipOnesToMarkLeft_halt pre (Symbol.mark :: right) s h_s)
  | succ n ih =>
      refine RunTo.consStep flipOnesToMarkLeft
        (t' := ⟨List.replicate n Symbol.one ++ s :: pre, Symbol.one, Symbol.mark :: right⟩) ?_ ?_
      · have h := step_flipOnesToMarkLeft_one (List.replicate (n + 1) Symbol.one ++ s :: pre) right
        have heq : (⟨List.replicate (n + 1) Symbol.one ++ s :: pre, Symbol.mark, right⟩ : Tape).moveLeft
            = ⟨List.replicate n Symbol.one ++ s :: pre, Symbol.one, Symbol.mark :: right⟩ := by
          rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
        rw [heq] at h; exact h
      · have hih := ih (Symbol.mark :: right)
        rw [show List.replicate (n + 1 + 1) Symbol.mark ++ right
              = List.replicate (n + 1) Symbol.mark ++ Symbol.mark :: right from by
              rw [← replicate_snoc Symbol.mark (n + 1), List.append_assoc,
                  List.singleton_append]]
        exact hih

/-- **`flipOnesToMarkLeft` step bound (§4e/L1).** Relabeling `one^n` to budget `mark`s (moving
    left, halting on the first non-`one`) takes `≤ n + 2` steps. Mirrors `flipOnesToMarkLeft_run`
    with `runBounded_consStep`. -/
theorem flipOnesToMarkLeft_runBounded (n : Nat) (s : Symbol) (pre right : List Symbol)
    (h_s : s ≠ Symbol.one) {B : Nat} (hB : n + 2 ≤ B) :
    RunBounded flipOnesToMarkLeft
      ⟨List.replicate n Symbol.one ++ s :: pre, Symbol.one, right⟩
      ⟨pre, s, List.replicate (n + 1) Symbol.mark ++ right⟩ B := by
  refine runBounded_mono hB ?_
  clear hB
  induction n generalizing right with
  | zero =>
      refine runBounded_consStep flipOnesToMarkLeft (t' := ⟨pre, s, Symbol.mark :: right⟩) ?_ ?_
      · have h := step_flipOnesToMarkLeft_one (s :: pre) right
        simpa [Tape.moveLeft] using h
      · exact runBounded_of_step flipOnesToMarkLeft _ _ 1
          (step_flipOnesToMarkLeft_halt pre (Symbol.mark :: right) s h_s) (Nat.le_refl 1)
  | succ n ih =>
      refine runBounded_consStep flipOnesToMarkLeft
        (t' := ⟨List.replicate n Symbol.one ++ s :: pre, Symbol.one, Symbol.mark :: right⟩) ?_ ?_
      · have h := step_flipOnesToMarkLeft_one (List.replicate (n + 1) Symbol.one ++ s :: pre) right
        have heq : (⟨List.replicate (n + 1) Symbol.one ++ s :: pre, Symbol.mark, right⟩ : Tape).moveLeft
            = ⟨List.replicate n Symbol.one ++ s :: pre, Symbol.one, Symbol.mark :: right⟩ := by
          rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
        rw [heq] at h; exact h
      · have hih := ih (Symbol.mark :: right)
        rw [show List.replicate (n + 1 + 1) Symbol.mark ++ right
              = List.replicate (n + 1) Symbol.mark ++ Symbol.mark :: right from by
              rw [← replicate_snoc Symbol.mark (n + 1), List.append_assoc,
                  List.singleton_append]]
        exact hih

/-- **`measureLen` = `phase3b1`: the length measure.** From `initTape input` (nonempty)
    it produces `⟨input.reverse ++ [mark], mark, gapPat n ++ [mark]⟩` — the input
    **preserved** (reversed, matching `budgetTapeFor`'s left part) and its length `n`
    measured as `gapPat n` (`n` `one`s, blank-interspersed). This is the hard "measure
    `|input|` while preserving input" step (the `measureN` blocker), already proven in
    the counter-prepender. `measureAndBudget` reuses it — no fresh preserve-count loop;
    only a `gapPat n → one^n` compaction (destructible scratch) remains for a clean
    multiplicand. -/
theorem measureLen_run (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) :
    RunTo phase3b1 (initTape (b :: rest))
      ⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark,
        gapPat (((b :: rest).map bitToSymbol).reverse).length ++ [Symbol.mark]⟩ :=
  phase3b1_run b rest

-- ============================================================================
-- §11.5 (gap compaction): `gapPat n → one^n` via `innerCopy` on a gappy source
-- ============================================================================

/-- Left-storage of the gap when the head sits on a source `one` with `m` more
    `(blank one)` pairs above it (nearest-first), then the boundary `Lb`. Since
    `gapPat (k+1) = gapPat k ++ [blank, one]`, consuming the gap right-to-left makes
    `innerCopy` apply with this left shape. -/
def gapLeftPairs : Nat → List Symbol → List Symbol
  | 0, Lb => Symbol.blank :: Lb
  | m + 1, Lb => Symbol.blank :: Symbol.one :: gapLeftPairs m Lb

/-- **Compaction body, recursive step.** One `innerCopyBody` iteration consumes the
    head gap-`one`, appends a clean `one` to `out`, and skips the consumed cell + the
    pair-`blank` to the next source `one`. `out += 1`, consumed `+= 2`. -/
theorem compactBody_run_step (m c out : Nat) (Lc : List Symbol) :
    RunTo innerCopyBody
      { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := gapLeftPairs m (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate (c + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
  have h1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.one,
          right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one })
    simpa [applyMove, Tape.write] using h
  have hr5 := rest5_run_gen (gapLeftPairs (m + 1) (Symbol.mark :: Lc)) c out
  have hwln := walkLeftToNonblank_run_gen (c + 1) Symbol.one (gapLeftPairs m (Symbol.mark :: Lc))
    (Symbol.mark :: List.replicate (out + 1) Symbol.one) (by decide)
  rw [show List.replicate (c + 1) Symbol.blank ++ [Symbol.one] ++ gapLeftPairs m (Symbol.mark :: Lc)
        = List.replicate c Symbol.blank ++ gapLeftPairs (m + 1) (Symbol.mark :: Lc) from by
      show _ = List.replicate c Symbol.blank ++ (Symbol.blank :: Symbol.one :: gapLeftPairs m (Symbol.mark :: Lc))
      rw [List.append_assoc, List.singleton_append, ← replicate_blank_cons_eq]] at hwln
  exact RunTo.seq h1 (RunTo.seq hr5 hwln)

/-- **Compaction body, last step.** From the final gap-`one` (boundary `mark` two
    cells left), one iteration appends a clean `one` and lands on that `mark`. -/
theorem compactBody_run_last (c out : Nat) (Lc : List Symbol) :
    RunTo innerCopyBody
      { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } := by
  have h1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
          right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one })
    simpa [applyMove, Tape.write] using h
  have hr5 := rest5_run_gen (gapLeftPairs 0 (Symbol.mark :: Lc)) c out
  have hwln := walkLeftToNonblank_run_gen (c + 1) Symbol.mark Lc
    (Symbol.mark :: List.replicate (out + 1) Symbol.one) (by decide)
  rw [show List.replicate (c + 1) Symbol.blank ++ [Symbol.mark] ++ Lc
        = List.replicate c Symbol.blank ++ gapLeftPairs 0 (Symbol.mark :: Lc) from by
      show _ = List.replicate c Symbol.blank ++ (Symbol.blank :: Symbol.mark :: Lc)
      rw [List.append_assoc, List.singleton_append, ← replicate_blank_cons_eq]] at hwln
  exact RunTo.seq h1 (RunTo.seq hr5 hwln)

/-- **Compaction body step bound (§4e/L1).** One gappy `innerCopyBody` iteration (consume a gap-one,
    skip the consumed cell + the pair-blank) halt-accepts in `≤ 2c + 2·out + 12` steps. Mirrors
    `compactBody_run_step` with `rest5_runBounded_gen` + `walkLeftToNonblank_runBounded` (over `c+1`). -/
theorem compactBody_runBounded_step (m c out : Nat) (Lc : List Symbol) {B : Nat}
    (hB : 2 * c + 2 * out + 12 ≤ B) :
    RunBounded innerCopyBody
      { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := gapLeftPairs m (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate (c + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } B := by
  have h1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have h2 := rest5_runBounded_gen (gapLeftPairs (m + 1) (Symbol.mark :: Lc)) c out
    (Nat.le_refl (c + 2 * out + 8))
  have h3 : RunBounded walkLeftToNonblank
      { left := List.replicate c Symbol.blank ++ gapLeftPairs (m + 1) (Symbol.mark :: Lc),
        head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one }
      { left := gapLeftPairs m (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate (c + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } (c + 3) := by
    have h := walkLeftToNonblank_runBounded (Symbol.mark :: List.replicate (out + 1) Symbol.one)
      (c + 1) Symbol.one (gapLeftPairs m (Symbol.mark :: Lc)) (by decide) (B := c + 3) (by simp)
    rw [show List.replicate (c + 1) Symbol.blank ++ [Symbol.one] ++ gapLeftPairs m (Symbol.mark :: Lc)
          = List.replicate c Symbol.blank ++ gapLeftPairs (m + 1) (Symbol.mark :: Lc) from by
        show _ = List.replicate c Symbol.blank ++ (Symbol.blank :: Symbol.one :: gapLeftPairs m (Symbol.mark :: Lc))
        rw [List.append_assoc, List.singleton_append, ← replicate_blank_cons_eq]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq rest5 walkLeftToNonblank) _ _ _ 1 ((c + 2 * out + 8) + (c + 3)) h1
    (seq_runBounded_compose rest5 walkLeftToNonblank _ _ _ (c + 2 * out + 8) (c + 3) h2 h3)
  exact runBounded_mono (by omega) hc

/-- **Compaction body last-iteration bound (§4e/L1).** The exit iteration (`m=0`, lands on the
    boundary `mark`) halt-accepts in `≤ 2c + 2·out + 12` steps. -/
theorem compactBody_runBounded_last (c out : Nat) (Lc : List Symbol) {B : Nat}
    (hB : 2 * c + 2 * out + 12 ≤ B) :
    RunBounded innerCopyBody
      { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } B := by
  have h1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }
      { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.blank,
        right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have h2 := rest5_runBounded_gen (gapLeftPairs 0 (Symbol.mark :: Lc)) c out
    (Nat.le_refl (c + 2 * out + 8))
  have h3 : RunBounded walkLeftToNonblank
      { left := List.replicate c Symbol.blank ++ gapLeftPairs 0 (Symbol.mark :: Lc),
        head := Symbol.blank, right := Symbol.mark :: List.replicate (out + 1) Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one } (c + 3) := by
    have h := walkLeftToNonblank_runBounded (Symbol.mark :: List.replicate (out + 1) Symbol.one)
      (c + 1) Symbol.mark Lc (by decide) (B := c + 3) (by simp)
    rw [show List.replicate (c + 1) Symbol.blank ++ [Symbol.mark] ++ Lc
          = List.replicate c Symbol.blank ++ gapLeftPairs 0 (Symbol.mark :: Lc) from by
        show _ = List.replicate c Symbol.blank ++ (Symbol.blank :: Symbol.mark :: Lc)
        rw [List.append_assoc, List.singleton_append, ← replicate_blank_cons_eq]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq rest5 walkLeftToNonblank) _ _ _ 1 ((c + 2 * out + 8) + (c + 3)) h1
    (seq_runBounded_compose rest5 walkLeftToNonblank _ _ _ (c + 2 * out + 8) (c + 3) h2 h3)
  exact runBounded_mono (by omega) hc

/-- `compactBody_run_step` packaged as a `loop_with_exit` 4-tuple. -/
theorem compactBody_running_step (m c out : Nat) (Lc : List Symbol) :
    ∃ N, steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩
        (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          { left := gapLeftPairs m (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate (c + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one }⟩
    ∧ (∀ i ≤ N, ∃ q, (steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).state
        = MachineState.running innerCopyBody.start ∧
      (steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := gapLeftPairs (m + 1) (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := compactBody_run_step m c out Lc
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => innerCopyBody_noexit _ (by simp) i⟩

/-- `compactBody_run_last` packaged as a `loop_with_exit` 4-tuple. -/
theorem compactBody_running_last (c out : Nat) (Lc : List Symbol) :
    ∃ N, steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩
        (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          { left := Lc, head := Symbol.mark,
            right := List.replicate (c + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out + 1) Symbol.one }⟩
    ∧ (∀ i ≤ N, ∃ q, (steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).state
        = MachineState.running innerCopyBody.start ∧
      (steps innerCopyBody
        ⟨MachineState.running innerCopyBody.start,
          { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate c Symbol.blank ++ Symbol.mark :: List.replicate out Symbol.one }⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := compactBody_run_last c out Lc
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => innerCopyBody_noexit _ (by simp) i⟩

/-- **Gap compaction full run** (`compactGap := innerCopy`). From the head on the
    rightmost gap-`one` with `N` more `(blank one)` pairs above (so `N + 1` pairs =
    `N + 1` `one`s), the loop appends `N + 1` clean `one`s to `out`, exiting on the
    boundary `mark`. By induction on `N` — structurally identical to `innerCopy_runTo`. -/
theorem gapCompact_run (N c0 out0 : Nat) (Lc : List Symbol) :
    RunTo innerCopy
      { left := gapLeftPairs N (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c0 + 2 * (N + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (out0 + N + 1) Symbol.one } := by
  induction N generalizing c0 out0 with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := compactBody_running_last c0 out0 Lc
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit innerCopyBody Symbol.mark)
              ⟨MachineState.running innerCopyBody.start,
                { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
                  right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩
              ((N' + 1) + 1)
            = ⟨MachineState.halted HaltState.accept,
                { left := Lc, head := Symbol.mark,
                  right := List.replicate (c0 + 2 * (0 + 1)) Symbol.blank ++
                    Symbol.mark :: List.replicate (out0 + 0 + 1) Symbol.one }⟩
        rw [show c0 + 2 * (0 + 1) = c0 + 2 from by omega, show out0 + 0 + 1 = out0 + 1 from by omega]
        rw [steps_add, loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit innerCopyBody Symbol.mark _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit innerCopyBody Symbol.mark)
            ⟨MachineState.running innerCopyBody.start,
              { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
                right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩ i).state
            = MachineState.running q
        exact loop_with_exit_running_single innerCopyBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | succ N ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := compactBody_running_step N c0 out0 Lc
      obtain ⟨M, hMhalt, hMrun⟩ := ih (c0 + 2) (out0 + 1)
      have h_iter : steps (loop_with_exit innerCopyBody Symbol.mark)
          ⟨MachineState.running innerCopyBody.start,
            { left := gapLeftPairs (N + 1) (Symbol.mark :: Lc), head := Symbol.one,
              right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩ (N' + 1)
          = ⟨MachineState.running innerCopyBody.start,
              { left := gapLeftPairs N (Symbol.mark :: Lc), head := Symbol.one,
                right := List.replicate (c0 + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out0 + 1) Symbol.one }⟩ := by
        rw [loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + M, ?_, ?_⟩
      · show steps (loop_with_exit innerCopyBody Symbol.mark)
              ⟨MachineState.running innerCopyBody.start,
                { left := gapLeftPairs (N + 1) (Symbol.mark :: Lc), head := Symbol.one,
                  right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩
              ((N' + 1) + M)
            = ⟨MachineState.halted HaltState.accept,
                { left := Lc, head := Symbol.mark,
                  right := List.replicate (c0 + 2 * ((N + 1) + 1)) Symbol.blank ++
                    Symbol.mark :: List.replicate (out0 + (N + 1) + 1) Symbol.one }⟩
        rw [steps_add, h_iter,
            show c0 + 2 * ((N + 1) + 1) = (c0 + 2) + 2 * (N + 1) from by omega,
            show out0 + (N + 1) + 1 = (out0 + 1) + N + 1 from by omega]
        exact hMhalt
      · intro i hi
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · show ∃ q, (steps (loop_with_exit innerCopyBody Symbol.mark)
              ⟨MachineState.running innerCopyBody.start,
                { left := gapLeftPairs (N + 1) (Symbol.mark :: Lc), head := Symbol.one,
                  right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩ i).state
              = MachineState.running q
          exact loop_with_exit_running_single innerCopyBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          show ∃ q, (steps (loop_with_exit innerCopyBody Symbol.mark)
              ⟨MachineState.running innerCopyBody.start,
                { left := gapLeftPairs (N + 1) (Symbol.mark :: Lc), head := Symbol.one,
                  right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩
                ((N' + 1) + i')).state = MachineState.running q
          rw [steps_add, h_iter]
          exact hMrun i' (by omega)

/-- **`gapCompact` step bound (§4e/L1).** The gappy compaction loop (`innerCopy` on `gapLeftPairs`)
    compacting `N+1` gap-pairs halt-accepts in `≤ (N+1)·(2·(c0+2N)+2·(out0+N)+12) + 1` steps
    (`O(N²)`; `c` grows by 2 / `out` by 1 per iter). Same recipe as `innerCopy_runBounded`. -/
theorem gapCompact_runBounded (N c0 out0 : Nat) (Lc : List Symbol) :
    RunBounded innerCopy
      { left := gapLeftPairs N (Symbol.mark :: Lc), head := Symbol.one,
        right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (c0 + 2 * (N + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (out0 + N + 1) Symbol.one }
      ((N + 1) * (2 * (c0 + 2 * N) + 2 * (out0 + N) + 12) + 1) := by
  have hbound : ∃ M, M ≤ (N + 1) * (2 * (c0 + 2 * N) + 2 * (out0 + N) + 12) + 1 ∧
      steps innerCopy
        ⟨MachineState.running innerCopyBody.start,
          { left := gapLeftPairs N (Symbol.mark :: Lc), head := Symbol.one,
            right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩ M
      = ⟨MachineState.halted HaltState.accept,
          { left := Lc, head := Symbol.mark,
            right := List.replicate (c0 + 2 * (N + 1)) Symbol.blank ++
              Symbol.mark :: List.replicate (out0 + N + 1) Symbol.one }⟩ := by
    induction N generalizing c0 out0 with
    | zero =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := compactBody_running_last c0 out0 Lc
        have hcount : N' + 1 ≤ 2 * c0 + 2 * out0 + 12 :=
          run_count_le_runBounded innerCopyBody
            (compactBody_runBounded_last c0 out0 Lc (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        refine ⟨(N' + 1) + 1, by omega, ?_⟩
        show steps (loop_with_exit innerCopyBody Symbol.mark)
              ⟨MachineState.running innerCopyBody.start,
                { left := gapLeftPairs 0 (Symbol.mark :: Lc), head := Symbol.one,
                  right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩
              ((N' + 1) + 1)
            = ⟨MachineState.halted HaltState.accept,
                { left := Lc, head := Symbol.mark,
                  right := List.replicate (c0 + 2 * (0 + 1)) Symbol.blank ++
                    Symbol.mark :: List.replicate (out0 + 0 + 1) Symbol.one }⟩
        rw [show c0 + 2 * (0 + 1) = c0 + 2 from by omega, show out0 + 0 + 1 = out0 + 1 from by omega]
        rw [steps_add, loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit innerCopyBody Symbol.mark _ rfl
    | succ N ih =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := compactBody_running_step N c0 out0 Lc
        have hcount : N' + 1 ≤ 2 * c0 + 2 * out0 + 12 :=
          run_count_le_runBounded innerCopyBody
            (compactBody_runBounded_step N c0 out0 Lc (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        obtain ⟨M, hMle, hM⟩ := ih (c0 + 2) (out0 + 1)
        have h_iter : steps (loop_with_exit innerCopyBody Symbol.mark)
            ⟨MachineState.running innerCopyBody.start,
              { left := gapLeftPairs (N + 1) (Symbol.mark :: Lc), head := Symbol.one,
                right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩ (N' + 1)
            = ⟨MachineState.running innerCopyBody.start,
                { left := gapLeftPairs N (Symbol.mark :: Lc), head := Symbol.one,
                  right := List.replicate (c0 + 2) Symbol.blank ++ Symbol.mark :: List.replicate (out0 + 1) Symbol.one }⟩ := by
          rw [loop_with_exit_runs_body_then_loops innerCopyBody Symbol.mark _ N'
                hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        refine ⟨(N' + 1) + M, ?_, ?_⟩
        · have hmul : (N + 1 + 1) * (2 * (c0 + 2 * (N + 1)) + 2 * (out0 + (N + 1)) + 12)
              = (N + 1) * (2 * (c0 + 2 + 2 * N) + 2 * (out0 + 1 + N) + 12)
                + (2 * (c0 + 2 + 2 * N) + 2 * (out0 + 1 + N) + 12) := by
            rw [show 2 * (c0 + 2 * (N + 1)) + 2 * (out0 + (N + 1)) + 12
                  = 2 * (c0 + 2 + 2 * N) + 2 * (out0 + 1 + N) + 12 from by omega, Nat.add_one_mul]
          rw [hmul]; omega
        · show steps (loop_with_exit innerCopyBody Symbol.mark)
                ⟨MachineState.running innerCopyBody.start,
                  { left := gapLeftPairs (N + 1) (Symbol.mark :: Lc), head := Symbol.one,
                    right := List.replicate c0 Symbol.blank ++ Symbol.mark :: List.replicate out0 Symbol.one }⟩
                ((N' + 1) + M)
              = ⟨MachineState.halted HaltState.accept,
                  { left := Lc, head := Symbol.mark,
                    right := List.replicate (c0 + 2 * ((N + 1) + 1)) Symbol.blank ++
                      Symbol.mark :: List.replicate (out0 + (N + 1) + 1) Symbol.one }⟩
          rw [steps_add, h_iter,
              show c0 + 2 * ((N + 1) + 1) = (c0 + 2) + 2 * (N + 1) from by omega,
              show out0 + (N + 1) + 1 = (out0 + 1) + N + 1 from by omega]
          exact hM
  obtain ⟨M, hMle, hMcfg⟩ := hbound
  exact runBounded_of_run_halted innerCopy _ _ _ (gapCompact_run N c0 out0 Lc)
    (steps_accept_mono innerCopy _ hMle (congrArg Config.state hMcfg))

/-- `(gapPat (k+1)).reverse = one :: blank :: (gapPat k).reverse` (the rightmost gap
    cell is `one`, then its pair `blank`). -/
theorem gapPat_reverse_succ (k : Nat) :
    (gapPat (k + 1)).reverse = Symbol.one :: Symbol.blank :: (gapPat k).reverse := by
  simp [gapPat, List.reverse_append]

/-- **`gapLeftPairs` in closed form.** The gappy left-storage is just `blank ::
    (gapPat k).reverse ++ Lb`. Used to land the head-repositioning glue exactly on
    `gapCompact_run`'s input. -/
theorem gapLeftPairs_eq (k : Nat) (Lb : List Symbol) :
    gapLeftPairs k Lb = Symbol.blank :: (gapPat k).reverse ++ Lb := by
  induction k generalizing Lb with
  | zero => simp [gapPat, gapLeftPairs]
  | succ k ih =>
      show Symbol.blank :: Symbol.one :: gapLeftPairs k Lb = _
      rw [ih, gapPat_reverse_succ]
      simp [List.cons_append]

/-- **Glue: reposition `measureLen`'s output onto the rightmost gap-`one`.** From
    `⟨L0, mark, gapPat (k+1) ++ [mark]⟩` (head on the gap's left boundary `mark`),
    `moveRightOnce` + `walkRightToMark` + `moveLeftOnce` lands on the rightmost gap
    `one` with the `gapLeftPairs k (mark :: L0)` left that `gapCompact_run` expects. -/
def gapReposition : TM (1 + (1 + 1)) :=
  PNP.TM.seq moveRightOnce (PNP.TM.seq walkRightToMark moveLeftOnce)

theorem gapReposition_run (k : Nat) (L0 : List Symbol) :
    RunTo gapReposition
      { left := L0, head := Symbol.mark, right := gapPat (k + 1) ++ [Symbol.mark] }
      { left := gapLeftPairs k (Symbol.mark :: L0), head := Symbol.one, right := [Symbol.mark] } := by
  obtain ⟨tl, h_gap, h_tl_mf⟩ := gapPat_succ_blank_head k
  -- step 1: moveRight onto the gap's leading blank
  have h1 : RunTo moveRightOnce
      { left := L0, head := Symbol.mark, right := gapPat (k + 1) ++ [Symbol.mark] }
      { left := Symbol.mark :: L0, head := Symbol.blank, right := tl ++ [Symbol.mark] } := by
    have heq : Tape.moveRight
          { left := L0, head := Symbol.mark, right := gapPat (k + 1) ++ [Symbol.mark] }
        = { left := Symbol.mark :: L0, head := Symbol.blank, right := tl ++ [Symbol.mark] } := by
      rw [h_gap]; simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := L0, head := Symbol.mark, right := gapPat (k + 1) ++ [Symbol.mark] })
    rw [heq] at h; exact h
  -- step 2: walk right across the gap to the trailing mark
  have h2 : RunTo walkRightToMark
      { left := Symbol.mark :: L0, head := Symbol.blank, right := tl ++ [Symbol.mark] }
      { left := tl.reverse ++ Symbol.blank :: Symbol.mark :: L0, head := Symbol.mark, right := [] } :=
    walkRightToMark_run (Symbol.mark :: L0) tl Symbol.blank [] (by decide) h_tl_mf
  -- step 3: moveLeft onto the rightmost gap one
  have heq : tl.reverse ++ Symbol.blank :: Symbol.mark :: L0
      = Symbol.one :: gapLeftPairs k (Symbol.mark :: L0) := by
    have hb : tl.reverse ++ [Symbol.blank] = (gapPat (k + 1)).reverse := by
      rw [h_gap]; simp
    calc tl.reverse ++ Symbol.blank :: Symbol.mark :: L0
        = (tl.reverse ++ [Symbol.blank]) ++ Symbol.mark :: L0 := by simp
      _ = (gapPat (k + 1)).reverse ++ Symbol.mark :: L0 := by rw [hb]
      _ = Symbol.one :: Symbol.blank :: (gapPat k).reverse ++ Symbol.mark :: L0 := by
            rw [gapPat_reverse_succ]
      _ = Symbol.one :: gapLeftPairs k (Symbol.mark :: L0) := by rw [gapLeftPairs_eq]; rfl
  have h3 : RunTo moveLeftOnce
      { left := tl.reverse ++ Symbol.blank :: Symbol.mark :: L0, head := Symbol.mark, right := [] }
      { left := gapLeftPairs k (Symbol.mark :: L0), head := Symbol.one, right := [Symbol.mark] } := by
    have hml : Tape.moveLeft
          { left := tl.reverse ++ Symbol.blank :: Symbol.mark :: L0, head := Symbol.mark, right := [] }
        = { left := gapLeftPairs k (Symbol.mark :: L0), head := Symbol.one, right := [Symbol.mark] } := by
      rw [heq]; simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := tl.reverse ++ Symbol.blank :: Symbol.mark :: L0, head := Symbol.mark, right := [] })
    rw [hml] at h; exact h
  exact RunTo.seq h1 (RunTo.seq h2 h3)

/-- **`gapReposition` step bound (§4e/L1).** The 3-gadget nav (`moveRightOnce·walkRightToMark·
    moveLeftOnce`) from the gap boundary to the rightmost gap-`one` halt-accepts in `≤ 2k+5` steps
    (linear in the gap width). Mirrors `gapReposition_run`; the walk length uses `gapPat_length`. -/
theorem gapReposition_runBounded (k : Nat) (L0 : List Symbol) {B : Nat} (hB : 2 * k + 5 ≤ B) :
    RunBounded gapReposition
      { left := L0, head := Symbol.mark, right := gapPat (k + 1) ++ [Symbol.mark] }
      { left := gapLeftPairs k (Symbol.mark :: L0), head := Symbol.one, right := [Symbol.mark] } B := by
  obtain ⟨tl, h_gap, h_tl_mf⟩ := gapPat_succ_blank_head k
  have htl_len : tl.length = 2 * k + 1 := by
    have h := congrArg List.length h_gap
    rw [gapPat_length] at h
    simp only [List.length_cons] at h
    omega
  have h1 : RunBounded moveRightOnce
      { left := L0, head := Symbol.mark, right := gapPat (k + 1) ++ [Symbol.mark] }
      { left := Symbol.mark :: L0, head := Symbol.blank, right := tl ++ [Symbol.mark] } 1 := by
    have heq : Tape.moveRight
          { left := L0, head := Symbol.mark, right := gapPat (k + 1) ++ [Symbol.mark] }
        = { left := Symbol.mark :: L0, head := Symbol.blank, right := tl ++ [Symbol.mark] } := by
      rw [h_gap]; simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h2 : RunBounded walkRightToMark
      { left := Symbol.mark :: L0, head := Symbol.blank, right := tl ++ [Symbol.mark] }
      { left := tl.reverse ++ Symbol.blank :: Symbol.mark :: L0, head := Symbol.mark, right := [] }
      (tl.length + 2) :=
    walkRightToMark_runBounded (Symbol.mark :: L0) tl Symbol.blank [] (by decide) h_tl_mf
      (B := tl.length + 2) (Nat.le_refl _)
  have h3 : RunBounded moveLeftOnce
      { left := tl.reverse ++ Symbol.blank :: Symbol.mark :: L0, head := Symbol.mark, right := [] }
      { left := gapLeftPairs k (Symbol.mark :: L0), head := Symbol.one, right := [Symbol.mark] } 1 := by
    have heq2 : tl.reverse ++ Symbol.blank :: Symbol.mark :: L0
        = Symbol.one :: gapLeftPairs k (Symbol.mark :: L0) := by
      have hb : tl.reverse ++ [Symbol.blank] = (gapPat (k + 1)).reverse := by rw [h_gap]; simp
      calc tl.reverse ++ Symbol.blank :: Symbol.mark :: L0
          = (tl.reverse ++ [Symbol.blank]) ++ Symbol.mark :: L0 := by simp
        _ = (gapPat (k + 1)).reverse ++ Symbol.mark :: L0 := by rw [hb]
        _ = Symbol.one :: Symbol.blank :: (gapPat k).reverse ++ Symbol.mark :: L0 := by
              rw [gapPat_reverse_succ]
        _ = Symbol.one :: gapLeftPairs k (Symbol.mark :: L0) := by rw [gapLeftPairs_eq]; rfl
    have hml : Tape.moveLeft
          { left := tl.reverse ++ Symbol.blank :: Symbol.mark :: L0, head := Symbol.mark, right := [] }
        = { left := gapLeftPairs k (Symbol.mark :: L0), head := Symbol.one, right := [Symbol.mark] } := by
      rw [heq2]; simp [Tape.moveLeft]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) hml)) (Nat.le_refl 1)
  have hc := seq_runBounded_compose moveRightOnce _ _ _ _ 1 _ h1
    (seq_runBounded_compose walkRightToMark moveLeftOnce _ _ _ (tl.length + 2) 1 h2 h3)
  exact runBounded_mono (by omega) hc

/-- **Reposition + compact**: from the gap boundary `⟨L0, mark, gapPat (k+1) ++ [mark]⟩`
    walk to the rightmost gap-`one` then compact, yielding `one^(k+1)` (= `one^n`) past
    the spent gap (`blank^(2n)`) and a separator `mark`, with `L0` (the preserved input)
    intact on the left. The clean length-`n` multiplicand for Horner. -/
def gapMeasureCompact := PNP.TM.seq gapReposition innerCopy

theorem gapMeasureCompact_run (k : Nat) (L0 : List Symbol) :
    RunTo gapMeasureCompact
      { left := L0, head := Symbol.mark, right := gapPat (k + 1) ++ [Symbol.mark] }
      { left := L0, head := Symbol.mark,
        right := List.replicate (2 * (k + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (k + 1) Symbol.one } := by
  have h := RunTo.seq (gapReposition_run k L0) (gapCompact_run k 0 0 L0)
  simpa only [Nat.zero_add] using h

/-- **`gapMeasureCompact` step bound (§4e/L1).** `gapReposition · innerCopy`(gappy) compacts the
    gap into `one^(k+1)` in `≤ (2k+5) + ((k+1)·(2·(2k)+2·k+12)+1)` steps = `O(k²)`. -/
theorem gapMeasureCompact_runBounded (k : Nat) (L0 : List Symbol) {B : Nat}
    (hB : (2 * k + 5) + ((k + 1) * (2 * (0 + 2 * k) + 2 * (0 + k) + 12) + 1) ≤ B) :
    RunBounded gapMeasureCompact
      { left := L0, head := Symbol.mark, right := gapPat (k + 1) ++ [Symbol.mark] }
      { left := L0, head := Symbol.mark,
        right := List.replicate (2 * (k + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (k + 1) Symbol.one } B := by
  have h1 := gapReposition_runBounded k L0 (Nat.le_refl _)
  have h2 := gapCompact_runBounded k 0 0 L0
  rw [show (0 : Nat) + 2 * (k + 1) = 2 * (k + 1) from by omega,
      show (0 : Nat) + k + 1 = k + 1 from by omega] at h2
  simp only [List.replicate_zero, List.nil_append] at h2
  exact runBounded_mono hB
    (seq_runBounded_compose gapReposition innerCopy _ _ _ (2 * k + 5)
      ((k + 1) * (2 * (0 + 2 * k) + 2 * (0 + k) + 12) + 1) h1 h2)

/-- **The full length measure** (`measureLen`/`phase3b1` then reposition+compact).
    From `initTape input` (nonempty, `input = b :: rest`, so `n = rest.length + 1`) it
    yields `⟨input.reverse ++ [mark], mark, blank^(2n) ++ mark :: one^n⟩`: the input
    PRESERVED & reversed (= `budgetTapeFor`'s left) and `n = |input|` as a clean unary
    `one^n` block (the Horner multiplicand), past `2n` blanks of spent gap. -/
def measureN := PNP.TM.seq phase3b1 gapMeasureCompact

theorem measureN_run (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) :
    RunTo measureN (initTape (b :: rest))
      ⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark,
        List.replicate (2 * (rest.length + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (rest.length + 1) Symbol.one⟩ := by
  have hlen : (((b :: rest).map bitToSymbol).reverse).length = rest.length + 1 := by simp
  have h1 := measureLen_run b rest
  rw [hlen] at h1
  exact RunTo.seq h1
    (gapMeasureCompact_run rest.length (((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark]))

/-- **`measureN` step bound (§4e/L1) — FIRST MEASURE PHASE COMPLETE.** The length-measure front-end
    (`phase3b1 · gapMeasureCompact`) halt-accepts in poly steps (`phase3b1_runBounded` from
    `CounterPrependerSteps` + `gapMeasureCompact_runBounded`). All `measureN` loops bounded. -/
theorem measureN_runBounded (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) {B : Nat}
    (hB : ((((rest.length + 5) + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1))
            + ((5 * rest.length + 15) + ((rest.length + 1) * (6 * rest.length + 21) + 1)))
          + (1 + (2 * rest.length + 3)))
        + ((2 * rest.length + 5)
            + ((rest.length + 1) * (2 * (0 + 2 * rest.length) + 2 * (0 + rest.length) + 12) + 1)) ≤ B) :
    RunBounded measureN (initTape (b :: rest))
      ⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark,
        List.replicate (2 * (rest.length + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (rest.length + 1) Symbol.one⟩ B := by
  have hlen : (((b :: rest).map bitToSymbol).reverse).length = rest.length + 1 := by simp
  have h1 := phase3b1_runBounded b rest (Nat.le_refl _)
  rw [hlen] at h1
  have h2 := gapMeasureCompact_runBounded rest.length
    (((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark]) (Nat.le_refl _)
  exact runBounded_mono hB (seq_runBounded_compose phase3b1 gapMeasureCompact _ _ _ _ _ h1 h2)

-- ============================================================================
-- §11.5 (slide): move the master `one^n` rightward past `out` (Horner reposition)
-- ============================================================================

/-- **Slide body** (9 gadgets): consume the rightmost master `one`, deposit a `one`
    at the far right (past `out` + the separator), then walk back across the deposit
    and `out` to the next master `one`. The extra `walkLeftToMark`+`moveLeftOnce` (vs
    `innerCopyBody`) crosses the embedded out/master separator. -/
def slideRest8 :=
  PNP.TM.seq walkRightToMark
    (PNP.TM.seq walkRightToBlank
      (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay)
        (PNP.TM.seq walkLeftToMark
          (PNP.TM.seq moveLeftOnce
            (PNP.TM.seq walkLeftToMark moveLeftOnce)))))

def slideBody :=
  PNP.TM.seq (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq slideRest8 walkLeftToNonblank)

/-- The slide invariant: head on the rightmost remaining master `one` (`J` more above),
    `k` consumed master cells, `out = one^(bo+1)`, `d` deposited. -/
def slideInv (J k bo d : Nat) (Lc : List Symbol) : Tape :=
  { left := List.replicate J Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
    right := List.replicate k Symbol.blank ++ Symbol.mark ::
      (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) }

/-- Shared gadgets 1–8 of `slideBody` (everything but the final `walkLeftToNonblank`),
    parametrized by the master-left `ML` (`= one^J ++ mark::Lc`). Lands head on the
    first consumed `blank` with the deposit grown to `one^(d+1)`. -/
theorem slideRest8_run (ML : List Symbol) (k bo d : Nat) :
    RunTo slideRest8
      { left := ML, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) }
      { left := List.replicate k Symbol.blank ++ ML, head := Symbol.blank,
        right := Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) } := by
  -- 2: walkRightToMark over the consumed blanks to mark_R
  have h2 : RunTo walkRightToMark
      { left := ML, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) }
      { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
        right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one } := by
    have h := walkRightToMark_run ML (List.replicate k Symbol.blank) Symbol.blank
      (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rwa [List.reverse_replicate] at h
  -- 3: walkRightToBlank across out + sep + deposit to the end
  have h3 : RunTo walkRightToBlank
      { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
        right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one }
      { left := List.replicate d Symbol.one ++ Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++
          Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML)),
        head := Symbol.blank, right := [] } := by
    have h := walkRightToBlank_run_gen (List.replicate k Symbol.blank ++ Symbol.blank :: ML)
      (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) Symbol.mark
      (by decide)
      (by intro s hs
          simp only [List.mem_append, List.mem_cons] at hs
          rcases hs with h | h | h
          · rw [List.eq_of_mem_replicate h]; decide
          · rw [h]; decide
          · rw [List.eq_of_mem_replicate h]; decide)
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] using h
  -- 4: append a one to the deposit (now one^(d+1))
  have h4 : RunTo (writeAndHalt Symbol.one Direction.stay)
      { left := List.replicate d Symbol.one ++ Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++
          Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML)),
        head := Symbol.blank, right := [] }
      { left := List.replicate d Symbol.one ++ Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++
          Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML)),
        head := Symbol.one, right := [] } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        { left := List.replicate d Symbol.one ++ Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++
            Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML)),
          head := Symbol.blank, right := [] })
    simpa [applyMove, Tape.write] using h
  -- 5: walk left across the deposit to the sep mark
  have h5 : RunTo walkLeftToMark
      { left := List.replicate d Symbol.one ++ Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++
          Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML)),
        head := Symbol.one, right := [] }
      { left := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
        head := Symbol.mark, right := List.replicate (d + 1) Symbol.one } := by
    have h := walkLeftToMark_run (List.replicate d Symbol.one)
      ([] : List Symbol) Symbol.one
      (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML))
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_snoc] at h
    exact h
  -- 6: step left onto out's rightmost one
  have h6 : RunTo moveLeftOnce
      { left := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
        head := Symbol.mark, right := List.replicate (d + 1) Symbol.one }
      { left := List.replicate bo Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
        head := Symbol.one, right := Symbol.mark :: List.replicate (d + 1) Symbol.one } := by
    have heq : Tape.moveLeft
          { left := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
            head := Symbol.mark, right := List.replicate (d + 1) Symbol.one }
        = { left := List.replicate bo Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
            head := Symbol.one, right := Symbol.mark :: List.replicate (d + 1) Symbol.one } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
        head := Symbol.mark, right := List.replicate (d + 1) Symbol.one })
    rw [heq] at h; exact h
  -- 7: walk left across out to mark_R
  have h7 : RunTo walkLeftToMark
      { left := List.replicate bo Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
        head := Symbol.one, right := Symbol.mark :: List.replicate (d + 1) Symbol.one }
      { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
        right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one } := by
    have h := walkLeftToMark_run (List.replicate bo Symbol.one)
      (Symbol.mark :: List.replicate (d + 1) Symbol.one) Symbol.one
      (List.replicate k Symbol.blank ++ Symbol.blank :: ML)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate,
      replicate_cons_eq Symbol.one bo (Symbol.mark :: List.replicate (d + 1) Symbol.one)] at h
    exact h
  -- 8: step left onto the first consumed blank
  have h8 : RunTo moveLeftOnce
      { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
        right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one }
      { left := List.replicate k Symbol.blank ++ ML, head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) } := by
    have heq : Tape.moveLeft
          { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
            right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one }
        = { left := List.replicate k Symbol.blank ++ ML, head := Symbol.blank,
            right := Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) } := by
      rw [replicate_blank_cons_eq]
      simp [Tape.moveLeft, List.replicate_succ, List.cons_append]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
        right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one })
    rw [heq] at h; exact h
  exact RunTo.seq h2 (RunTo.seq h3 (RunTo.seq h4 (RunTo.seq h5 (RunTo.seq h6 (RunTo.seq h7 h8)))))

/-- **`slideRest8` step bound (§4e/L1).** The 7-gadget composite (gadgets 2–8 of `slideBody`:
    walk-to-mark · walk-to-blank · append-one · walk-back · step-left · walk-back · step-left)
    halt-accepts in `≤ k + 2·bo + 2·d + 13` steps. Mirrors `slideRest8_run` with the
    `walk*_runBounded` leaves and `seq_runBounded_compose`. -/
theorem slideRest8_runBounded (ML : List Symbol) (k bo d : Nat) {B : Nat}
    (hB : k + 2 * bo + 2 * d + 13 ≤ B) :
    RunBounded slideRest8
      { left := ML, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) }
      { left := List.replicate k Symbol.blank ++ ML, head := Symbol.blank,
        right := Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) } B := by
  -- 2: walkRightToMark over the consumed blanks to mark_R
  have h2 : RunBounded walkRightToMark
      { left := ML, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) }
      { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
        right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one } (k + 2) := by
    have h := walkRightToMark_runBounded ML (List.replicate k Symbol.blank) Symbol.blank
      (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := k + 2) (by simp)
    rwa [List.reverse_replicate] at h
  -- 3: walkRightToBlank across out + sep + deposit to the end
  have h3 : RunBounded walkRightToBlank
      { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
        right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one }
      { left := List.replicate d Symbol.one ++ Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++
          Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML)),
        head := Symbol.blank, right := [] } (bo + d + 4) := by
    have h := walkRightToBlank_runBounded (List.replicate k Symbol.blank ++ Symbol.blank :: ML)
      (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) Symbol.mark
      (by decide)
      (by intro s hs
          simp only [List.mem_append, List.mem_cons] at hs
          rcases hs with h | h | h
          · rw [List.eq_of_mem_replicate h]; decide
          · rw [h]; decide
          · rw [List.eq_of_mem_replicate h]; decide)
      (B := bo + d + 4) (by simp only [List.length_append, List.length_cons, List.length_replicate]; omega)
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] using h
  -- 4: append a one to the deposit (now one^(d+1))
  have h4 : RunBounded (writeAndHalt Symbol.one Direction.stay)
      { left := List.replicate d Symbol.one ++ Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++
          Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML)),
        head := Symbol.blank, right := [] }
      { left := List.replicate d Symbol.one ++ Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++
          Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML)),
        head := Symbol.one, right := [] } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.one Direction.stay _) (Nat.le_refl 1)
  -- 5: walk left across the deposit to the sep mark
  have h5 : RunBounded walkLeftToMark
      { left := List.replicate d Symbol.one ++ Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++
          Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML)),
        head := Symbol.one, right := [] }
      { left := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
        head := Symbol.mark, right := List.replicate (d + 1) Symbol.one } (d + 2) := by
    have h := walkLeftToMark_runBounded (List.replicate d Symbol.one) ([] : List Symbol) Symbol.one
      (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML))
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := d + 2) (by simp)
    rwa [List.reverse_replicate, replicate_snoc] at h
  -- 6: step left onto out's rightmost one
  have h6 : RunBounded moveLeftOnce
      { left := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
        head := Symbol.mark, right := List.replicate (d + 1) Symbol.one }
      { left := List.replicate bo Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
        head := Symbol.one, right := Symbol.mark :: List.replicate (d + 1) Symbol.one } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
            head := Symbol.mark, right := List.replicate (d + 1) Symbol.one }
        = { left := List.replicate bo Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
            head := Symbol.one, right := Symbol.mark :: List.replicate (d + 1) Symbol.one } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  -- 7: walk left across out to mark_R
  have h7 : RunBounded walkLeftToMark
      { left := List.replicate bo Symbol.one ++ Symbol.mark :: (List.replicate k Symbol.blank ++ Symbol.blank :: ML),
        head := Symbol.one, right := Symbol.mark :: List.replicate (d + 1) Symbol.one }
      { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
        right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one } (bo + 2) := by
    have h := walkLeftToMark_runBounded (List.replicate bo Symbol.one)
      (Symbol.mark :: List.replicate (d + 1) Symbol.one) Symbol.one
      (List.replicate k Symbol.blank ++ Symbol.blank :: ML)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := bo + 2) (by simp)
    rw [List.reverse_replicate,
      replicate_cons_eq Symbol.one bo (Symbol.mark :: List.replicate (d + 1) Symbol.one)] at h
    exact h
  -- 8: step left onto the first consumed blank
  have h8 : RunBounded moveLeftOnce
      { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
        right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one }
      { left := List.replicate k Symbol.blank ++ ML, head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate k Symbol.blank ++ Symbol.blank :: ML, head := Symbol.mark,
            right := List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one }
        = { left := List.replicate k Symbol.blank ++ ML, head := Symbol.blank,
            right := Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) } := by
      rw [replicate_blank_cons_eq]
      simp [Tape.moveLeft, List.replicate_succ, List.cons_append]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have hc := seq_runBounded_compose walkRightToMark
    (PNP.TM.seq walkRightToBlank (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay)
      (PNP.TM.seq walkLeftToMark (PNP.TM.seq moveLeftOnce (PNP.TM.seq walkLeftToMark moveLeftOnce)))))
    _ _ _ (k + 2)
    ((bo + d + 4) + (1 + ((d + 2) + (1 + ((bo + 2) + 1))))) h2
    (seq_runBounded_compose walkRightToBlank _ _ _ _ (bo + d + 4) (1 + ((d + 2) + (1 + ((bo + 2) + 1)))) h3
      (seq_runBounded_compose (writeAndHalt Symbol.one Direction.stay) _ _ _ _ 1 ((d + 2) + (1 + ((bo + 2) + 1))) h4
        (seq_runBounded_compose walkLeftToMark _ _ _ _ (d + 2) (1 + ((bo + 2) + 1)) h5
          (seq_runBounded_compose moveLeftOnce _ _ _ _ 1 ((bo + 2) + 1) h6
            (seq_runBounded_compose walkLeftToMark moveLeftOnce _ _ _ (bo + 2) 1 h7 h8)))))
  exact runBounded_mono (by omega) hc

/-- **Slide body, recursive step.** `slideInv (j+1) k bo d → slideInv j (k+1) bo (d+1)`:
    one master `one` moved to the deposit. -/
theorem slideBody_run_step (j k bo d : Nat) (Lc : List Symbol) :
    RunTo slideBody (slideInv (j + 1) k bo d Lc) (slideInv j (k + 1) bo (d + 1) Lc) := by
  have h1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) }
      { left := List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
          right := List.replicate k Symbol.blank ++ Symbol.mark ::
            (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) })
    simpa [applyMove, Tape.write] using h
  have hr8 := slideRest8_run (List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc) k bo d
  have h9 := walkLeftToNonblank_run_gen k Symbol.one (List.replicate j Symbol.one ++ Symbol.mark :: Lc)
    (Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one))
    (by decide)
  rw [show List.replicate k Symbol.blank ++ [Symbol.one] ++ (List.replicate j Symbol.one ++ Symbol.mark :: Lc)
        = List.replicate k Symbol.blank ++ (List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc) from by
      rw [List.append_assoc, List.singleton_append, ← List.cons_append, ← List.replicate_succ]] at h9
  exact RunTo.seq h1 (RunTo.seq hr8 h9)

/-- **Slide body, last step.** `slideInv 0 k bo d →` exit on `mark_L` (master exhausted). -/
theorem slideBody_run_last (k bo d : Nat) (Lc : List Symbol) :
    RunTo slideBody (slideInv 0 k bo d Lc)
      { left := Lc, head := Symbol.mark,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) } := by
  have h1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate 0 Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) }
      { left := List.replicate 0 Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := List.replicate 0 Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
          right := List.replicate k Symbol.blank ++ Symbol.mark ::
            (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) })
    simpa [applyMove, Tape.write] using h
  have hr8 := slideRest8_run (List.replicate 0 Symbol.one ++ Symbol.mark :: Lc) k bo d
  have h9 := walkLeftToNonblank_run_gen k Symbol.mark Lc
    (Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one))
    (by decide)
  rw [show List.replicate k Symbol.blank ++ [Symbol.mark] ++ Lc
        = List.replicate k Symbol.blank ++ (List.replicate 0 Symbol.one ++ Symbol.mark :: Lc) from by
      simp [List.append_assoc, List.singleton_append]] at h9
  exact RunTo.seq h1 (RunTo.seq hr8 h9)

/-- The slide body never re-hits its start reading `mark` (leading 1-step gadget). -/
theorem slideBody_noexit (t : Tape) (h_head : t.head ≠ Symbol.mark) (i : Nat) :
    ¬((steps slideBody ⟨MachineState.running slideBody.start, t⟩ i).state
        = MachineState.running slideBody.start ∧
      (steps slideBody ⟨MachineState.running slideBody.start, t⟩ i).tape.read = Symbol.mark) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact seq_state_ne_start_after_one (writeAndHalt Symbol.blank Direction.stay)
        (PNP.TM.seq slideRest8 walkLeftToNonblank) t
        (congrArg Config.state (step_writeAndHalt Symbol.blank Direction.stay t)) k hstate

/-- `slideBody_run_step` packaged as a `loop_with_exit` 4-tuple. -/
theorem slideBody_running_step (j k bo d : Nat) (Lc : List Symbol) :
    ∃ N, steps slideBody ⟨MachineState.running slideBody.start, slideInv (j + 1) k bo d Lc⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, slideInv j (k + 1) bo (d + 1) Lc⟩
    ∧ (∀ i ≤ N, ∃ q, (steps slideBody
        ⟨MachineState.running slideBody.start, slideInv (j + 1) k bo d Lc⟩ i).state = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps slideBody
        ⟨MachineState.running slideBody.start, slideInv (j + 1) k bo d Lc⟩ i).state
        = MachineState.running slideBody.start ∧
      (steps slideBody
        ⟨MachineState.running slideBody.start, slideInv (j + 1) k bo d Lc⟩ i).tape.read = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := slideBody_run_step j k bo d Lc
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp [slideInv] at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => slideBody_noexit _ (by simp [slideInv]) i⟩

/-- `slideBody_run_last` packaged as a `loop_with_exit` 4-tuple. -/
theorem slideBody_running_last (k bo d : Nat) (Lc : List Symbol) :
    ∃ N, steps slideBody ⟨MachineState.running slideBody.start, slideInv 0 k bo d Lc⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          { left := Lc, head := Symbol.mark,
            right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) }⟩
    ∧ (∀ i ≤ N, ∃ q, (steps slideBody
        ⟨MachineState.running slideBody.start, slideInv 0 k bo d Lc⟩ i).state = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps slideBody
        ⟨MachineState.running slideBody.start, slideInv 0 k bo d Lc⟩ i).state
        = MachineState.running slideBody.start ∧
      (steps slideBody
        ⟨MachineState.running slideBody.start, slideInv 0 k bo d Lc⟩ i).tape.read = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := slideBody_run_last k bo d Lc
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp [slideInv] at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => slideBody_noexit _ (by simp [slideInv]) i⟩

/-- **Slide body step bound (§4e/L1), recursive case.** One `slideBody` iteration
    (`slideInv (j+1) k bo d → slideInv j (k+1) bo (d+1)`) halt-accepts in `≤ 2k + 2·bo + 2·d + 16`
    steps. Mirrors `slideBody_run_step` with `slideRest8_runBounded` + `walkLeftToNonblank_runBounded`. -/
theorem slideBody_runBounded_step (j k bo d : Nat) (Lc : List Symbol) {B : Nat}
    (hB : 2 * k + 2 * bo + 2 * d + 16 ≤ B) :
    RunBounded slideBody (slideInv (j + 1) k bo d Lc) (slideInv j (k + 1) bo (d + 1) Lc) B := by
  have h1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) }
      { left := List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have hr8 := slideRest8_runBounded (List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc) k bo d
    (Nat.le_refl (k + 2 * bo + 2 * d + 13))
  have h9 : RunBounded walkLeftToNonblank
      { left := List.replicate k Symbol.blank ++ (List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) }
      (slideInv j (k + 1) bo (d + 1) Lc) (k + 2) := by
    have h := walkLeftToNonblank_runBounded
      (Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one))
      k Symbol.one (List.replicate j Symbol.one ++ Symbol.mark :: Lc) (by decide) (B := k + 2) (by simp)
    rw [show List.replicate k Symbol.blank ++ [Symbol.one] ++ (List.replicate j Symbol.one ++ Symbol.mark :: Lc)
          = List.replicate k Symbol.blank ++ (List.replicate (j + 1) Symbol.one ++ Symbol.mark :: Lc) from by
        rw [List.append_assoc, List.singleton_append, ← List.cons_append, ← List.replicate_succ]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq slideRest8 walkLeftToNonblank) _ _ _ 1
    ((k + 2 * bo + 2 * d + 13) + (k + 2)) h1
    (seq_runBounded_compose slideRest8 walkLeftToNonblank _ _ _ (k + 2 * bo + 2 * d + 13) (k + 2) hr8 h9)
  exact runBounded_mono (by omega) hc

/-- **Slide body step bound (§4e/L1), last case.** The exit iteration (`slideInv 0 k bo d`, lands on
    `mark_L`, master exhausted) halt-accepts in `≤ 2k + 2·bo + 2·d + 16` steps. -/
theorem slideBody_runBounded_last (k bo d : Nat) (Lc : List Symbol) {B : Nat}
    (hB : 2 * k + 2 * bo + 2 * d + 16 ≤ B) :
    RunBounded slideBody (slideInv 0 k bo d Lc)
      { left := Lc, head := Symbol.mark,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) } B := by
  have h1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate 0 Symbol.one ++ Symbol.mark :: Lc, head := Symbol.one,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) }
      { left := List.replicate 0 Symbol.one ++ Symbol.mark :: Lc, head := Symbol.blank,
        right := List.replicate k Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate d Symbol.one) } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have hr8 := slideRest8_runBounded (List.replicate 0 Symbol.one ++ Symbol.mark :: Lc) k bo d
    (Nat.le_refl (k + 2 * bo + 2 * d + 13))
  have h9 : RunBounded walkLeftToNonblank
      { left := List.replicate k Symbol.blank ++ (List.replicate 0 Symbol.one ++ Symbol.mark :: Lc),
        head := Symbol.blank,
        right := Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) }
      { left := Lc, head := Symbol.mark,
        right := List.replicate (k + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one) } (k + 2) := by
    have h := walkLeftToNonblank_runBounded
      (Symbol.mark :: (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 1) Symbol.one))
      k Symbol.mark Lc (by decide) (B := k + 2) (by simp)
    rw [show List.replicate k Symbol.blank ++ [Symbol.mark] ++ Lc
          = List.replicate k Symbol.blank ++ (List.replicate 0 Symbol.one ++ Symbol.mark :: Lc) from by
        simp [List.append_assoc]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq slideRest8 walkLeftToNonblank) _ _ _ 1
    ((k + 2 * bo + 2 * d + 13) + (k + 2)) h1
    (seq_runBounded_compose slideRest8 walkLeftToNonblank _ _ _ (k + 2 * bo + 2 * d + 13) (k + 2) hr8 h9)
  exact runBounded_mono (by omega) hc

/-- **Navigate to the out-end.** From `unaryMul`'s output (head on `mark_a`, layout
    `blank^(aa+1) [acc spent] mark_L [master one^(nn+1)] mark_R [out one^(bb2+1)]`) walk
    to out's trailing blank. The crossed prefix reverses onto the left; the next gadget
    (`addCOnes`) only needs `head=blank, right=[]`. -/
def navToOutEnd :=
  PNP.TM.seq moveRightOnce (PNP.TM.seq walkRightToMark (PNP.TM.seq moveRightOnce
    (PNP.TM.seq walkRightToMark (PNP.TM.seq moveRightOnce walkRightToBlank))))

theorem navToOutEnd_run (aa nn bb2 : Nat) (La : List Symbol) :
    RunTo navToOutEnd
      { left := La, head := Symbol.mark,
        right := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) }
      { left := List.replicate (bb2 + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
        head := Symbol.blank, right := [] } := by
  -- 1: step right onto the spent-acc blank
  have h1 : RunTo moveRightOnce
      { left := La, head := Symbol.mark,
        right := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) }
      { left := Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate aa Symbol.blank ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) } := by
    have heq : Tape.moveRight
          { left := La, head := Symbol.mark,
            right := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) }
        = { left := Symbol.mark :: La, head := Symbol.blank,
            right := List.replicate aa Symbol.blank ++ Symbol.mark ::
              (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := La, head := Symbol.mark,
        right := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) })
    rw [heq] at h; exact h
  -- 2: walk right over the spent blanks to mark_L
  have h2 : RunTo walkRightToMark
      { left := Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate aa Symbol.blank ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) }
      { left := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one } := by
    have h := walkRightToMark_run (Symbol.mark :: La) (List.replicate aa Symbol.blank) Symbol.blank
      (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_blank_cons_eq] at h
    exact h
  -- 3: step right onto the master's leftmost one
  have h3 : RunTo moveRightOnce
      { left := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one }
      { left := Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La), head := Symbol.one,
        right := List.replicate nn Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one } := by
    have heq : Tape.moveRight
          { left := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
            right := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one }
        = { left := Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La), head := Symbol.one,
            right := List.replicate nn Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one } := by
      rw [show List.replicate (nn + 1) Symbol.one = Symbol.one :: List.replicate nn Symbol.one from rfl,
          List.cons_append]; simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one })
    rw [heq] at h; exact h
  -- 4: walk right over the rest of the master to mark_R
  have h4 : RunTo walkRightToMark
      { left := Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La), head := Symbol.one,
        right := List.replicate nn Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one }
      { left := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La),
        head := Symbol.mark, right := List.replicate (bb2 + 1) Symbol.one } := by
    have h := walkRightToMark_run (Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La))
      (List.replicate nn Symbol.one) Symbol.one (List.replicate (bb2 + 1) Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate,
      replicate_cons_eq Symbol.one nn (Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La))] at h
    exact h
  -- 5: step right onto the out's leftmost one
  have h5 : RunTo moveRightOnce
      { left := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La),
        head := Symbol.mark, right := List.replicate (bb2 + 1) Symbol.one }
      { left := Symbol.mark :: (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
        head := Symbol.one, right := List.replicate bb2 Symbol.one } := by
    have heq : Tape.moveRight
          { left := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La),
            head := Symbol.mark, right := List.replicate (bb2 + 1) Symbol.one }
        = { left := Symbol.mark :: (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
            head := Symbol.one, right := List.replicate bb2 Symbol.one } := by
      rw [show List.replicate (bb2 + 1) Symbol.one = Symbol.one :: List.replicate bb2 Symbol.one from rfl];
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La),
        head := Symbol.mark, right := List.replicate (bb2 + 1) Symbol.one })
    rw [heq] at h; exact h
  -- 6: walk right over out to the trailing blank
  have h6 : RunTo walkRightToBlank
      { left := Symbol.mark :: (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
        head := Symbol.one, right := List.replicate bb2 Symbol.one }
      { left := List.replicate (bb2 + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
        head := Symbol.blank, right := [] } := by
    have h := walkRightToBlank_run_gen
      (Symbol.mark :: (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)))
      (List.replicate bb2 Symbol.one) Symbol.one (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_snoc] at h
    exact h
  exact RunTo.seq h1 (RunTo.seq h2 (RunTo.seq h3 (RunTo.seq h4 (RunTo.seq h5 h6))))

/-- **`navToOutEnd` step bound (§4e/L1).** The 6-gadget nav (step · walk-to-mark · step ·
    walk-to-mark · step · walk-to-blank) halt-accepts in `≤ aa + nn + bb2 + 9` steps. Mirrors
    `navToOutEnd_run` with the `walk*_runBounded` leaves and `seq_runBounded_compose`. -/
theorem navToOutEnd_runBounded (aa nn bb2 : Nat) (La : List Symbol) {B : Nat}
    (hB : aa + nn + bb2 + 9 ≤ B) :
    RunBounded navToOutEnd
      { left := La, head := Symbol.mark,
        right := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) }
      { left := List.replicate (bb2 + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
        head := Symbol.blank, right := [] } B := by
  have h1 : RunBounded moveRightOnce
      { left := La, head := Symbol.mark,
        right := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) }
      { left := Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate aa Symbol.blank ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) } 1 := by
    have heq : Tape.moveRight
          { left := La, head := Symbol.mark,
            right := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) }
        = { left := Symbol.mark :: La, head := Symbol.blank,
            right := List.replicate aa Symbol.blank ++ Symbol.mark ::
              (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h2 : RunBounded walkRightToMark
      { left := Symbol.mark :: La, head := Symbol.blank,
        right := List.replicate aa Symbol.blank ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one) }
      { left := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one } (aa + 2) := by
    have h := walkRightToMark_runBounded (Symbol.mark :: La) (List.replicate aa Symbol.blank) Symbol.blank
      (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := aa + 2) (by simp)
    rw [List.reverse_replicate, replicate_blank_cons_eq] at h
    exact h
  have h3 : RunBounded moveRightOnce
      { left := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one }
      { left := Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La), head := Symbol.one,
        right := List.replicate nn Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one } 1 := by
    have heq : Tape.moveRight
          { left := List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
            right := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one }
        = { left := Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La), head := Symbol.one,
            right := List.replicate nn Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one } := by
      rw [show List.replicate (nn + 1) Symbol.one = Symbol.one :: List.replicate nn Symbol.one from rfl,
          List.cons_append]; simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h4 : RunBounded walkRightToMark
      { left := Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La), head := Symbol.one,
        right := List.replicate nn Symbol.one ++ Symbol.mark :: List.replicate (bb2 + 1) Symbol.one }
      { left := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La),
        head := Symbol.mark, right := List.replicate (bb2 + 1) Symbol.one } (nn + 2) := by
    have h := walkRightToMark_runBounded (Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La))
      (List.replicate nn Symbol.one) Symbol.one (List.replicate (bb2 + 1) Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := nn + 2) (by simp)
    rw [List.reverse_replicate,
      replicate_cons_eq Symbol.one nn (Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La))] at h
    exact h
  have h5 : RunBounded moveRightOnce
      { left := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La),
        head := Symbol.mark, right := List.replicate (bb2 + 1) Symbol.one }
      { left := Symbol.mark :: (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
        head := Symbol.one, right := List.replicate bb2 Symbol.one } 1 := by
    have heq : Tape.moveRight
          { left := List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La),
            head := Symbol.mark, right := List.replicate (bb2 + 1) Symbol.one }
        = { left := Symbol.mark :: (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
            head := Symbol.one, right := List.replicate bb2 Symbol.one } := by
      rw [show List.replicate (bb2 + 1) Symbol.one = Symbol.one :: List.replicate bb2 Symbol.one from rfl];
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h6 : RunBounded walkRightToBlank
      { left := Symbol.mark :: (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
        head := Symbol.one, right := List.replicate bb2 Symbol.one }
      { left := List.replicate (bb2 + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (nn + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)),
        head := Symbol.blank, right := [] } (bb2 + 2) := by
    have h := walkRightToBlank_runBounded
      (Symbol.mark :: (List.replicate (nn + 1) Symbol.one ++ Symbol.mark :: (List.replicate (aa + 1) Symbol.blank ++ Symbol.mark :: La)))
      (List.replicate bb2 Symbol.one) Symbol.one (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := bb2 + 2) (by simp)
    rw [List.reverse_replicate, replicate_snoc] at h
    exact h
  have hc := seq_runBounded_compose moveRightOnce
    (PNP.TM.seq walkRightToMark (PNP.TM.seq moveRightOnce
      (PNP.TM.seq walkRightToMark (PNP.TM.seq moveRightOnce walkRightToBlank))))
    _ _ _ 1 ((aa + 2) + (1 + ((nn + 2) + (1 + (bb2 + 2))))) h1
    (seq_runBounded_compose walkRightToMark _ _ _ _ (aa + 2) (1 + ((nn + 2) + (1 + (bb2 + 2)))) h2
      (seq_runBounded_compose moveRightOnce _ _ _ _ 1 ((nn + 2) + (1 + (bb2 + 2))) h3
        (seq_runBounded_compose walkRightToMark _ _ _ _ (nn + 2) (1 + (bb2 + 2)) h4
          (seq_runBounded_compose moveRightOnce walkRightToBlank _ _ _ 1 (bb2 + 2) h5 h6))))
  exact runBounded_mono (by omega) hc

/-- **Navigate back to the master** after `addCOnes`. From the sep `mark` (head), step
    onto out's rightmost `one`, walk left across out to `mark_R`, step onto the master's
    rightmost `one` — landing exactly on `slideInv mm 0 cc 0 Lcc` (the `slideMaster` input). -/
def navBack := PNP.TM.seq moveLeftOnce (PNP.TM.seq walkLeftToMark moveLeftOnce)

theorem navBack_run (cc mm : Nat) (Lcc : List Symbol) :
    RunTo navBack
      { left := List.replicate (cc + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
        head := Symbol.mark, right := [] }
      (slideInv mm 0 cc 0 Lcc) := by
  -- 1: step left onto out's rightmost one
  have h1 : RunTo moveLeftOnce
      { left := List.replicate (cc + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
        head := Symbol.mark, right := [] }
      { left := List.replicate cc Symbol.one ++ Symbol.mark ::
          (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
        head := Symbol.one, right := [Symbol.mark] } := by
    have heq : Tape.moveLeft
          { left := List.replicate (cc + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
            head := Symbol.mark, right := [] }
        = { left := List.replicate cc Symbol.one ++ Symbol.mark ::
              (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
            head := Symbol.one, right := [Symbol.mark] } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate (cc + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
        head := Symbol.mark, right := [] })
    rw [heq] at h; exact h
  -- 2: walk left across out to mark_R
  have h2 : RunTo walkLeftToMark
      { left := List.replicate cc Symbol.one ++ Symbol.mark ::
          (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
        head := Symbol.one, right := [Symbol.mark] }
      { left := List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc, head := Symbol.mark,
        right := List.replicate (cc + 1) Symbol.one ++ [Symbol.mark] } := by
    have h := walkLeftToMark_run (List.replicate cc Symbol.one) ([Symbol.mark])
      Symbol.one (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_cons_eq Symbol.one cc [Symbol.mark]] at h
    exact h
  -- 3: step left onto the master's rightmost one
  have h3 : RunTo moveLeftOnce
      { left := List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc, head := Symbol.mark,
        right := List.replicate (cc + 1) Symbol.one ++ [Symbol.mark] }
      (slideInv mm 0 cc 0 Lcc) := by
    have heq : Tape.moveLeft
          { left := List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc, head := Symbol.mark,
            right := List.replicate (cc + 1) Symbol.one ++ [Symbol.mark] }
        = slideInv mm 0 cc 0 Lcc := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft, slideInv]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc, head := Symbol.mark,
        right := List.replicate (cc + 1) Symbol.one ++ [Symbol.mark] })
    rw [heq] at h; exact h
  exact RunTo.seq h1 (RunTo.seq h2 h3)

/-- **`navBack` step bound (§4e/L1).** The 3-gadget nav (step-left · walk-to-mark · step-left)
    halt-accepts in `≤ cc + 4` steps. Mirrors `navBack_run`. -/
theorem navBack_runBounded (cc mm : Nat) (Lcc : List Symbol) {B : Nat} (hB : cc + 4 ≤ B) :
    RunBounded navBack
      { left := List.replicate (cc + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
        head := Symbol.mark, right := [] }
      (slideInv mm 0 cc 0 Lcc) B := by
  have h1 : RunBounded moveLeftOnce
      { left := List.replicate (cc + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
        head := Symbol.mark, right := [] }
      { left := List.replicate cc Symbol.one ++ Symbol.mark ::
          (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
        head := Symbol.one, right := [Symbol.mark] } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate (cc + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
            head := Symbol.mark, right := [] }
        = { left := List.replicate cc Symbol.one ++ Symbol.mark ::
              (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
            head := Symbol.one, right := [Symbol.mark] } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h2 : RunBounded walkLeftToMark
      { left := List.replicate cc Symbol.one ++ Symbol.mark ::
          (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc),
        head := Symbol.one, right := [Symbol.mark] }
      { left := List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc, head := Symbol.mark,
        right := List.replicate (cc + 1) Symbol.one ++ [Symbol.mark] } (cc + 2) := by
    have h := walkLeftToMark_runBounded (List.replicate cc Symbol.one) ([Symbol.mark])
      Symbol.one (List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := cc + 2) (by simp)
    rw [List.reverse_replicate, replicate_cons_eq Symbol.one cc [Symbol.mark]] at h
    exact h
  have h3 : RunBounded moveLeftOnce
      { left := List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc, head := Symbol.mark,
        right := List.replicate (cc + 1) Symbol.one ++ [Symbol.mark] }
      (slideInv mm 0 cc 0 Lcc) 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate (mm + 1) Symbol.one ++ Symbol.mark :: Lcc, head := Symbol.mark,
            right := List.replicate (cc + 1) Symbol.one ++ [Symbol.mark] }
        = slideInv mm 0 cc 0 Lcc := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveLeft, slideInv]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have hc := seq_runBounded_compose moveLeftOnce (PNP.TM.seq walkLeftToMark moveLeftOnce)
    _ _ _ 1 ((cc + 2) + 1) h1
    (seq_runBounded_compose walkLeftToMark moveLeftOnce _ _ _ (cc + 2) 1 h2 h3)
  exact runBounded_mono (by omega) hc

/-- **The slide loop.** Moves the whole master `one^n` block past `out`. -/
def slideMaster := loop_with_exit slideBody Symbol.mark

/-- **`slideMaster` full run.** From `slideInv J k bo d` (so `J + 1` master `one`s to move)
    the loop moves them all to the deposit, exiting on `mark_L`. Induction on `J`. -/
theorem slideMaster_run (J k bo d : Nat) (Lc : List Symbol) :
    RunTo slideMaster (slideInv J k bo d Lc)
      { left := Lc, head := Symbol.mark,
        right := List.replicate (k + J + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + J + 1) Symbol.one) } := by
  induction J generalizing k d with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := slideBody_running_last k bo d Lc
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit slideBody Symbol.mark)
              ⟨MachineState.running slideBody.start, slideInv 0 k bo d Lc⟩ ((N' + 1) + 1) = _
        rw [show k + 0 + 1 = k + 1 from by omega, show d + 0 + 1 = d + 1 from by omega]
        rw [steps_add, loop_with_exit_runs_body_then_loops slideBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit slideBody Symbol.mark _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit slideBody Symbol.mark)
            ⟨MachineState.running slideBody.start, slideInv 0 k bo d Lc⟩ i).state = MachineState.running q
        exact loop_with_exit_running_single slideBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | succ J ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := slideBody_running_step J k bo d Lc
      obtain ⟨M, hMhalt, hMrun⟩ := ih (k + 1) (d + 1)
      have h_iter : steps (loop_with_exit slideBody Symbol.mark)
          ⟨MachineState.running slideBody.start, slideInv (J + 1) k bo d Lc⟩ (N' + 1)
          = ⟨MachineState.running slideBody.start, slideInv J (k + 1) bo (d + 1) Lc⟩ := by
        rw [loop_with_exit_runs_body_then_loops slideBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + M, ?_, ?_⟩
      · show steps (loop_with_exit slideBody Symbol.mark)
              ⟨MachineState.running slideBody.start, slideInv (J + 1) k bo d Lc⟩ ((N' + 1) + M)
            = ⟨MachineState.halted HaltState.accept,
                { left := Lc, head := Symbol.mark,
                  right := List.replicate (k + (J + 1) + 1) Symbol.blank ++ Symbol.mark ::
                    (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + (J + 1) + 1) Symbol.one) }⟩
        rw [steps_add, h_iter,
            show k + (J + 1) + 1 = (k + 1) + J + 1 from by omega,
            show d + (J + 1) + 1 = (d + 1) + J + 1 from by omega]
        exact hMhalt
      · intro i hi
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · show ∃ q, (steps (loop_with_exit slideBody Symbol.mark)
              ⟨MachineState.running slideBody.start, slideInv (J + 1) k bo d Lc⟩ i).state = MachineState.running q
          exact loop_with_exit_running_single slideBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          show ∃ q, (steps (loop_with_exit slideBody Symbol.mark)
              ⟨MachineState.running slideBody.start, slideInv (J + 1) k bo d Lc⟩ ((N' + 1) + i')).state
              = MachineState.running q
          rw [steps_add, h_iter]
          exact hMrun i' (by omega)

/-- **`slideMaster` step bound (§4e/L1).** Moving the `J+1`-cell master block past `out`
    halt-accepts in `≤ (J+1)·(2·(k+J) + 2·bo + 2·(d+J) + 16) + 1` steps (`O(J·(k+bo+d+J))`; the
    consumed gap `k` and deposit `d` each grow by 1 per iteration). Same recipe as
    `gapCompact_runBounded`: uniform worst-case per-iteration body bound `2·(k+J)+2·bo+2·(d+J)+16`
    (invariant under the `k+1, d+1, J-1` shift), `J+1` iterations, `+1` for the exit step. -/
theorem slideMaster_runBounded (J k bo d : Nat) (Lc : List Symbol) :
    RunBounded slideMaster (slideInv J k bo d Lc)
      { left := Lc, head := Symbol.mark,
        right := List.replicate (k + J + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + J + 1) Symbol.one) }
      ((J + 1) * (2 * (k + J) + 2 * bo + 2 * (d + J) + 16) + 1) := by
  have hbound : ∃ M, M ≤ (J + 1) * (2 * (k + J) + 2 * bo + 2 * (d + J) + 16) + 1 ∧
      steps slideMaster ⟨MachineState.running slideBody.start, slideInv J k bo d Lc⟩ M
      = ⟨MachineState.halted HaltState.accept,
          { left := Lc, head := Symbol.mark,
            right := List.replicate (k + J + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + J + 1) Symbol.one) }⟩ := by
    induction J generalizing k d with
    | zero =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := slideBody_running_last k bo d Lc
        have hcount : N' + 1 ≤ 2 * k + 2 * bo + 2 * d + 16 :=
          run_count_le_runBounded slideBody
            (slideBody_runBounded_last k bo d Lc (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        refine ⟨(N' + 1) + 1, by omega, ?_⟩
        show steps (loop_with_exit slideBody Symbol.mark)
              ⟨MachineState.running slideBody.start, slideInv 0 k bo d Lc⟩ ((N' + 1) + 1)
            = ⟨MachineState.halted HaltState.accept,
                { left := Lc, head := Symbol.mark,
                  right := List.replicate (k + 0 + 1) Symbol.blank ++ Symbol.mark ::
                    (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + 0 + 1) Symbol.one) }⟩
        rw [show k + 0 + 1 = k + 1 from by omega, show d + 0 + 1 = d + 1 from by omega]
        rw [steps_add, loop_with_exit_runs_body_then_loops slideBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit slideBody Symbol.mark _ rfl
    | succ J ih =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := slideBody_running_step J k bo d Lc
        have hcount : N' + 1 ≤ 2 * k + 2 * bo + 2 * d + 16 :=
          run_count_le_runBounded slideBody
            (slideBody_runBounded_step J k bo d Lc (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        obtain ⟨M, hMle, hM⟩ := ih (k + 1) (d + 1)
        have h_iter : steps (loop_with_exit slideBody Symbol.mark)
            ⟨MachineState.running slideBody.start, slideInv (J + 1) k bo d Lc⟩ (N' + 1)
            = ⟨MachineState.running slideBody.start, slideInv J (k + 1) bo (d + 1) Lc⟩ := by
          rw [loop_with_exit_runs_body_then_loops slideBody Symbol.mark _ N'
                hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        refine ⟨(N' + 1) + M, ?_, ?_⟩
        · have hmul : (J + 1 + 1) * (2 * (k + (J + 1)) + 2 * bo + 2 * (d + (J + 1)) + 16)
              = (J + 1) * (2 * ((k + 1) + J) + 2 * bo + 2 * ((d + 1) + J) + 16)
                + (2 * ((k + 1) + J) + 2 * bo + 2 * ((d + 1) + J) + 16) := by
            rw [show 2 * (k + (J + 1)) + 2 * bo + 2 * (d + (J + 1)) + 16
                  = 2 * ((k + 1) + J) + 2 * bo + 2 * ((d + 1) + J) + 16 from by omega, Nat.add_one_mul]
          rw [hmul]; omega
        · show steps (loop_with_exit slideBody Symbol.mark)
                ⟨MachineState.running slideBody.start, slideInv (J + 1) k bo d Lc⟩ ((N' + 1) + M)
              = ⟨MachineState.halted HaltState.accept,
                  { left := Lc, head := Symbol.mark,
                    right := List.replicate (k + (J + 1) + 1) Symbol.blank ++ Symbol.mark ::
                      (List.replicate (bo + 1) Symbol.one ++ Symbol.mark :: List.replicate (d + (J + 1) + 1) Symbol.one) }⟩
          rw [steps_add, h_iter,
              show k + (J + 1) + 1 = (k + 1) + J + 1 from by omega,
              show d + (J + 1) + 1 = (d + 1) + J + 1 from by omega]
          exact hM
  obtain ⟨M, hMle, hMcfg⟩ := hbound
  exact runBounded_of_run_halted slideMaster _ _ _ (slideMaster_run J k bo d Lc)
    (steps_accept_mono slideMaster _ hMle (congrArg Config.state hMcfg))

/-- **One Horner stage (multiply + reposition).** `hornerStageCore ai = unaryMul ·
    navToOutEnd · addCOnes ai · navBack · slideMaster`. From `[acc=one^(r+1)] mark_L
    [master one^(bb+1)] mark_R []` (head on rightmost acc-`one`) it computes
    `acc·n + ai` and slides the master past it, leaving the new acc `= one^(acc·n+ai)`
    LEFT of the master. `n = bb+1`, `acc·n+ai = ai + (r*(bb+1)+bb) + 1`. -/
def hornerStageCore (ai : Nat) :=
  PNP.TM.seq unaryMul (PNP.TM.seq navToOutEnd
    (PNP.TM.seq (addCOnes ai) (PNP.TM.seq navBack slideMaster)))

theorem hornerStageCore_run (bb r ai : Nat) (La : List Symbol) :
    RunTo (hornerStageCore ai)
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ [Symbol.mark]) }
      { left := List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (ai + (r * (bb + 1) + bb) + 1) Symbol.one ++
            Symbol.mark :: List.replicate (bb + 1) Symbol.one) } := by
  have h_unary := unaryMul_run bb r La
  rw [show (r + 1) * (bb + 1) = (r * (bb + 1) + bb) + 1 from by rw [Nat.add_mul, Nat.one_mul]; omega]
    at h_unary
  have h_nav := navToOutEnd_run r bb (r * (bb + 1) + bb) La
  have h_add := addCOnes_run ai
    (List.replicate (r * (bb + 1) + bb + 1) Symbol.one ++ Symbol.mark ::
      (List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
        (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))) Symbol.blank
  rw [show List.replicate ai Symbol.one ++ (List.replicate (r * (bb + 1) + bb + 1) Symbol.one ++
        Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)))
      = List.replicate (ai + (r * (bb + 1) + bb) + 1) Symbol.one ++
        Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)) from by
      rw [← List.append_assoc, replicate_append_replicate,
        show ai + (r * (bb + 1) + bb + 1) = ai + (r * (bb + 1) + bb) + 1 from by omega]] at h_add
  have h_back := navBack_run (ai + (r * (bb + 1) + bb)) bb
    (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)
  have h_slide := slideMaster_run bb 0 (ai + (r * (bb + 1) + bb)) 0
    (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)
  rw [show bb + 0 + 1 = bb + 1 from by omega, show 0 + bb + 1 = bb + 1 from by omega] at h_slide
  exact RunTo.seq h_unary (RunTo.seq h_nav (RunTo.seq h_add (RunTo.seq h_back h_slide)))

/-- **`hornerStageCore` step bound (§4e/L1).** One Horner multiply-and-reposition stage
    (`unaryMul · navToOutEnd · addCOnes · navBack · slideMaster`) halt-accepts within the sum of
    its five component bounds (dominated by `unaryMul`'s `O((a·b)²)` and `slideMaster`'s
    `O(b·(acc+b))`). Mirrors `hornerStageCore_run`; the caller supplies any `B ≥` that sum. -/
theorem hornerStageCore_runBounded (bb r ai : Nat) (La : List Symbol) {B : Nat}
    (hB : ((r + 1) * ((bb + 1) * (2 * 0 + 2 * (0 + r * (bb + 1)) + 4 * bb + 11)
            + (2 * (0 + r) + 3 * bb + 17)) + 1)
        + ((r + bb + (r * (bb + 1) + bb) + 9)
          + ((ai + 1)
            + (((ai + (r * (bb + 1) + bb)) + 4)
              + ((bb + 1) * (2 * (0 + bb) + 2 * (ai + (r * (bb + 1) + bb)) + 2 * (0 + bb) + 16) + 1))))
        ≤ B) :
    RunBounded (hornerStageCore ai)
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ [Symbol.mark]) }
      { left := List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (ai + (r * (bb + 1) + bb) + 1) Symbol.one ++
            Symbol.mark :: List.replicate (bb + 1) Symbol.one) } B := by
  have h_unary := unaryMul_runBounded bb r La
  rw [show (r + 1) * (bb + 1) = (r * (bb + 1) + bb) + 1 from by rw [Nat.add_mul, Nat.one_mul]; omega]
    at h_unary
  have h_nav := navToOutEnd_runBounded r bb (r * (bb + 1) + bb) La (Nat.le_refl _)
  have h_add := addCOnes_runBounded ai
    (List.replicate (r * (bb + 1) + bb + 1) Symbol.one ++ Symbol.mark ::
      (List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
        (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))) Symbol.blank (Nat.le_refl _)
  rw [show List.replicate ai Symbol.one ++ (List.replicate (r * (bb + 1) + bb + 1) Symbol.one ++
        Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)))
      = List.replicate (ai + (r * (bb + 1) + bb) + 1) Symbol.one ++
        Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)) from by
      rw [← List.append_assoc, replicate_append_replicate,
        show ai + (r * (bb + 1) + bb + 1) = ai + (r * (bb + 1) + bb) + 1 from by omega]] at h_add
  have h_back := navBack_runBounded (ai + (r * (bb + 1) + bb)) bb
    (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La) (Nat.le_refl _)
  have h_slide := slideMaster_runBounded bb 0 (ai + (r * (bb + 1) + bb)) 0
    (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)
  rw [show bb + 0 + 1 = bb + 1 from by omega, show 0 + bb + 1 = bb + 1 from by omega] at h_slide
  have hc := seq_runBounded_compose unaryMul
    (PNP.TM.seq navToOutEnd (PNP.TM.seq (addCOnes ai) (PNP.TM.seq navBack slideMaster)))
    _ _ _ _ _ h_unary
    (seq_runBounded_compose navToOutEnd (PNP.TM.seq (addCOnes ai) (PNP.TM.seq navBack slideMaster))
      _ _ _ _ _ h_nav
      (seq_runBounded_compose (addCOnes ai) (PNP.TM.seq navBack slideMaster) _ _ _ _ _ h_add
        (seq_runBounded_compose navBack slideMaster _ _ _ _ _ h_back h_slide)))
  exact runBounded_mono hB hc

/-- The stage-ready layout: head on the rightmost acc-`one` (`r` more above), then the
    master `one^(bb+1)` and an empty out — exactly `hornerStageCore`'s input. -/
def stageReady (bb r : Nat) (La : List Symbol) : Tape :=
  { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
    right := Symbol.mark :: (List.replicate (bb + 1) Symbol.one ++ [Symbol.mark]) }

/-- **One full chainable Horner stage** = `hornerStageCore · navToOutEnd · (write mark) ·
    navBack`. The handoff (the last three) lays a fresh `mark_R'` past the slid master and
    repositions onto the new acc — landing on the SAME `stageReady` shape, so stages chain.
    `acc' = (r+1)·(bb+1) + ai` (new `r' = ai + (r*(bb+1)+bb)`); scrap accretes into `La`. -/
def hornerStage (ai : Nat) :=
  PNP.TM.seq (hornerStageCore ai)
    (PNP.TM.seq navToOutEnd (PNP.TM.seq (writeAndHalt Symbol.mark Direction.stay) navBack))

theorem hornerStage_run (bb r ai : Nat) (La : List Symbol) :
    RunTo (hornerStage ai) (stageReady bb r La)
      (stageReady bb (ai + (r * (bb + 1) + bb))
        (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))) := by
  have h_core := hornerStageCore_run bb r ai La
  have h_nav := navToOutEnd_run bb (ai + (r * (bb + 1) + bb)) bb
    (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)
  have h_mark : RunTo (writeAndHalt Symbol.mark Direction.stay)
      { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (ai + (r * (bb + 1) + bb) + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))),
        head := Symbol.blank, right := [] }
      { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (ai + (r * (bb + 1) + bb) + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))),
        head := Symbol.mark, right := [] } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (ai + (r * (bb + 1) + bb) + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
                (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))),
          head := Symbol.blank, right := [] })
    simpa [applyMove, Tape.write] using h
  have h_back := navBack_run bb (ai + (r * (bb + 1) + bb))
    (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))
  exact RunTo.seq h_core (RunTo.seq h_nav (RunTo.seq h_mark h_back))

/-- **`hornerStage` step bound (§4e/L1).** A full chainable Horner stage (`hornerStageCore ·
    navToOutEnd · write mark · navBack`) halt-accepts within `hornerStageCore`'s bound plus the
    handoff nav (`navToOutEnd + 1 + navBack`). Mirrors `hornerStage_run`; caller supplies any
    `B ≥` that sum. -/
theorem hornerStage_runBounded (bb r ai : Nat) (La : List Symbol) {B : Nat}
    (hB : (((r + 1) * ((bb + 1) * (2 * 0 + 2 * (0 + r * (bb + 1)) + 4 * bb + 11)
              + (2 * (0 + r) + 3 * bb + 17)) + 1)
          + ((r + bb + (r * (bb + 1) + bb) + 9)
            + ((ai + 1)
              + (((ai + (r * (bb + 1) + bb)) + 4)
                + ((bb + 1) * (2 * (0 + bb) + 2 * (ai + (r * (bb + 1) + bb)) + 2 * (0 + bb) + 16) + 1)))))
        + ((bb + (ai + (r * (bb + 1) + bb)) + bb + 9) + (1 + (bb + 4)))
        ≤ B) :
    RunBounded (hornerStage ai) (stageReady bb r La)
      (stageReady bb (ai + (r * (bb + 1) + bb))
        (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))) B := by
  have h_core := hornerStageCore_runBounded bb r ai La (Nat.le_refl _)
  have h_nav := navToOutEnd_runBounded bb (ai + (r * (bb + 1) + bb)) bb
    (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La) (Nat.le_refl _)
  have h_mark : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (ai + (r * (bb + 1) + bb) + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))),
        head := Symbol.blank, right := [] }
      { left := List.replicate (bb + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (ai + (r * (bb + 1) + bb) + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))),
        head := Symbol.mark, right := [] } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.mark Direction.stay _) (Nat.le_refl 1)
  have h_back := navBack_runBounded bb (ai + (r * (bb + 1) + bb))
    (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)) (Nat.le_refl _)
  have hc := seq_runBounded_compose (hornerStageCore ai)
    (PNP.TM.seq navToOutEnd (PNP.TM.seq (writeAndHalt Symbol.mark Direction.stay) navBack))
    _ _ _ _ _ h_core
    (seq_runBounded_compose navToOutEnd
      (PNP.TM.seq (writeAndHalt Symbol.mark Direction.stay) navBack) _ _ _ _ _ h_nav
      (seq_runBounded_compose (writeAndHalt Symbol.mark Direction.stay) navBack _ _ _ _ _ h_mark h_back))
  exact runBounded_mono hB hc

-- ============================================================================
-- §11.5 (prelude): `measureN` output → `stageReady` (Horner-fold entry)
-- ============================================================================

/-- **Navigate to the measure-end.** Mirror of `navToOutEnd` for the single-block
    `measureN` layout. From `⟨RInput++[mark], mark_d, blank^(gp+1) [scrap] mark_g
    [master one^(m+1)]⟩` (head on the `mark_d` separator left of the spent gap) walk
    right past the scrap and the master to the trailing blank, reversing the crossed
    prefix onto the left. -/
def navMeasureToEnd :=
  PNP.TM.seq moveRightOnce (PNP.TM.seq walkRightToMark
    (PNP.TM.seq moveRightOnce walkRightToBlank))

theorem navMeasureToEnd_run (RInput : List Symbol) (gp m : Nat) :
    RunTo navMeasureToEnd
      { left := RInput ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate (gp + 1) Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one }
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.blank, right := [] } := by
  -- 1: step right onto the first scrap blank
  have h1 : RunTo moveRightOnce
      { left := RInput ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate (gp + 1) Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one }
      { left := Symbol.mark :: (RInput ++ [Symbol.mark]), head := Symbol.blank,
        right := List.replicate gp Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one } := by
    have heq : Tape.moveRight
          { left := RInput ++ [Symbol.mark], head := Symbol.mark,
            right := List.replicate (gp + 1) Symbol.blank ++
              Symbol.mark :: List.replicate (m + 1) Symbol.one }
        = { left := Symbol.mark :: (RInput ++ [Symbol.mark]), head := Symbol.blank,
            right := List.replicate gp Symbol.blank ++
              Symbol.mark :: List.replicate (m + 1) Symbol.one } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := RInput ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate (gp + 1) Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one })
    rw [heq] at h; exact h
  -- 2: walk right over the scrap to the gap separator mark
  have h2 : RunTo walkRightToMark
      { left := Symbol.mark :: (RInput ++ [Symbol.mark]), head := Symbol.blank,
        right := List.replicate gp Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one }
      { left := List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]),
        head := Symbol.mark, right := List.replicate (m + 1) Symbol.one } := by
    have h := walkRightToMark_run (Symbol.mark :: (RInput ++ [Symbol.mark]))
      (List.replicate gp Symbol.blank) Symbol.blank (List.replicate (m + 1) Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_blank_cons_eq] at h
    exact h
  -- 3: step right onto the master's leftmost one
  have h3 : RunTo moveRightOnce
      { left := List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]),
        head := Symbol.mark, right := List.replicate (m + 1) Symbol.one }
      { left := Symbol.mark :: (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.one, right := List.replicate m Symbol.one } := by
    have heq : Tape.moveRight
          { left := List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]),
            head := Symbol.mark, right := List.replicate (m + 1) Symbol.one }
        = { left := Symbol.mark :: (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
            head := Symbol.one, right := List.replicate m Symbol.one } := by
      rw [show List.replicate (m + 1) Symbol.one = Symbol.one :: List.replicate m Symbol.one from rfl]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]),
        head := Symbol.mark, right := List.replicate (m + 1) Symbol.one })
    rw [heq] at h; exact h
  -- 4: walk right over the master to the trailing blank
  have h4 : RunTo walkRightToBlank
      { left := Symbol.mark :: (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.one, right := List.replicate m Symbol.one }
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.blank, right := [] } := by
    have h := walkRightToBlank_run_gen
      (Symbol.mark :: (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))
      (List.replicate m Symbol.one) Symbol.one (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_snoc] at h
    exact h
  exact RunTo.seq h1 (RunTo.seq h2 (RunTo.seq h3 h4))

/-- **`navMeasureToEnd` step bound (§4e/L1).** The 4-gadget nav (step · walk-to-mark · step ·
    walk-to-blank) halt-accepts in `≤ gp + m + 6` steps. Mirrors `navMeasureToEnd_run`. -/
theorem navMeasureToEnd_runBounded (RInput : List Symbol) (gp m : Nat) {B : Nat}
    (hB : gp + m + 6 ≤ B) :
    RunBounded navMeasureToEnd
      { left := RInput ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate (gp + 1) Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one }
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.blank, right := [] } B := by
  have h1 : RunBounded moveRightOnce
      { left := RInput ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate (gp + 1) Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one }
      { left := Symbol.mark :: (RInput ++ [Symbol.mark]), head := Symbol.blank,
        right := List.replicate gp Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one } 1 := by
    have heq : Tape.moveRight
          { left := RInput ++ [Symbol.mark], head := Symbol.mark,
            right := List.replicate (gp + 1) Symbol.blank ++
              Symbol.mark :: List.replicate (m + 1) Symbol.one }
        = { left := Symbol.mark :: (RInput ++ [Symbol.mark]), head := Symbol.blank,
            right := List.replicate gp Symbol.blank ++
              Symbol.mark :: List.replicate (m + 1) Symbol.one } := by
      rw [List.replicate_succ, List.cons_append]; simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h2 : RunBounded walkRightToMark
      { left := Symbol.mark :: (RInput ++ [Symbol.mark]), head := Symbol.blank,
        right := List.replicate gp Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one }
      { left := List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]),
        head := Symbol.mark, right := List.replicate (m + 1) Symbol.one } (gp + 2) := by
    have h := walkRightToMark_runBounded (Symbol.mark :: (RInput ++ [Symbol.mark]))
      (List.replicate gp Symbol.blank) Symbol.blank (List.replicate (m + 1) Symbol.one)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := gp + 2) (by simp)
    rw [List.reverse_replicate, replicate_blank_cons_eq] at h
    exact h
  have h3 : RunBounded moveRightOnce
      { left := List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]),
        head := Symbol.mark, right := List.replicate (m + 1) Symbol.one }
      { left := Symbol.mark :: (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.one, right := List.replicate m Symbol.one } 1 := by
    have heq : Tape.moveRight
          { left := List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]),
            head := Symbol.mark, right := List.replicate (m + 1) Symbol.one }
        = { left := Symbol.mark :: (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
            head := Symbol.one, right := List.replicate m Symbol.one } := by
      rw [show List.replicate (m + 1) Symbol.one = Symbol.one :: List.replicate m Symbol.one from rfl]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h4 : RunBounded walkRightToBlank
      { left := Symbol.mark :: (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.one, right := List.replicate m Symbol.one }
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.blank, right := [] } (m + 2) := by
    have h := walkRightToBlank_runBounded
      (Symbol.mark :: (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))
      (List.replicate m Symbol.one) Symbol.one (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := m + 2) (by simp)
    rw [List.reverse_replicate, replicate_snoc] at h
    exact h
  have hc := seq_runBounded_compose moveRightOnce
    (PNP.TM.seq walkRightToMark (PNP.TM.seq moveRightOnce walkRightToBlank))
    _ _ _ 1 ((gp + 2) + (1 + (m + 2))) h1
    (seq_runBounded_compose walkRightToMark _ _ _ _ (gp + 2) (1 + (m + 2)) h2
      (seq_runBounded_compose moveRightOnce walkRightToBlank _ _ _ 1 (m + 2) h3 h4))
  exact runBounded_mono (by omega) hc

/-- **The Horner-fold prelude.** From `measureN`'s output (master `one^(m+1)` at the far
    right, input preserved-and-reversed in `RInput`, `gp+1` blanks of spent gap) it lays
    the leading coefficient `c` as the initial accumulator `one^c` to the RIGHT of the
    master (unlimited blank space there — sidesteps the "scrap too small" problem), then
    slides the master past it and hands off onto the canonical `stageReady` shape. The
    back half (`navBack · slideMaster · navToOutEnd · write mark · navBack`) is exactly
    `hornerStage`'s slide+handoff. Lays `c = ad+1` ones (a normalized leading coeff ≥ 1). -/
def measurePrelude (c : Nat) :=
  PNP.TM.seq navMeasureToEnd
    (PNP.TM.seq (writeAndHalt Symbol.mark Direction.stay)
      (PNP.TM.seq moveRightOnce
        (PNP.TM.seq (addCOnes c)
          (PNP.TM.seq navBack
            (PNP.TM.seq slideMaster
              (PNP.TM.seq navToOutEnd
                (PNP.TM.seq (writeAndHalt Symbol.mark Direction.stay) navBack)))))))

theorem measurePrelude_run (RInput : List Symbol) (gp m ad : Nat) :
    RunTo (measurePrelude (ad + 1))
      { left := RInput ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate (gp + 1) Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one }
      (stageReady m ad
        (List.replicate (m + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))) := by
  -- `Lcc` = the scrap+input carried below the laid accumulator; `MM = mark :: Lcc`.
  -- h_nav: walk to the trailing blank past the master.
  have h_nav := navMeasureToEnd_run RInput gp m
  -- h_w1: lay the `mark_R` separator just right of the master.
  have h_w1 : RunTo (writeAndHalt Symbol.mark Direction.stay)
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.blank, right := [] }
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.mark, right := [] } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
          head := Symbol.blank, right := [] })
    simpa [applyMove, Tape.write] using h
  -- h_mv: step right off the laid `mark_R` onto the fresh blank past it.
  have h_mv : RunTo moveRightOnce
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.mark, right := [] }
      { left := Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]))),
        head := Symbol.blank, right := [] } := by
    have heq : Tape.moveRight
          { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
            head := Symbol.mark, right := [] }
        = { left := Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]))),
            head := Symbol.blank, right := [] } := by
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.mark, right := [] })
    rw [heq] at h; exact h
  -- h_add: lay the accumulator `one^(ad+1)` + a separator `mark`.
  have h_add := addCOnes_run (ad + 1)
    (Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
      (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))) Symbol.blank
  -- h_b1: navigate back onto the master's rightmost `one` (= `slideMaster`'s input).
  have h_b1 := navBack_run ad m
    (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]))
  -- h_slide: slide the master past the just-laid accumulator.
  have h_slide := slideMaster_run m 0 ad 0
    (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]))
  rw [show (0 + m + 1) = m + 1 from by omega] at h_slide
  -- h_nav2 / h_w2 / h_b2: the `hornerStage` handoff onto the fresh `stageReady`.
  have h_nav2 := navToOutEnd_run m ad m
    (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]))
  have h_w2 : RunTo (writeAndHalt Symbol.mark Direction.stay)
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (ad + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (m + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))),
        head := Symbol.blank, right := [] }
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (ad + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (m + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))),
        head := Symbol.mark, right := [] } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (ad + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (m + 1) Symbol.blank ++ Symbol.mark ::
                (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))),
          head := Symbol.blank, right := [] })
    simpa [applyMove, Tape.write] using h
  have h_b2 := navBack_run m ad
    (List.replicate (m + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))
  exact RunTo.seq h_nav (RunTo.seq h_w1 (RunTo.seq h_mv (RunTo.seq h_add
    (RunTo.seq h_b1 (RunTo.seq h_slide (RunTo.seq h_nav2 (RunTo.seq h_w2 h_b2)))))))

/-- **`measurePrelude` step bound (§4e/L1).** The Horner-fold prelude (lay leading coeff
    `c = ad+1` as the initial acc, slide the master past it, hand off onto `stageReady`) is a
    fixed 9-gadget composite (`navMeasureToEnd · write mark · step · addCOnes · navBack ·
    slideMaster · navToOutEnd · write mark · navBack`) — caller supplies any `B ≥` the sum of the
    component bounds. Mirrors `measurePrelude_run`. -/
theorem measurePrelude_runBounded (RInput : List Symbol) (gp m ad : Nat) {B : Nat}
    (hB : (gp + m + 6) + (1 + (1 + ((ad + 1 + 1)
            + ((ad + 4) + (((m + 1) * (2 * (0 + m) + 2 * ad + 2 * (0 + m) + 16) + 1)
              + ((m + ad + m + 9) + (1 + (m + 4)))))))) ≤ B) :
    RunBounded (measurePrelude (ad + 1))
      { left := RInput ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate (gp + 1) Symbol.blank ++
          Symbol.mark :: List.replicate (m + 1) Symbol.one }
      (stageReady m ad
        (List.replicate (m + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))) B := by
  have h_nav := navMeasureToEnd_runBounded RInput gp m (Nat.le_refl _)
  have h_w1 : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.blank, right := [] }
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.mark, right := [] } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.mark Direction.stay _) (Nat.le_refl 1)
  have h_mv : RunBounded moveRightOnce
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
        head := Symbol.mark, right := [] }
      { left := Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]))),
        head := Symbol.blank, right := [] } 1 := by
    have heq : Tape.moveRight
          { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])),
            head := Symbol.mark, right := [] }
        = { left := Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
              (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]))),
            head := Symbol.blank, right := [] } := by
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h_add := addCOnes_runBounded (ad + 1)
    (Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
      (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))) Symbol.blank
    (Nat.le_refl _)
  have h_b1 := navBack_runBounded ad m
    (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])) (Nat.le_refl _)
  have h_slide := slideMaster_runBounded m 0 ad 0
    (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]))
  rw [show (0 + m + 1) = m + 1 from by omega] at h_slide
  have h_nav2 := navToOutEnd_runBounded m ad m
    (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])) (Nat.le_refl _)
  have h_w2 : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (ad + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (m + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))),
        head := Symbol.blank, right := [] }
      { left := List.replicate (m + 1) Symbol.one ++ Symbol.mark ::
          (List.replicate (ad + 1) Symbol.one ++ Symbol.mark ::
            (List.replicate (m + 1) Symbol.blank ++ Symbol.mark ::
              (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark])))),
        head := Symbol.mark, right := [] } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.mark Direction.stay _) (Nat.le_refl 1)
  have h_b2 := navBack_runBounded m ad
    (List.replicate (m + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (gp + 1) Symbol.blank ++ Symbol.mark :: (RInput ++ [Symbol.mark]))) (Nat.le_refl _)
  have hc := seq_runBounded_compose navMeasureToEnd _ _ _ _ _ _ h_nav
    (seq_runBounded_compose (writeAndHalt Symbol.mark Direction.stay) _ _ _ _ _ _ h_w1
      (seq_runBounded_compose moveRightOnce _ _ _ _ _ _ h_mv
        (seq_runBounded_compose (addCOnes (ad + 1)) _ _ _ _ _ _ h_add
          (seq_runBounded_compose navBack _ _ _ _ _ _ h_b1
            (seq_runBounded_compose slideMaster _ _ _ _ _ _ h_slide
              (seq_runBounded_compose navToOutEnd _ _ _ _ _ _ h_nav2
                (seq_runBounded_compose (writeAndHalt Symbol.mark Direction.stay) navBack
                  _ _ _ _ _ h_w2 h_b2)))))))
  exact runBounded_mono hB hc

/-- A no-op machine: halt-accept immediately, tape unchanged. -/
def haltTM : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => { nextState := MachineState.halted HaltState.accept,
                             write := r, move := Direction.stay }

theorem step_haltTM (t : Tape) :
    step haltTM { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := haltTM.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write t.read) Direction.stay } : Config 1) = _
  rw [Tape.write_read]; rfl

theorem haltTM_run (t : Tape) : RunTo haltTM t t := RunTo.ofStep haltTM (step_haltTM t)

/-- `haltTM` halt-accepts in 1 step (tape unchanged). -/
theorem haltTM_runBounded (t : Tape) {B : Nat} (hB : 1 ≤ B) : RunBounded haltTM t t B :=
  runBounded_of_step haltTM _ _ B (step_haltTM t) hB

/-- The Horner accumulator fold: `r ↦ ai + (r·(bb+1) + bb)` per coefficient (so the
    acc `= r+1` evolves `acc ↦ acc·(bb+1) + ai`). -/
def rFold (bb : Nat) : Nat → List Nat → Nat
  | r, [] => r
  | r, ai :: rest => rFold bb (ai + (r * (bb + 1) + bb)) rest

/-- The scrap (`La`) fold that accompanies `rFold`. -/
def laFold (bb : Nat) : Nat → List Symbol → List Nat → List Symbol
  | _, La, [] => La
  | r, La, ai :: rest =>
      laFold bb (ai + (r * (bb + 1) + bb))
        (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)) rest

/-- **The Horner fold machine**: `seq` of one `hornerStage` per coefficient (no-op for
    `[]`). Its size depends on the literal coefficients (`addCOnes ai`), hence `Σ n, TM n`. -/
def foldHorner : List Nat → Σ n, TM n
  | [] => ⟨1, haltTM⟩
  | ai :: rest => ⟨_, PNP.TM.seq (hornerStage ai) (foldHorner rest).2⟩

/-- **`foldHorner` full run.** From `stageReady bb r La`, the chain runs every coefficient's
    `hornerStage`, evolving the acc by Horner and accreting scrap. -/
theorem foldHorner_run (coeffs : List Nat) (bb r : Nat) (La : List Symbol) :
    RunTo (foldHorner coeffs).2 (stageReady bb r La)
      (stageReady bb (rFold bb r coeffs) (laFold bb r La coeffs)) := by
  induction coeffs generalizing r La with
  | nil => exact haltTM_run (stageReady bb r La)
  | cons ai rest ih =>
      show RunTo (PNP.TM.seq (hornerStage ai) (foldHorner rest).2) (stageReady bb r La) _
      exact RunTo.seq (hornerStage_run bb r ai La) (ih (ai + (r * (bb + 1) + bb))
        (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)))

/-- The per-stage step bound of `hornerStage bb r ai` (the sum of its component bounds, exactly
    `hornerStage_runBounded`'s hypothesis LHS). Dominated by `unaryMul`'s `O((a·b)²)`. -/
def hornerStageBound (bb r ai : Nat) : Nat :=
  (((r + 1) * ((bb + 1) * (2 * 0 + 2 * (0 + r * (bb + 1)) + 4 * bb + 11)
        + (2 * (0 + r) + 3 * bb + 17)) + 1)
    + ((r + bb + (r * (bb + 1) + bb) + 9)
      + ((ai + 1)
        + (((ai + (r * (bb + 1) + bb)) + 4)
          + ((bb + 1) * (2 * (0 + bb) + 2 * (ai + (r * (bb + 1) + bb)) + 2 * (0 + bb) + 16) + 1)))))
    + ((bb + (ai + (r * (bb + 1) + bb)) + bb + 9) + (1 + (bb + 4)))

/-- The total step bound of `foldHorner coeffs` from `(bb, r)`: the sum of each stage's
    `hornerStageBound` (with `r` evolving by `rFold`), plus `1` for the `haltTM` tail. A
    poly-time-computable bound; the closed polynomial in `n` is recovered at final assembly. -/
def foldHornerBound (bb : Nat) : Nat → List Nat → Nat
  | _, [] => 1
  | r, ai :: rest => hornerStageBound bb r ai + foldHornerBound bb (ai + (r * (bb + 1) + bb)) rest

/-- **`foldHorner` step bound (§4e/L1).** The Horner fold over `coeffs` halt-accepts within
    `foldHornerBound bb r coeffs` (the chained per-stage `hornerStageBound`s). Induction on
    `coeffs`, composing `hornerStage_runBounded` per stage via `seq_runBounded_compose`. -/
theorem foldHorner_runBounded (coeffs : List Nat) (bb r : Nat) (La : List Symbol) :
    RunBounded (foldHorner coeffs).2 (stageReady bb r La)
      (stageReady bb (rFold bb r coeffs) (laFold bb r La coeffs))
      (foldHornerBound bb r coeffs) := by
  induction coeffs generalizing r La with
  | nil => exact haltTM_runBounded (stageReady bb r La) (Nat.le_refl 1)
  | cons ai rest ih =>
      show RunBounded (PNP.TM.seq (hornerStage ai) (foldHorner rest).2) (stageReady bb r La) _ _
      have h_stage := hornerStage_runBounded bb r ai La (Nat.le_refl _)
      have h_rest := ih (ai + (r * (bb + 1) + bb))
        (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))
      exact seq_runBounded_compose (hornerStage ai) (foldHorner rest).2 _ _ _ _ _ h_stage h_rest

/-- The Horner accumulator fold in `acc`-space: `acc ↦ acc·n + ai`. -/
def accFold (n : Nat) : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, ai :: rest => accFold n (acc * n + ai) rest

/-- `rFold` is `≥` its initial accumulator: each Horner step only grows the acc. -/
theorem rFold_ge_init (bb : Nat) : ∀ (r : Nat) (coeffs : List Nat), r ≤ rFold bb r coeffs := by
  intro r coeffs
  induction coeffs generalizing r with
  | nil => exact Nat.le_refl _
  | cons ai rest ih =>
      have hr' : r ≤ ai + (r * (bb + 1) + bb) := by
        have : r ≤ r * (bb + 1) := Nat.le_mul_of_pos_right r (by omega)
        omega
      exact Nat.le_trans hr' (ih (ai + (r * (bb + 1) + bb)))

/-- **Scrap-length bound.** Each `laFold` Horner stage prepends a block of length `bb + r + 4`
    with `r ≤ rFold bb r coeffs`, so the scrap grows by `≤ |coeffs| · (bb + rFold bb r coeffs + 4)`. -/
theorem laFold_length_le (bb : Nat) : ∀ (r : Nat) (La : List Symbol) (coeffs : List Nat),
    (laFold bb r La coeffs).length ≤ La.length + coeffs.length * (bb + rFold bb r coeffs + 4) := by
  intro r La coeffs
  induction coeffs generalizing r La with
  | nil => simp [laFold, rFold]
  | cons ai rest ih =>
      show (laFold bb (ai + (r * (bb + 1) + bb))
              (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
                (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)) rest).length
            ≤ La.length + (rest.length + 1) * (bb + rFold bb r (ai :: rest) + 4)
      have hF : rFold bb r (ai :: rest) = rFold bb (ai + (r * (bb + 1) + bb)) rest := rfl
      have hblock : (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
            (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)).length
          = La.length + (bb + r + 4) := by
        simp [List.length_append, List.length_cons, List.length_replicate]; omega
      have hih := ih (ai + (r * (bb + 1) + bb))
        (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))
      rw [hblock] at hih
      have hrr' : r ≤ ai + (r * (bb + 1) + bb) := by
        have : r ≤ r * (bb + 1) := Nat.le_mul_of_pos_right r (by omega)
        omega
      have hrF : r ≤ rFold bb (ai + (r * (bb + 1) + bb)) rest :=
        Nat.le_trans hrr' (rFold_ge_init bb (ai + (r * (bb + 1) + bb)) rest)
      rw [hF]
      calc (laFold bb (ai + (r * (bb + 1) + bb))
              (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
                (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)) rest).length
          ≤ (La.length + (bb + r + 4))
              + rest.length * (bb + rFold bb (ai + (r * (bb + 1) + bb)) rest + 4) := hih
        _ ≤ La.length + (rest.length + 1) * (bb + rFold bb (ai + (r * (bb + 1) + bb)) rest + 4) := by
              rw [Nat.add_mul, Nat.one_mul]
              omega

/-- `rFold`'s acc (`= rFold + 1`) IS the Horner `accFold` from `r + 1`. -/
theorem rFold_succ_eq_accFold (bb r : Nat) (coeffs : List Nat) :
    rFold bb r coeffs + 1 = accFold (bb + 1) (r + 1) coeffs := by
  induction coeffs generalizing r with
  | nil => rfl
  | cons ai rest ih =>
      show rFold bb (ai + (r * (bb + 1) + bb)) rest + 1 = accFold (bb + 1) ((r + 1) * (bb + 1) + ai) rest
      rw [ih]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega

/-- Process one more (rightmost) coefficient: `accFold n acc (ys ++ [a]) = accFold n acc ys · n + a`. -/
theorem accFold_snoc (n acc : Nat) (ys : List Nat) (a : Nat) :
    accFold n acc (ys ++ [a]) = accFold n acc ys * n + a := by
  induction ys generalizing acc with
  | nil => rfl
  | cons y yt ih => exact ih (acc * n + y)

/-- **Horner = polynomial evaluation**: `eval p n = accFold n 0 p.reverse`. -/
theorem eval_eq_accFold (p : List Nat) (n : Nat) :
    Polynomial.eval p n = accFold n 0 p.reverse := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
      rw [List.reverse_cons, accFold_snoc, ← ih]
      show a + n * Polynomial.eval rest n = Polynomial.eval rest n * n + a
      rw [Nat.mul_comm]; omega

/-- **Fold = evaluation bridge.** Folding the `d` non-leading coefficients
    `(p.reverse).tail` from the prelude's accumulator (`r = ad`, i.e. acc `= ad+1` =
    leading coeff) yields a final accumulator `rFold bb ad tail + 1` that equals
    `eval p (bb+1)` exactly. (`p.reverse = (ad+1) :: tail` ⇒ leading coeff `ad+1 ≥ 1`.) -/
theorem foldHorner_acc_eval (p : Polynomial) (bb ad : Nat) (tail : List Nat)
    (hp : p.reverse = (ad + 1) :: tail) :
    rFold bb ad tail + 1 = Polynomial.eval p (bb + 1) := by
  rw [rFold_succ_eq_accFold, eval_eq_accFold, hp]
  show accFold (bb + 1) (ad + 1) tail = accFold (bb + 1) (0 * (bb + 1) + (ad + 1)) tail
  rw [Nat.zero_mul, Nat.zero_add]

/-- **Correctness, decomposition direction (`→`).** If `boundedGuessCheck Mb tm`
    accepts `input` (with `Mb` laying the budget block `⟨input.reverse ++ [mark],
    mark, mark^m⟩`), then some certificate `cert` with `|cert| ≤ m + 1` makes the
    verifier `tm` accept `input ++ cert`. The four phases are decomposed via
    `nseq_reachAccept_imp`, the budget bound comes from
    `reachIn_ntmGuessBounded_halt_inv`, and the deterministic phases are pinned by
    `RunTo_halt_tape_unique`. -/
theorem boundedGuessCheck_accepts_imp {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input : BitString) (m : Nat) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : TapeEquiv tf
      { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate m Symbol.mark })
    (h : nAccepts (boundedGuessCheck Mb tm) input) :
    ∃ cert : BitString, cert.length ≤ m + 1 ∧ accepts tm (input ++ cert) := by
  -- Outer decomposition: measure phase + the rest.
  obtain ⟨t1, ⟨k₁, hM1⟩, hRest1acc⟩ :=
    nseq_reachAccept_imp (TM.toNTM Mb)
      (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
      (NTM.initConfig (TM.toNTM Mb) input) ⟨_, rfl⟩ h
  -- The measure machine is deterministic ⇒ `t1` is `Mb`'s exact output `tf`.
  have ht1 : t1 = tf :=
    RunTo_halt_tape_unique hMb ((reachIn_toNTM Mb _ _ k₁).mp hM1).symm
  subst ht1
  -- Transport the rest's acceptance from `tf` to the canonical budget tape (NTM bisim).
  replace hRest1acc := (nReachAccept_TapeEquiv _ _ hTEb).mp hRest1acc
  -- Guess phase + the rest.
  obtain ⟨t2, ⟨kg, hGuess⟩, hRest2acc⟩ :=
    nseq_reachAccept_imp ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
      { state := MachineState.running 0,
        tape := { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                  right := List.replicate m Symbol.mark } } ⟨_, rfl⟩ hRest1acc
  -- Recover the certificate and its budget bound.
  obtain ⟨cert, hlen, ht2⟩ :=
    reachIn_ntmGuessBounded_halt_inv ((input.map bitToSymbol).reverse ++ [Symbol.mark]) m t2 kg hGuess
  refine ⟨cert, hlen, ?_⟩
  -- Closed form of the post-guess tape.
  have ht2' : t2 = { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                     head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } := by
    rw [ht2, writeBitsRight_mark_block cert ((input.map bitToSymbol).reverse ++ [Symbol.mark]) m hlen]
    congr 1
    rw [List.map_append, List.reverse_append, List.append_assoc]
  subst ht2'
  -- Cleanup phase + verify.
  obtain ⟨t3, ⟨kc, hClean⟩, hVerifyAcc⟩ :=
    nseq_reachAccept_imp (TM.toNTM cleanupReposition) (TM.toNTM tm)
      { state := MachineState.running cleanupReposition.start,
        tape := { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                  head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
      ⟨_, rfl⟩ hRest2acc
  -- The cleanup machine is deterministic ⇒ `t3` is `TapeEquiv` to `initTape (input ++ cert)`.
  have hmarkfree : ∀ s ∈ (input ++ cert).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨b, _, rfl⟩ := hs; cases b <;> decide
  obtain ⟨tout, hRunClean, hTE⟩ :=
    cleanupReposition_run ((input ++ cert).map bitToSymbol) (m - cert.length) hmarkfree
  have ht3 : t3 = tout :=
    RunTo_halt_tape_unique hRunClean ((reachIn_toNTM cleanupReposition _ _ kc).mp hClean).symm
  subst ht3
  have hTapeEq : TapeEquiv t3 (initTape (input ++ cert)) := by
    rw [← symInitTape_map (input ++ cert)]; exact hTE
  exact (reachAccept_toNTM_TapeEquiv tm hTapeEq).mp hVerifyAcc

/-- **Correctness of `boundedGuessCheck` (the `↔`).** Given a measure machine `Mb`
    that lays the budget block `⟨input.reverse ++ [mark], mark, mark^m⟩` from
    `initTape input`, the NTM accepts `input` iff some certificate of length
    `≤ m + 1` makes the verifier accept `input ++ cert`. Combining
    `boundedGuessCheck_accepts_of` (`←`) and `boundedGuessCheck_accepts_imp` (`→`).
    For the full verifier→NTM theorem, `m + 1` is instantiated to `eval p |input|`
    by the (still-open) `measureAndBudget` machine; see plan 30 §5–6. -/
theorem boundedGuessCheck_accepts_iff {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input : BitString) (m : Nat) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : TapeEquiv tf
      { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate m Symbol.mark }) :
    nAccepts (boundedGuessCheck Mb tm) input ↔
      ∃ cert : BitString, cert.length ≤ m + 1 ∧ accepts tm (input ++ cert) := by
  refine ⟨boundedGuessCheck_accepts_imp Mb tm input m tf hMb hTEb, ?_⟩
  rintro ⟨cert, hlen, hacc⟩
  exact boundedGuessCheck_accepts_of Mb tm input m tf hMb hTEb cert hlen hacc

-- ============================================================================
-- Section 12: the EXACT-budget iff (handles the `B = 0` corner)
--
-- `boundedGuessCheck_accepts_iff` gives bound `m + 1 ≥ 1`. To instantiate the
-- verifier's bound `eval p |input|` exactly we also need bound `0` (real case:
-- `p ≡ 0` ⇒ a P-language verifier with empty certificates). For `B = 0` the
-- budget tape has a `blank` head, so the guess can write 0 bits — only `cert = []`.
-- ============================================================================

/-- The exact budget tape for bound `B`: head is a budget `mark` with `B − 1` more
    (`B ≥ 1`, so `B` writable cells), or a `blank` head (`B = 0`, no writable cell).
    The single deterministic measure machine produces this per `eval p |input|`. -/
def budgetTapeFor (B : Nat) (input : BitString) : Tape :=
  match B with
  | 0     => { left := (input.map bitToSymbol).reverse ++ [Symbol.mark],
               head := Symbol.blank, right := [] }
  | m + 1 => { left := (input.map bitToSymbol).reverse ++ [Symbol.mark],
               head := Symbol.mark, right := List.replicate m Symbol.mark }

/-- **Empty-input / `B = 0` budget.** `budgetTapeFor 0 input = ⟨input.reverse ++ [mark],
    blank, []⟩` (blank head, no writable cell — only `cert = []` accepted). For the empty
    input it is reached from `initTape [] = ⟨[], blank, []⟩` by just `markPrelude` (lay the
    separator `mark` at position −1) — the `eval p 0 = 0` corner of `measureAndBudget`. -/
theorem emptyBudget_zero_run :
    RunTo markPrelude (initTape ([] : BitString)) (budgetTapeFor 0 []) :=
  markPrelude_run Symbol.blank []

/-- **Empty-input / `B ≥ 1` budget.** For `input = []` (so `n = 0`, `eval p 0 = a₀` =
    constant term), lay the budget directly from `initTape []`: `markPrelude` lays the
    separator `mark`, `layOnes c` writes the unary `one^(c+1)` block, `flipOnesToMarkLeft`
    relabels it to `mark^(c+1)` to the head's right, and one `moveRight` lands on the first
    budget cell — exactly `budgetTapeFor (c+1) []`. (The `B = 0` corner is
    `emptyBudget_zero_run`; together they cover the empty-input branch of `measureAndBudget`.) -/
def layMarksEmpty (c : Nat) :=
  PNP.TM.seq markPrelude
    (PNP.TM.seq (layOnes c).2
      (PNP.TM.seq flipOnesToMarkLeft moveRightOnce))

theorem layMarksEmpty_run (c : Nat) :
    RunTo (layMarksEmpty c) (initTape ([] : BitString)) (budgetTapeFor (c + 1) []) := by
  -- separator: initTape [] → ⟨[mark], blank, []⟩
  have h_mark : RunTo markPrelude (initTape ([] : BitString))
      { left := [Symbol.mark], head := Symbol.blank, right := [] } := by
    simpa [budgetTapeFor] using emptyBudget_zero_run
  -- lay one^(c+1): → ⟨one^c ++ [mark], one, []⟩
  have h_lay := layOnes_run c [Symbol.mark]
  -- relabel leftward: → ⟨[], mark, mark^(c+1)⟩
  have h_flip := flipOnesToMarkLeft_run c Symbol.mark [] [] (by decide)
  rw [List.append_nil] at h_flip
  -- step onto the first budget mark: → ⟨[mark], mark, mark^c⟩
  have h_mv : RunTo moveRightOnce
      { left := [], head := Symbol.mark, right := List.replicate (c + 1) Symbol.mark }
      { left := [Symbol.mark], head := Symbol.mark, right := List.replicate c Symbol.mark } := by
    have heq : Tape.moveRight
          { left := [], head := Symbol.mark, right := List.replicate (c + 1) Symbol.mark }
        = { left := [Symbol.mark], head := Symbol.mark, right := List.replicate c Symbol.mark } := by
      rw [List.replicate_succ]; simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := [], head := Symbol.mark, right := List.replicate (c + 1) Symbol.mark })
    rw [heq] at h; exact h
  have h := RunTo.seq h_mark (RunTo.seq h_lay (RunTo.seq h_flip h_mv))
  simpa [budgetTapeFor] using h

/-- **Postlude final step (the acc→budget relabel).** The clean, exact tail shared by the
    postlude (§3c) and the empty-input path: from the *pre-flip* layout — accumulator
    `one^(B−1)` (head on its rightmost `one`, here `B = c+2`) abutting a separator `mark`,
    then `RInput ++ [mark]`, with `right = []` — a single `flipOnesToMarkLeft` deposits the
    budget `mark^(B−1)` to the head's right and leaves the head on the leftmost budget cell:
    **exactly** `budgetTapeFor B input`. The separator `mark` becomes the head budget cell
    (so the `one`-block carries `B−1`, not `B` — this is why the postlude lays/keeps one
    separator and reduces the fold's `one^B` accumulator by one into it). `right = []` at
    flip time is what makes the result trailing-blank-free (hence `RunTo`-exact). This lemma
    pins the target the scrap-compaction loops (`eraseRight`/`blankScrapLeft`/`slideAccLeft`)
    must reach: `⟨one^c ++ mark :: (RInput ++ [mark]), one, []⟩`. -/
theorem accToBudget_run (c : Nat) (input : BitString) :
    RunTo flipOnesToMarkLeft
      { left := List.replicate c Symbol.one ++ Symbol.mark ::
          ((input.map bitToSymbol).reverse ++ [Symbol.mark]),
        head := Symbol.one, right := [] }
      (budgetTapeFor (c + 2) input) := by
  have h := flipOnesToMarkLeft_run c Symbol.mark
    ((input.map bitToSymbol).reverse ++ [Symbol.mark]) [] (by decide)
  rw [List.append_nil] at h
  simpa [budgetTapeFor] using h

-- ============================================================================
-- §11.5 (postlude): erase the master (right junk) into trailing blanks
--
-- With the budget interface relaxed to `TapeEquiv` (trailing blanks free), the
-- master `one^n` to the acc's right is simply blanked. `eraseRightAll` is a
-- 1-state right-sweep blanking EVERY non-blank (unlike `eraseRightMarks`, which
-- halts on `one`); `clearMaster` then walks back onto the acc.
-- ============================================================================

/-- **Erase-all right-sweep** (1-state): at any non-`blank` write `blank` and move
    right; at `blank` halt. Blanks a contiguous non-blank block (the master + its
    separators) to the head's right, leaving trailing blanks. -/
def eraseRightAll : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.blank => { nextState := MachineState.halted HaltState.accept,
                        write := Symbol.blank, move := Direction.stay }
    | s => { nextState := MachineState.running ⟨0, by omega⟩,
             write := Symbol.blank, move := Direction.right }

/-- `eraseRightAll` at a non-`blank` `s`: blank it, move right, stay running. -/
theorem step_eraseRightAll_nonblank (left right : List Symbol) (s : Symbol)
    (h : s ≠ Symbol.blank) :
    step eraseRightAll { state := MachineState.running ⟨0, by omega⟩, tape := ⟨left, s, right⟩ } =
      { state := MachineState.running ⟨0, by omega⟩,
        tape := (⟨left, Symbol.blank, right⟩ : Tape).moveRight } := by
  cases s with
  | blank => exact absurd rfl h
  | zero => rfl
  | one => rfl
  | mark => rfl

/-- `eraseRightAll` at `blank`: halt-accept, stay. -/
theorem step_eraseRightAll_blank (left right : List Symbol) :
    step eraseRightAll
        { state := MachineState.running ⟨0, by omega⟩, tape := ⟨left, Symbol.blank, right⟩ } =
      { state := MachineState.halted HaltState.accept, tape := ⟨left, Symbol.blank, right⟩ } := rfl

/-- **Erase-all full run.** From `⟨L, h, R⟩` with `h` and all of `R` non-`blank`,
    blank the head and every `R`-cell, halting at `⟨blank^(|R|+1) ++ L, blank, []⟩`. -/
theorem eraseRightAll_run (L R : List Symbol) (h : Symbol)
    (hh : h ≠ Symbol.blank) (hR : ∀ s ∈ R, s ≠ Symbol.blank) :
    RunTo eraseRightAll ⟨L, h, R⟩
      ⟨List.replicate (R.length + 1) Symbol.blank ++ L, Symbol.blank, []⟩ := by
  induction R generalizing L h with
  | nil =>
      refine RunTo.consStep eraseRightAll (t' := ⟨Symbol.blank :: L, Symbol.blank, []⟩) ?_ ?_
      · have := step_eraseRightAll_nonblank L [] h hh
        simpa [Tape.write, Tape.moveRight] using this
      · exact RunTo.ofStep eraseRightAll (step_eraseRightAll_blank (Symbol.blank :: L) [])
  | cons r rt ih =>
      refine RunTo.consStep eraseRightAll (t' := ⟨Symbol.blank :: L, r, rt⟩) ?_ ?_
      · have := step_eraseRightAll_nonblank L (r :: rt) h hh
        simpa [Tape.write, Tape.moveRight] using this
      · have hrt := ih (Symbol.blank :: L) r (hR r (by simp))
          (fun s hs => hR s (by simp [hs]))
        rw [replicate_blank_cons_eq] at hrt
        exact hrt

/-- **Erase-all step bound (§4e/L1).** `eraseRightAll` from `⟨L, h, R⟩` (all non-blank)
    halt-accepts in `≤ |R| + 2` steps (blank `h` + each `R`-cell, then halt). Mirrors
    `eraseRightAll_run` with `runBounded_consStep`. -/
theorem eraseRightAll_runBounded (L R : List Symbol) (h : Symbol)
    (hh : h ≠ Symbol.blank) (hR : ∀ s ∈ R, s ≠ Symbol.blank) {B : Nat} (hB : R.length + 2 ≤ B) :
    RunBounded eraseRightAll ⟨L, h, R⟩
      ⟨List.replicate (R.length + 1) Symbol.blank ++ L, Symbol.blank, []⟩ B := by
  refine runBounded_mono hB ?_
  clear hB
  induction R generalizing L h with
  | nil =>
      refine runBounded_consStep eraseRightAll (t' := ⟨Symbol.blank :: L, Symbol.blank, []⟩) ?_ ?_
      · have := step_eraseRightAll_nonblank L [] h hh
        simpa [Tape.write, Tape.moveRight] using this
      · exact runBounded_of_step eraseRightAll _ _ 1
          (step_eraseRightAll_blank (Symbol.blank :: L) []) (Nat.le_refl 1)
  | cons r rt ih =>
      refine runBounded_consStep eraseRightAll (t' := ⟨Symbol.blank :: L, r, rt⟩) ?_ ?_
      · have := step_eraseRightAll_nonblank L (r :: rt) h hh
        simpa [Tape.write, Tape.moveRight] using this
      · have hrt := ih (Symbol.blank :: L) r (hR r (by simp))
          (fun s hs => hR s (by simp [hs]))
        rw [replicate_blank_cons_eq] at hrt
        exact hrt

/-- **Clear the master.** From the post-fold `stageReady m r La` (head on the
    rightmost acc `one`, master `one^(m+1)` + separators to the right), step off the
    acc, blank the whole master block, and walk back onto the acc — leaving the acc
    intact with only trailing blanks where the master was. -/
def clearMaster :=
  PNP.TM.seq moveRightOnce (PNP.TM.seq eraseRightAll walkLeftToNonblank)

theorem clearMaster_run (m r : Nat) (La : List Symbol) :
    RunTo clearMaster (stageReady m r La)
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate (m + 4) Symbol.blank } := by
  -- 1: step right off the acc onto `mark_R'`.
  have h1 : RunTo moveRightOnce (stageReady m r La)
      { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (m + 1) Symbol.one ++ [Symbol.mark] } := by
    have heq : Tape.moveRight (stageReady m r La)
        = { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.mark,
            right := List.replicate (m + 1) Symbol.one ++ [Symbol.mark] } := by
      rw [show List.replicate (r + 1) Symbol.one = Symbol.one :: List.replicate r Symbol.one from rfl]
      simp [stageReady, Tape.moveRight, List.cons_append]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce (stageReady m r La))
    rw [heq] at h; exact h
  -- 2: blank the master block (mark_R', one^(m+1), mark_end) into trailing blanks.
  have h2 := eraseRightAll_run (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La)
    (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) Symbol.mark (by decide)
    (by intro s hs; rw [List.mem_append] at hs
        rcases hs with hs | hs
        · rw [List.eq_of_mem_replicate hs]; decide
        · rw [List.mem_singleton] at hs; rw [hs]; decide)
  rw [show (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]).length + 1 = m + 3 from by simp,
      show List.replicate (m + 3) Symbol.blank ++
            (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La)
          = List.replicate (m + 3) Symbol.blank ++ [Symbol.one] ++
            (List.replicate r Symbol.one ++ Symbol.mark :: La) from by
        rw [List.append_assoc, List.singleton_append,
            show List.replicate (r + 1) Symbol.one = Symbol.one :: List.replicate r Symbol.one from rfl,
            List.cons_append]] at h2
  -- 3: walk left over the trailing blanks back onto the acc's rightmost `one`.
  have h3 := walkLeftToNonblank_run [] (m + 3) Symbol.one
    (List.replicate r Symbol.one ++ Symbol.mark :: La) (by decide)
  rw [List.append_nil, show (m + 3) + 1 = m + 4 from by omega] at h3
  exact RunTo.seq h1 (RunTo.seq h2 h3)

/-- **`clearMaster` step bound (§4e/L1).** Stepping off the acc, blanking the master block,
    and walking back halt-accepts in `≤ 2·m + 10` steps. Mirrors `clearMaster_run` with the
    `eraseRightAll_runBounded`/`walkLeftToNonblank_runBounded` leaves. -/
theorem clearMaster_runBounded (m r : Nat) (La : List Symbol) {B : Nat} (hB : 2 * m + 10 ≤ B) :
    RunBounded clearMaster (stageReady m r La)
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate (m + 4) Symbol.blank } B := by
  have h1 : RunBounded moveRightOnce (stageReady m r La)
      { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (m + 1) Symbol.one ++ [Symbol.mark] } 1 := by
    have heq : Tape.moveRight (stageReady m r La)
        = { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.mark,
            right := List.replicate (m + 1) Symbol.one ++ [Symbol.mark] } := by
      rw [show List.replicate (r + 1) Symbol.one = Symbol.one :: List.replicate r Symbol.one from rfl]
      simp [stageReady, Tape.moveRight, List.cons_append]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have h2 : RunBounded eraseRightAll
      { left := List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La, head := Symbol.mark,
        right := List.replicate (m + 1) Symbol.one ++ [Symbol.mark] }
      { left := List.replicate (m + 3) Symbol.blank ++ [Symbol.one] ++
          (List.replicate r Symbol.one ++ Symbol.mark :: La), head := Symbol.blank, right := [] }
      (m + 4) := by
    have h := eraseRightAll_runBounded (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La)
      (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) Symbol.mark (by decide)
      (by intro s hs; rw [List.mem_append] at hs
          rcases hs with hs | hs
          · rw [List.eq_of_mem_replicate hs]; decide
          · rw [List.mem_singleton] at hs; rw [hs]; decide)
      (B := m + 4) (by simp)
    rw [show (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]).length + 1 = m + 3 from by simp,
        show List.replicate (m + 3) Symbol.blank ++
              (List.replicate (r + 1) Symbol.one ++ Symbol.mark :: La)
            = List.replicate (m + 3) Symbol.blank ++ [Symbol.one] ++
              (List.replicate r Symbol.one ++ Symbol.mark :: La) from by
          rw [List.append_assoc, List.singleton_append,
              show List.replicate (r + 1) Symbol.one = Symbol.one :: List.replicate r Symbol.one from rfl,
              List.cons_append]] at h
    exact h
  have h3 : RunBounded walkLeftToNonblank
      { left := List.replicate (m + 3) Symbol.blank ++ [Symbol.one] ++
          (List.replicate r Symbol.one ++ Symbol.mark :: La), head := Symbol.blank, right := [] }
      { left := List.replicate r Symbol.one ++ Symbol.mark :: La, head := Symbol.one,
        right := List.replicate (m + 4) Symbol.blank } (m + 5) := by
    have h := walkLeftToNonblank_runBounded [] (m + 3) Symbol.one
      (List.replicate r Symbol.one ++ Symbol.mark :: La) (by decide) (B := m + 5) (by omega)
    rw [List.append_nil, show (m + 3) + 1 = m + 4 from by omega] at h
    exact h
  have hc := seq_runBounded_compose moveRightOnce (PNP.TM.seq eraseRightAll walkLeftToNonblank)
    _ _ _ 1 ((m + 4) + (m + 5)) h1
    (seq_runBounded_compose eraseRightAll walkLeftToNonblank _ _ _ (m + 4) (m + 5) h2 h3)
  exact runBounded_mono (by omega) hc

-- ============================================================================
-- §11.5 (postlude): blank the interior scrap down to the input
--
-- `blankLeftToBit` sweeps LEFT, blanking every `blank`/`mark` it crosses, halting
-- on the first input bit (`zero`/`one` = `RInput`'s right edge). It turns the
-- mixed `{blank,mark}` `laFold` scrap between the accumulator and `RInput` into a
-- clean blank run, so the final block-move navigates pure blanks. (Input bits are
-- `{zero,one}`; scrap is `{blank,mark}` — the alphabet split makes the stop exact.)
-- ============================================================================

/-- **Blank-left-to-bit sweep** (1-state): at `zero`/`one` halt; else (`blank`/`mark`)
    write `blank` and move left. -/
def blankLeftToBit : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.zero => { nextState := MachineState.halted HaltState.accept,
                       write := Symbol.zero, move := Direction.stay }
    | Symbol.one  => { nextState := MachineState.halted HaltState.accept,
                       write := Symbol.one, move := Direction.stay }
    | _ => { nextState := MachineState.running ⟨0, by omega⟩,
             write := Symbol.blank, move := Direction.left }

/-- `blankLeftToBit` on a non-bit `s` (`blank`/`mark`): blank it, move left. -/
theorem step_blankLeftToBit_scrap (left right : List Symbol) (s : Symbol)
    (h0 : s ≠ Symbol.zero) (h1 : s ≠ Symbol.one) :
    step blankLeftToBit { state := MachineState.running ⟨0, by omega⟩, tape := ⟨left, s, right⟩ } =
      { state := MachineState.running ⟨0, by omega⟩,
        tape := (⟨left, Symbol.blank, right⟩ : Tape).moveLeft } := by
  cases s with
  | zero => exact absurd rfl h0
  | one => exact absurd rfl h1
  | blank => rfl
  | mark => rfl

/-- `blankLeftToBit` on an input bit (`zero`/`one`): halt-accept, stay. -/
theorem step_blankLeftToBit_bit (left right : List Symbol) (s : Symbol)
    (h : s = Symbol.zero ∨ s = Symbol.one) :
    step blankLeftToBit { state := MachineState.running ⟨0, by omega⟩, tape := ⟨left, s, right⟩ } =
      { state := MachineState.halted HaltState.accept, tape := ⟨left, s, right⟩ } := by
  rcases h with h | h <;> (subst h; rfl)

/-- **Blank-left-to-bit full run.** From `⟨pre ++ bit :: rest, h, R⟩` with `h` and all of
    `pre` non-bits (`blank`/`mark`) and `bit` an input bit, blank `h` and all of `pre`,
    halting on `bit`: `⟨rest, bit, blank^(|pre|+1) ++ R⟩`. -/
theorem blankLeftToBit_run (pre : List Symbol) :
    ∀ (rest R : List Symbol) (h bit : Symbol),
      h ≠ Symbol.zero → h ≠ Symbol.one →
      (∀ s ∈ pre, s ≠ Symbol.zero ∧ s ≠ Symbol.one) →
      (bit = Symbol.zero ∨ bit = Symbol.one) →
      RunTo blankLeftToBit ⟨pre ++ bit :: rest, h, R⟩
        ⟨rest, bit, List.replicate (pre.length + 1) Symbol.blank ++ R⟩ := by
  induction pre with
  | nil =>
      intro rest R h bit hh0 hh1 _ hbit
      refine RunTo.consStep blankLeftToBit (t' := ⟨rest, bit, Symbol.blank :: R⟩) ?_ ?_
      · have := step_blankLeftToBit_scrap (bit :: rest) R h hh0 hh1
        simpa [Tape.moveLeft] using this
      · exact RunTo.ofStep blankLeftToBit
          (step_blankLeftToBit_bit rest (Symbol.blank :: R) bit hbit)
  | cons p pt ih =>
      intro rest R h bit hh0 hh1 hpre hbit
      refine RunTo.consStep blankLeftToBit
        (t' := ⟨pt ++ bit :: rest, p, Symbol.blank :: R⟩) ?_ ?_
      · have := step_blankLeftToBit_scrap ((p :: pt) ++ bit :: rest) R h hh0 hh1
        simpa [List.cons_append, Tape.moveLeft] using this
      · have hp := hpre p (by simp)
        have hih := ih rest (Symbol.blank :: R) p bit hp.1 hp.2
          (fun s hs => hpre s (by simp [hs])) hbit
        rw [replicate_blank_cons_eq] at hih
        exact hih

/-- **Blank-left-to-bit step bound (§4e/L1).** `blankLeftToBit` over a `|pre|`-cell scrap prefix
    halt-accepts in `≤ |pre| + 2` steps. Mirrors `blankLeftToBit_run` with `runBounded_consStep`. -/
theorem blankLeftToBit_runBounded (pre : List Symbol) :
    ∀ (rest R : List Symbol) (h bit : Symbol) {B : Nat},
      h ≠ Symbol.zero → h ≠ Symbol.one →
      (∀ s ∈ pre, s ≠ Symbol.zero ∧ s ≠ Symbol.one) →
      (bit = Symbol.zero ∨ bit = Symbol.one) →
      pre.length + 2 ≤ B →
      RunBounded blankLeftToBit ⟨pre ++ bit :: rest, h, R⟩
        ⟨rest, bit, List.replicate (pre.length + 1) Symbol.blank ++ R⟩ B := by
  induction pre with
  | nil =>
      intro rest R h bit B hh0 hh1 _ hbit hB
      refine runBounded_mono hB ?_
      refine runBounded_consStep blankLeftToBit (t' := ⟨rest, bit, Symbol.blank :: R⟩) ?_ ?_
      · have := step_blankLeftToBit_scrap (bit :: rest) R h hh0 hh1
        simpa [Tape.moveLeft] using this
      · exact runBounded_of_step blankLeftToBit _ _ 1
          (step_blankLeftToBit_bit rest (Symbol.blank :: R) bit hbit) (Nat.le_refl 1)
  | cons p pt ih =>
      intro rest R h bit B hh0 hh1 hpre hbit hB
      refine runBounded_mono hB ?_
      refine runBounded_consStep blankLeftToBit
        (t' := ⟨pt ++ bit :: rest, p, Symbol.blank :: R⟩) ?_ ?_
      · have := step_blankLeftToBit_scrap ((p :: pt) ++ bit :: rest) R h hh0 hh1
        simpa [List.cons_append, Tape.moveLeft] using this
      · have hp := hpre p (by simp)
        have hih := ih rest (Symbol.blank :: R) p bit hp.1 hp.2
          (fun s hs => hpre s (by simp [hs])) hbit (Nat.le_refl _)
        rw [replicate_blank_cons_eq] at hih
        exact hih

/-- **Blank the scrap.** From `clearMaster`'s output, `walkLeftToMark` crosses the acc
    (relocating it into `right`) onto `mark_R`, then `blankLeftToBit` blanks `mark_R` and
    the whole `{blank,mark}` `laFold` scrap, halting on `RInput`'s rightmost bit. Leaves the
    acc `one^(r+1)` floating in `right` past a clean blank gap, `RInput`'s tail in `left`. -/
def blankScrap := PNP.TM.seq walkLeftToMark blankLeftToBit

theorem blankScrap_run (r m : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) :
    RunTo blankScrap
      { left := List.replicate r Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one, right := List.replicate (m + 4) Symbol.blank }
      { left := rest, head := bit,
        right := List.replicate (scrapPre.length + 1) Symbol.blank ++
          (List.replicate (r + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } := by
  have h1 : RunTo walkLeftToMark
      { left := List.replicate r Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one, right := List.replicate (m + 4) Symbol.blank }
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := List.replicate (r + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank } := by
    have h := walkLeftToMark_run (List.replicate r Symbol.one)
      (List.replicate (m + 4) Symbol.blank) Symbol.one (scrapPre ++ bit :: rest)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_cons_eq] at h
    exact h
  have h2 := blankLeftToBit_run scrapPre rest
    (List.replicate (r + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank)
    Symbol.mark bit (by decide) (by decide) hscrap hbit
  exact RunTo.seq h1 h2

/-- **`blankScrap` step bound (§4e/L1).** `walkLeftToMark` (cross the acc) then `blankLeftToBit`
    (blank the scrap to the input bit) halt-accepts in `≤ r + |scrapPre| + 4` steps. Mirrors
    `blankScrap_run`. -/
theorem blankScrap_runBounded (r m : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) {B : Nat}
    (hB : r + scrapPre.length + 4 ≤ B) :
    RunBounded blankScrap
      { left := List.replicate r Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one, right := List.replicate (m + 4) Symbol.blank }
      { left := rest, head := bit,
        right := List.replicate (scrapPre.length + 1) Symbol.blank ++
          (List.replicate (r + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } B := by
  have h1 : RunBounded walkLeftToMark
      { left := List.replicate r Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one, right := List.replicate (m + 4) Symbol.blank }
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := List.replicate (r + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank } (r + 2) := by
    have h := walkLeftToMark_runBounded (List.replicate r Symbol.one)
      (List.replicate (m + 4) Symbol.blank) Symbol.one (scrapPre ++ bit :: rest)
      (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := r + 2) (by simp)
    rw [List.reverse_replicate, replicate_cons_eq] at h
    exact h
  have h2 := blankLeftToBit_runBounded scrapPre rest
    (List.replicate (r + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank)
    Symbol.mark bit (by decide) (by decide) hscrap hbit (Nat.le_refl _)
  have hc := seq_runBounded_compose walkLeftToMark blankLeftToBit _ _ _ (r + 2)
    (scrapPre.length + 2) h1 h2
  exact runBounded_mono (by omega) hc

/-- **`walkRightToNonblank` as a `RunTo`** (the missing run-wrapper, mirror of
    `walkLeftToNonblank_run`): from `⟨left, blank, blank^K ++ [fnb] ++ rest⟩` walk right over
    the `K` blanks to the first non-blank `fnb`. -/
theorem walkRightToNonblank_run (left : List Symbol) (K : Nat) (fnb : Symbol)
    (rest : List Symbol) (h_fnb : fnb ≠ Symbol.blank) :
    RunTo walkRightToNonblank
      ⟨left, Symbol.blank, List.replicate K Symbol.blank ++ [fnb] ++ rest⟩
      ⟨List.replicate (K + 1) Symbol.blank ++ left, fnb, rest⟩ :=
  run_of_parts walkRightToNonblank
    ⟨MachineState.running ⟨0, by omega⟩,
      ⟨left, Symbol.blank, List.replicate K Symbol.blank ++ [fnb] ++ rest⟩⟩
    (K + 2) ⟨List.replicate (K + 1) Symbol.blank ++ left, fnb, rest⟩
    (walkRightToNonblank_acceptsAt K fnb rest h_fnb)
    (walkRightToNonblank_tape_at K fnb rest h_fnb)
    (fun i _ => ⟨⟨0, by omega⟩, walkRightToNonblank_running_at i left K fnb rest h_fnb (by omega)⟩)

-- ============================================================================
-- §11.5 (postlude): the PULL loop — shift the acc `one`-block left over a pure
-- blank gap to abut the wall (`mark_sep` + `RInput`). Body transfers one `one`
-- per iteration to the built block at the wall; `loop_with_exit … mark` exits on
-- the sentinel `mark` past the acc. The gap stays size `g`, translating right.
-- ============================================================================

/-- **Pull body** (6 gadgets): blank the source `one` (the leftmost not-yet-pulled), walk
    left over the gap to the built block, step into the gap and deposit a `one` (built grows
    by one), step back into the gap and walk right to the next source `one` / the sentinel. -/
def pullBody :=
  PNP.TM.seq (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq walkLeftToNonblank
      (PNP.TM.seq moveRightOnce
        (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay)
          (PNP.TM.seq moveRightOnce walkRightToNonblank))))

/-- The pull invariant: head on the leftmost source `one`, `bd+1` built `one`s abutting the
    wall `W` past the gap `blank^(gg+1)`, `b` more source `one`s then the tail `Lt`. The
    `left` is RIGHT-grouped to match the `walk*Nonblank` run-forms. -/
def pullInv (gg bd b : Nat) (W Lt : List Symbol) : Tape :=
  { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W),
    head := Symbol.one, right := List.replicate b Symbol.one ++ Lt }

/-- **Pull body, continue step** (`b ≥ 1`): transfer one source `one` to the built block,
    landing on the next source `one`. `pullInv gg bd (bcont+1) → pullInv gg (bd+1) bcont`. -/
theorem pullBody_run_step (gg bd bcont : Nat) (W Lt : List Symbol) :
    RunTo pullBody (pullInv gg bd (bcont + 1) W Lt) (pullInv gg (bd + 1) bcont W Lt) := by
  have s1 : RunTo (writeAndHalt Symbol.blank Direction.stay) (pullInv gg bd (bcont + 1) W Lt)
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W),
        head := Symbol.blank, right := List.replicate (bcont + 1) Symbol.one ++ Lt } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay (pullInv gg bd (bcont + 1) W Lt))
    simpa [pullInv, applyMove, Tape.write] using h
  have s2 : RunTo walkLeftToNonblank
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W),
        head := Symbol.blank, right := List.replicate (bcont + 1) Symbol.one ++ Lt }
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
    have h := walkLeftToNonblank_run (List.replicate (bcont + 1) Symbol.one ++ Lt) (gg + 1)
      Symbol.one (List.replicate bd Symbol.one ++ W) (by decide)
    rw [show List.replicate (gg + 1) Symbol.blank ++ [Symbol.one] ++
            (List.replicate bd Symbol.one ++ W)
          = List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W) from by
          rw [List.append_assoc]; rfl] at h
    exact h
  have s3 : RunTo moveRightOnce
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
    have heq : Tape.moveRight
          { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
            right := List.replicate (gg + 2) Symbol.blank ++
              (List.replicate (bcont + 1) Symbol.one ++ Lt) }
        = { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
      rw [show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) })
    rw [heq] at h; exact h
  have s4 : RunTo (writeAndHalt Symbol.one Direction.stay)
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
          right := List.replicate (gg + 1) Symbol.blank ++
            (List.replicate (bcont + 1) Symbol.one ++ Lt) })
    simpa [applyMove, Tape.write] using h
  have s5 : RunTo moveRightOnce
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
        head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
    have heq : Tape.moveRight
          { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
            right := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 1) Symbol.one ++ Lt) }
        = { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
            head := Symbol.blank,
            right := List.replicate gg Symbol.blank ++
              (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) })
    rw [heq] at h; exact h
  have s6 : RunTo walkRightToNonblank
      { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
        head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      (pullInv gg (bd + 1) bcont W Lt) := by
    have h := walkRightToNonblank_run
      (Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W))) gg Symbol.one
      (List.replicate bcont Symbol.one ++ Lt) (by decide)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.one] ++
            (List.replicate bcont Symbol.one ++ Lt)
          = List.replicate gg Symbol.blank ++
            (List.replicate (bcont + 1) Symbol.one ++ Lt) from by
          rw [List.append_assoc]; rfl] at h
    -- h output left = blank^(gg+1) ++ (one :: (one :: (one^bd ++ W))) = pullInv's left.
    rw [show List.replicate (gg + 1) Symbol.blank ++
            (Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)))
          = List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 2) Symbol.one ++ W) from by
          rw [show List.replicate (bd + 2) Symbol.one
                = Symbol.one :: Symbol.one :: List.replicate bd Symbol.one from rfl,
              List.cons_append, List.cons_append]] at h
    exact h
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 s6))))

/-- **Pull body, last step** (`b = 0`): transfer the final source `one`; the closing
    `walkRightToNonblank` lands on the sentinel `mark` (no source left) ⇒ the loop exits. -/
theorem pullBody_run_last (gg bd : Nat) (W trail : List Symbol) :
    RunTo pullBody (pullInv gg bd 0 W (Symbol.mark :: trail))
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 2) Symbol.one ++ W),
        head := Symbol.mark, right := trail } := by
  have s1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      (pullInv gg bd 0 W (Symbol.mark :: trail))
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W),
        head := Symbol.blank, right := Symbol.mark :: trail } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay (pullInv gg bd 0 W (Symbol.mark :: trail)))
    simpa [pullInv, applyMove, Tape.write] using h
  have s2 : RunTo walkLeftToNonblank
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W),
        head := Symbol.blank, right := Symbol.mark :: trail }
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++ (Symbol.mark :: trail) } := by
    have h := walkLeftToNonblank_run (Symbol.mark :: trail) (gg + 1)
      Symbol.one (List.replicate bd Symbol.one ++ W) (by decide)
    rw [show List.replicate (gg + 1) Symbol.blank ++ [Symbol.one] ++
            (List.replicate bd Symbol.one ++ W)
          = List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W) from by
          rw [List.append_assoc]; rfl] at h
    exact h
  have s3 : RunTo moveRightOnce
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++ (Symbol.mark :: trail) }
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) } := by
    have heq : Tape.moveRight
          { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
            right := List.replicate (gg + 2) Symbol.blank ++ (Symbol.mark :: trail) }
        = { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) } := by
      rw [show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++ (Symbol.mark :: trail) })
    rw [heq] at h; exact h
  have s4 : RunTo (writeAndHalt Symbol.one Direction.stay)
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) }
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
          right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) })
    simpa [applyMove, Tape.write] using h
  have s5 : RunTo moveRightOnce
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) }
      { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
        head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++ (Symbol.mark :: trail) } := by
    have heq : Tape.moveRight
          { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
            right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) }
        = { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
            head := Symbol.blank,
            right := List.replicate gg Symbol.blank ++ (Symbol.mark :: trail) } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) })
    rw [heq] at h; exact h
  have s6 : RunTo walkRightToNonblank
      { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
        head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++ (Symbol.mark :: trail) }
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 2) Symbol.one ++ W),
        head := Symbol.mark, right := trail } := by
    have h := walkRightToNonblank_run
      (Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W))) gg Symbol.mark
      trail (by decide)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.mark] ++ trail
          = List.replicate gg Symbol.blank ++ (Symbol.mark :: trail) from by
          rw [List.append_assoc]; rfl,
        show List.replicate (gg + 1) Symbol.blank ++
            (Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)))
          = List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 2) Symbol.one ++ W) from by
          rw [show List.replicate (bd + 2) Symbol.one
                = Symbol.one :: Symbol.one :: List.replicate bd Symbol.one from rfl,
              List.cons_append, List.cons_append]] at h
    exact h
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 s6))))

/-- The pull body never re-hits its start reading `mark` (leading `writeAndHalt blank`). -/
theorem pullBody_noexit (t : Tape) (h_head : t.head = Symbol.one) (i : Nat) :
    ¬((steps pullBody ⟨MachineState.running pullBody.start, t⟩ i).state
        = MachineState.running pullBody.start ∧
      (steps pullBody ⟨MachineState.running pullBody.start, t⟩ i).tape.read = Symbol.mark) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero =>
      rw [steps_zero] at hread
      have hm : t.head = Symbol.mark := hread
      rw [h_head] at hm; exact absurd hm (by decide)
  | succ k =>
      exact seq_state_ne_start_after_one (writeAndHalt Symbol.blank Direction.stay)
        (PNP.TM.seq walkLeftToNonblank (PNP.TM.seq moveRightOnce
          (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay)
            (PNP.TM.seq moveRightOnce walkRightToNonblank))))
        t (congrArg Config.state (step_writeAndHalt Symbol.blank Direction.stay t)) k hstate

/-- `pullBody_run_step` packaged as a `loop_with_exit` 4-tuple. -/
theorem pullBody_running_step (gg bd bcont : Nat) (W Lt : List Symbol) :
    ∃ N, steps pullBody ⟨MachineState.running pullBody.start, pullInv gg bd (bcont + 1) W Lt⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, pullInv gg (bd + 1) bcont W Lt⟩
    ∧ (∀ i ≤ N, ∃ q, (steps pullBody
        ⟨MachineState.running pullBody.start, pullInv gg bd (bcont + 1) W Lt⟩ i).state
          = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps pullBody
        ⟨MachineState.running pullBody.start, pullInv gg bd (bcont + 1) W Lt⟩ i).state
          = MachineState.running pullBody.start ∧
      (steps pullBody
        ⟨MachineState.running pullBody.start, pullInv gg bd (bcont + 1) W Lt⟩ i).tape.read = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := pullBody_run_step gg bd bcont W Lt
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp [pullInv] at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => pullBody_noexit _ (by simp [pullInv]) i⟩

/-- `pullBody_run_last` packaged as a `loop_with_exit` 4-tuple. -/
theorem pullBody_running_last (gg bd : Nat) (W trail : List Symbol) :
    ∃ N, steps pullBody
        ⟨MachineState.running pullBody.start, pullInv gg bd 0 W (Symbol.mark :: trail)⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 2) Symbol.one ++ W),
            head := Symbol.mark, right := trail }⟩
    ∧ (∀ i ≤ N, ∃ q, (steps pullBody
        ⟨MachineState.running pullBody.start, pullInv gg bd 0 W (Symbol.mark :: trail)⟩ i).state
          = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps pullBody
        ⟨MachineState.running pullBody.start, pullInv gg bd 0 W (Symbol.mark :: trail)⟩ i).state
          = MachineState.running pullBody.start ∧
      (steps pullBody
        ⟨MachineState.running pullBody.start, pullInv gg bd 0 W (Symbol.mark :: trail)⟩ i).tape.read
          = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := pullBody_run_last gg bd W trail
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp [pullInv] at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => pullBody_noexit _ (by simp [pullInv]) i⟩

/-- **Pull body step bound (§4e/L1), continue case.** One `pullBody` iteration transfers one
    source `one` to the built block in `≤ 2·gg + 9` steps. The walks cross only the constant gap
    `gg`, NOT the growing built block, so the bound is independent of `bd`/`bcont`. Mirrors
    `pullBody_run_step` with the `walk*Nonblank_runBounded` leaves and `seq_runBounded_compose`. -/
theorem pullBody_runBounded_step (gg bd bcont : Nat) (W Lt : List Symbol) {B : Nat}
    (hB : 2 * gg + 9 ≤ B) :
    RunBounded pullBody (pullInv gg bd (bcont + 1) W Lt) (pullInv gg (bd + 1) bcont W Lt) B := by
  have s1 : RunBounded (writeAndHalt Symbol.blank Direction.stay) (pullInv gg bd (bcont + 1) W Lt)
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W),
        head := Symbol.blank, right := List.replicate (bcont + 1) Symbol.one ++ Lt } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have s2 : RunBounded walkLeftToNonblank
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W),
        head := Symbol.blank, right := List.replicate (bcont + 1) Symbol.one ++ Lt }
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) } (gg + 3) := by
    have h := walkLeftToNonblank_runBounded (List.replicate (bcont + 1) Symbol.one ++ Lt) (gg + 1)
      Symbol.one (List.replicate bd Symbol.one ++ W) (by decide) (B := gg + 3) (by omega)
    rw [show List.replicate (gg + 1) Symbol.blank ++ [Symbol.one] ++
            (List.replicate bd Symbol.one ++ W)
          = List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W) from by
          rw [List.append_assoc]; rfl] at h
    exact h
  have s3 : RunBounded moveRightOnce
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) } 1 := by
    have heq : Tape.moveRight
          { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
            right := List.replicate (gg + 2) Symbol.blank ++
              (List.replicate (bcont + 1) Symbol.one ++ Lt) }
        = { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
      rw [show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have s4 : RunBounded (writeAndHalt Symbol.one Direction.stay)
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.one Direction.stay _) (Nat.le_refl 1)
  have s5 : RunBounded moveRightOnce
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
        head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) } 1 := by
    have heq : Tape.moveRight
          { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
            right := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 1) Symbol.one ++ Lt) }
        = { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
            head := Symbol.blank,
            right := List.replicate gg Symbol.blank ++
              (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have s6 : RunBounded walkRightToNonblank
      { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
        head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      (pullInv gg (bd + 1) bcont W Lt) (gg + 2) := by
    have h := walkRightToNonblank_runBounded
      (Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)))
      (List.replicate bcont Symbol.one ++ Lt) gg Symbol.one (by decide) (B := gg + 2) (by omega)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.one] ++
            (List.replicate bcont Symbol.one ++ Lt)
          = List.replicate gg Symbol.blank ++
            (List.replicate (bcont + 1) Symbol.one ++ Lt) from by
          rw [List.append_assoc]; rfl] at h
    rw [show List.replicate (gg + 1) Symbol.blank ++
            (Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)))
          = List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 2) Symbol.one ++ W) from by
          rw [show List.replicate (bd + 2) Symbol.one
                = Symbol.one :: Symbol.one :: List.replicate bd Symbol.one from rfl,
              List.cons_append, List.cons_append]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq walkLeftToNonblank (PNP.TM.seq moveRightOnce
      (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay) (PNP.TM.seq moveRightOnce walkRightToNonblank))))
    _ _ _ 1 ((gg + 3) + (1 + (1 + (1 + (gg + 2))))) s1
    (seq_runBounded_compose walkLeftToNonblank _ _ _ _ (gg + 3) (1 + (1 + (1 + (gg + 2)))) s2
      (seq_runBounded_compose moveRightOnce _ _ _ _ 1 (1 + (1 + (gg + 2))) s3
        (seq_runBounded_compose (writeAndHalt Symbol.one Direction.stay) _ _ _ _ 1 (1 + (gg + 2)) s4
          (seq_runBounded_compose moveRightOnce walkRightToNonblank _ _ _ 1 (gg + 2) s5 s6))))
  exact runBounded_mono (by omega) hc

/-- **Pull body step bound (§4e/L1), last case.** The exit iteration (`b = 0`; the closing
    `walkRightToNonblank` lands on the sentinel `mark`) halt-accepts in `≤ 2·gg + 9` steps. -/
theorem pullBody_runBounded_last (gg bd : Nat) (W trail : List Symbol) {B : Nat}
    (hB : 2 * gg + 9 ≤ B) :
    RunBounded pullBody (pullInv gg bd 0 W (Symbol.mark :: trail))
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 2) Symbol.one ++ W),
        head := Symbol.mark, right := trail } B := by
  have s1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      (pullInv gg bd 0 W (Symbol.mark :: trail))
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W),
        head := Symbol.blank, right := Symbol.mark :: trail } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have s2 : RunBounded walkLeftToNonblank
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W),
        head := Symbol.blank, right := Symbol.mark :: trail }
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++ (Symbol.mark :: trail) } (gg + 3) := by
    have h := walkLeftToNonblank_runBounded (Symbol.mark :: trail) (gg + 1)
      Symbol.one (List.replicate bd Symbol.one ++ W) (by decide) (B := gg + 3) (by omega)
    rw [show List.replicate (gg + 1) Symbol.blank ++ [Symbol.one] ++
            (List.replicate bd Symbol.one ++ W)
          = List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 1) Symbol.one ++ W) from by
          rw [List.append_assoc]; rfl] at h
    exact h
  have s3 : RunBounded moveRightOnce
      { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++ (Symbol.mark :: trail) }
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) } 1 := by
    have heq : Tape.moveRight
          { left := List.replicate bd Symbol.one ++ W, head := Symbol.one,
            right := List.replicate (gg + 2) Symbol.blank ++ (Symbol.mark :: trail) }
        = { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) } := by
      rw [show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have s4 : RunBounded (writeAndHalt Symbol.one Direction.stay)
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) }
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.one Direction.stay _) (Nat.le_refl 1)
  have s5 : RunBounded moveRightOnce
      { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) }
      { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
        head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++ (Symbol.mark :: trail) } 1 := by
    have heq : Tape.moveRight
          { left := Symbol.one :: (List.replicate bd Symbol.one ++ W), head := Symbol.one,
            right := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: trail) }
        = { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
            head := Symbol.blank,
            right := List.replicate gg Symbol.blank ++ (Symbol.mark :: trail) } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have s6 : RunBounded walkRightToNonblank
      { left := Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)),
        head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++ (Symbol.mark :: trail) }
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 2) Symbol.one ++ W),
        head := Symbol.mark, right := trail } (gg + 2) := by
    have h := walkRightToNonblank_runBounded
      (Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)))
      trail gg Symbol.mark (by decide) (B := gg + 2) (by omega)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.mark] ++ trail
          = List.replicate gg Symbol.blank ++ (Symbol.mark :: trail) from by
          rw [List.append_assoc]; rfl,
        show List.replicate (gg + 1) Symbol.blank ++
            (Symbol.one :: (Symbol.one :: (List.replicate bd Symbol.one ++ W)))
          = List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 2) Symbol.one ++ W) from by
          rw [show List.replicate (bd + 2) Symbol.one
                = Symbol.one :: Symbol.one :: List.replicate bd Symbol.one from rfl,
              List.cons_append, List.cons_append]] at h
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq walkLeftToNonblank (PNP.TM.seq moveRightOnce
      (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay) (PNP.TM.seq moveRightOnce walkRightToNonblank))))
    _ _ _ 1 ((gg + 3) + (1 + (1 + (1 + (gg + 2))))) s1
    (seq_runBounded_compose walkLeftToNonblank _ _ _ _ (gg + 3) (1 + (1 + (1 + (gg + 2)))) s2
      (seq_runBounded_compose moveRightOnce _ _ _ _ 1 (1 + (1 + (gg + 2))) s3
        (seq_runBounded_compose (writeAndHalt Symbol.one Direction.stay) _ _ _ _ 1 (1 + (gg + 2)) s4
          (seq_runBounded_compose moveRightOnce walkRightToNonblank _ _ _ 1 (gg + 2) s5 s6))))
  exact runBounded_mono (by omega) hc

/-- **The pull loop.** Shifts the acc `one`-block left over the pure-blank gap to abut the
    wall, exiting on the sentinel `mark`. Induction on the source count `b`. -/
def pullLoop := loop_with_exit pullBody Symbol.mark

theorem pullLoop_run (gg bd b : Nat) (W trail : List Symbol) :
    RunTo pullLoop (pullInv gg bd b W (Symbol.mark :: trail))
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + b + 2) Symbol.one ++ W),
        head := Symbol.mark, right := trail } := by
  induction b generalizing bd with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := pullBody_running_last gg bd W trail
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit pullBody Symbol.mark)
              ⟨MachineState.running pullBody.start, pullInv gg bd 0 W (Symbol.mark :: trail)⟩
              ((N' + 1) + 1) = _
        rw [steps_add, loop_with_exit_runs_body_then_loops pullBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit pullBody Symbol.mark _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit pullBody Symbol.mark)
            ⟨MachineState.running pullBody.start, pullInv gg bd 0 W (Symbol.mark :: trail)⟩ i).state
              = MachineState.running q
        exact loop_with_exit_running_single pullBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | succ b ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := pullBody_running_step gg bd b W (Symbol.mark :: trail)
      obtain ⟨M, hMhalt, hMrun⟩ := ih (bd + 1)
      have h_iter : steps (loop_with_exit pullBody Symbol.mark)
          ⟨MachineState.running pullBody.start, pullInv gg bd (b + 1) W (Symbol.mark :: trail)⟩ (N' + 1)
          = ⟨MachineState.running pullBody.start, pullInv gg (bd + 1) b W (Symbol.mark :: trail)⟩ := by
        rw [loop_with_exit_runs_body_then_loops pullBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + M, ?_, ?_⟩
      · show steps (loop_with_exit pullBody Symbol.mark)
              ⟨MachineState.running pullBody.start, pullInv gg bd (b + 1) W (Symbol.mark :: trail)⟩
              ((N' + 1) + M) = _
        rw [steps_add, h_iter, show bd + (b + 1) + 2 = (bd + 1) + b + 2 from by omega]
        exact hMhalt
      · intro i hi
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · show ∃ q, (steps (loop_with_exit pullBody Symbol.mark)
              ⟨MachineState.running pullBody.start, pullInv gg bd (b + 1) W (Symbol.mark :: trail)⟩ i).state
                = MachineState.running q
          exact loop_with_exit_running_single pullBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          show ∃ q, (steps (loop_with_exit pullBody Symbol.mark)
              ⟨MachineState.running pullBody.start, pullInv gg bd (b + 1) W (Symbol.mark :: trail)⟩
              ((N' + 1) + i')).state = MachineState.running q
          rw [steps_add, h_iter]
          exact hMrun i' (by omega)

/-- **`pullLoop` step bound (§4e/L1).** Pulling the `b+1` source `one`s across the gap halt-accepts
    in `≤ (b+1)·(2·gg + 9) + 1` steps (`O(b·gg)`; the per-iteration body bound `2·gg + 9` is
    CONSTANT — the walks cross only the gap, not the built block — so the loop bound is linear, not
    quadratic). Same recipe as `gapCompact_runBounded`, but with an invariant (un-shifted) `K0`. -/
theorem pullLoop_runBounded (gg bd b : Nat) (W trail : List Symbol) :
    RunBounded pullLoop (pullInv gg bd b W (Symbol.mark :: trail))
      { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + b + 2) Symbol.one ++ W),
        head := Symbol.mark, right := trail }
      ((b + 1) * (2 * gg + 9) + 1) := by
  have hbound : ∃ M, M ≤ (b + 1) * (2 * gg + 9) + 1 ∧
      steps pullLoop ⟨MachineState.running pullBody.start, pullInv gg bd b W (Symbol.mark :: trail)⟩ M
      = ⟨MachineState.halted HaltState.accept,
          { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + b + 2) Symbol.one ++ W),
            head := Symbol.mark, right := trail }⟩ := by
    induction b generalizing bd with
    | zero =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := pullBody_running_last gg bd W trail
        have hcount : N' + 1 ≤ 2 * gg + 9 :=
          run_count_le_runBounded pullBody
            (pullBody_runBounded_last gg bd W trail (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        refine ⟨(N' + 1) + 1, by omega, ?_⟩
        show steps (loop_with_exit pullBody Symbol.mark)
              ⟨MachineState.running pullBody.start, pullInv gg bd 0 W (Symbol.mark :: trail)⟩
              ((N' + 1) + 1)
            = ⟨MachineState.halted HaltState.accept,
                { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + 0 + 2) Symbol.one ++ W),
                  head := Symbol.mark, right := trail }⟩
        rw [show bd + 0 + 2 = bd + 2 from by omega]
        rw [steps_add, loop_with_exit_runs_body_then_loops pullBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit pullBody Symbol.mark _ rfl
    | succ b ih =>
        obtain ⟨N', hcfg, hrun, hnoexit⟩ := pullBody_running_step gg bd b W (Symbol.mark :: trail)
        have hcount : N' + 1 ≤ 2 * gg + 9 :=
          run_count_le_runBounded pullBody
            (pullBody_runBounded_step gg bd b W (Symbol.mark :: trail) (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
        obtain ⟨M, hMle, hM⟩ := ih (bd + 1)
        have h_iter : steps (loop_with_exit pullBody Symbol.mark)
            ⟨MachineState.running pullBody.start, pullInv gg bd (b + 1) W (Symbol.mark :: trail)⟩ (N' + 1)
            = ⟨MachineState.running pullBody.start, pullInv gg (bd + 1) b W (Symbol.mark :: trail)⟩ := by
          rw [loop_with_exit_runs_body_then_loops pullBody Symbol.mark _ N'
                hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        refine ⟨(N' + 1) + M, ?_, ?_⟩
        · have hmul : (b + 1 + 1) * (2 * gg + 9) = (b + 1) * (2 * gg + 9) + (2 * gg + 9) :=
            Nat.add_one_mul (b + 1) (2 * gg + 9)
          rw [hmul]; omega
        · show steps (loop_with_exit pullBody Symbol.mark)
                ⟨MachineState.running pullBody.start, pullInv gg bd (b + 1) W (Symbol.mark :: trail)⟩
                ((N' + 1) + M)
              = ⟨MachineState.halted HaltState.accept,
                  { left := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bd + (b + 1) + 2) Symbol.one ++ W),
                    head := Symbol.mark, right := trail }⟩
          rw [steps_add, h_iter, show bd + (b + 1) + 2 = (bd + 1) + b + 2 from by omega]
          exact hM
  obtain ⟨M, hMle, hMcfg⟩ := hbound
  exact runBounded_of_run_halted pullLoop _ _ _ (pullLoop_run gg bd b W trail)
    (steps_accept_mono pullLoop _ hMle (congrArg Config.state hMcfg))

/-- **Pull body, seed step** (`built = 0`): the first transfer, where there is no built block
    yet so `walkLeftToNonblank` lands on the wall's head `ws` (`≠ blank`). Establishes the
    first built `one`. `⟨blank^(gg+1) ++ (ws::wtail), one, one^(bcont+1) ++ Lt⟩ →
    pullInv gg 0 bcont (ws::wtail) Lt`. -/
theorem pullBody_run_seed (gg bcont : Nat) (ws : Symbol) (wtail Lt : List Symbol)
    (hws : ws ≠ Symbol.blank) :
    RunTo pullBody
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ Lt }
      (pullInv gg 0 bcont (ws :: wtail) Lt) := by
  have s1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ Lt }
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.blank,
        right := List.replicate (bcont + 1) Symbol.one ++ Lt } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
          right := List.replicate (bcont + 1) Symbol.one ++ Lt })
    simpa [applyMove, Tape.write] using h
  have s2 : RunTo walkLeftToNonblank
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.blank,
        right := List.replicate (bcont + 1) Symbol.one ++ Lt }
      { left := wtail, head := ws,
        right := List.replicate (gg + 2) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
    have h := walkLeftToNonblank_run (List.replicate (bcont + 1) Symbol.one ++ Lt) (gg + 1) ws wtail hws
    rw [show List.replicate (gg + 1) Symbol.blank ++ [ws] ++ wtail
          = List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail) from by
          rw [List.append_assoc]; rfl] at h
    exact h
  have s3 : RunTo moveRightOnce
      { left := wtail, head := ws,
        right := List.replicate (gg + 2) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := ws :: wtail, head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
    have heq : Tape.moveRight
          { left := wtail, head := ws,
            right := List.replicate (gg + 2) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
        = { left := ws :: wtail, head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
      rw [show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := wtail, head := ws,
        right := List.replicate (gg + 2) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) })
    rw [heq] at h; exact h
  have s4 : RunTo (writeAndHalt Symbol.one Direction.stay)
      { left := ws :: wtail, head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := ws :: wtail, head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        { left := ws :: wtail, head := Symbol.blank,
          right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) })
    simpa [applyMove, Tape.write] using h
  have s5 : RunTo moveRightOnce
      { left := ws :: wtail, head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := Symbol.one :: (ws :: wtail), head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
    have heq : Tape.moveRight
          { left := ws :: wtail, head := Symbol.one,
            right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
        = { left := Symbol.one :: (ws :: wtail), head := Symbol.blank,
            right := List.replicate gg Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := ws :: wtail, head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) })
    rw [heq] at h; exact h
  have s6 : RunTo walkRightToNonblank
      { left := Symbol.one :: (ws :: wtail), head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      (pullInv gg 0 bcont (ws :: wtail) Lt) := by
    have h := walkRightToNonblank_run (Symbol.one :: (ws :: wtail)) gg Symbol.one
      (List.replicate bcont Symbol.one ++ Lt) (by decide)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.one] ++ (List.replicate bcont Symbol.one ++ Lt)
          = List.replicate gg Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) from by
          rw [List.append_assoc]; rfl] at h
    show RunTo walkRightToNonblank _
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.one :: (ws :: wtail)), head := Symbol.one,
        right := List.replicate bcont Symbol.one ++ Lt }
    exact h
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 s6))))

/-- `pullBody_run_seed` packaged as a `loop_with_exit` 4-tuple. -/
theorem pullBody_running_seed (gg bcont : Nat) (ws : Symbol) (wtail Lt : List Symbol)
    (hws : ws ≠ Symbol.blank) :
    ∃ N, steps pullBody ⟨MachineState.running pullBody.start,
          { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
            right := List.replicate (bcont + 1) Symbol.one ++ Lt }⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, pullInv gg 0 bcont (ws :: wtail) Lt⟩
    ∧ (∀ i ≤ N, ∃ q, (steps pullBody ⟨MachineState.running pullBody.start,
          { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
            right := List.replicate (bcont + 1) Symbol.one ++ Lt }⟩ i).state = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps pullBody ⟨MachineState.running pullBody.start,
          { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
            right := List.replicate (bcont + 1) Symbol.one ++ Lt }⟩ i).state
          = MachineState.running pullBody.start ∧
      (steps pullBody ⟨MachineState.running pullBody.start,
          { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
            right := List.replicate (bcont + 1) Symbol.one ++ Lt }⟩ i).tape.read = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := pullBody_run_seed gg bcont ws wtail Lt hws
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp [pullInv] at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => pullBody_noexit _ rfl i⟩

/-- **Pull body step bound (§4e/L1), seed case.** The first transfer (no built block yet;
    `walkLeftToNonblank` lands on the wall head `ws`) halt-accepts in `≤ 2·gg + 9` steps. Same
    gadget structure (and bound) as the continue case. Mirrors `pullBody_run_seed`. -/
theorem pullBody_runBounded_seed (gg bcont : Nat) (ws : Symbol) (wtail Lt : List Symbol)
    (hws : ws ≠ Symbol.blank) {B : Nat} (hB : 2 * gg + 9 ≤ B) :
    RunBounded pullBody
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ Lt }
      (pullInv gg 0 bcont (ws :: wtail) Lt) B := by
  have s1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ Lt }
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.blank,
        right := List.replicate (bcont + 1) Symbol.one ++ Lt } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have s2 : RunBounded walkLeftToNonblank
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.blank,
        right := List.replicate (bcont + 1) Symbol.one ++ Lt }
      { left := wtail, head := ws,
        right := List.replicate (gg + 2) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } (gg + 3) := by
    have h := walkLeftToNonblank_runBounded (List.replicate (bcont + 1) Symbol.one ++ Lt) (gg + 1) ws wtail hws
      (B := gg + 3) (by omega)
    rw [show List.replicate (gg + 1) Symbol.blank ++ [ws] ++ wtail
          = List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail) from by
          rw [List.append_assoc]; rfl] at h
    exact h
  have s3 : RunBounded moveRightOnce
      { left := wtail, head := ws,
        right := List.replicate (gg + 2) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := ws :: wtail, head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } 1 := by
    have heq : Tape.moveRight
          { left := wtail, head := ws,
            right := List.replicate (gg + 2) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
        = { left := ws :: wtail, head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
      rw [show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have s4 : RunBounded (writeAndHalt Symbol.one Direction.stay)
      { left := ws :: wtail, head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := ws :: wtail, head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.one Direction.stay _) (Nat.le_refl 1)
  have s5 : RunBounded moveRightOnce
      { left := ws :: wtail, head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      { left := Symbol.one :: (ws :: wtail), head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } 1 := by
    have heq : Tape.moveRight
          { left := ws :: wtail, head := Symbol.one,
            right := List.replicate (gg + 1) Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
        = { left := Symbol.one :: (ws :: wtail), head := Symbol.blank,
            right := List.replicate gg Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have s6 : RunBounded walkRightToNonblank
      { left := Symbol.one :: (ws :: wtail), head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) }
      (pullInv gg 0 bcont (ws :: wtail) Lt) (gg + 2) := by
    have h := walkRightToNonblank_runBounded (Symbol.one :: (ws :: wtail))
      (List.replicate bcont Symbol.one ++ Lt) gg Symbol.one (by decide) (B := gg + 2) (by omega)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.one] ++ (List.replicate bcont Symbol.one ++ Lt)
          = List.replicate gg Symbol.blank ++ (List.replicate (bcont + 1) Symbol.one ++ Lt) from by
          rw [List.append_assoc]; rfl] at h
    show RunBounded walkRightToNonblank _
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.one :: (ws :: wtail)), head := Symbol.one,
        right := List.replicate bcont Symbol.one ++ Lt } (gg + 2)
    exact h
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq walkLeftToNonblank (PNP.TM.seq moveRightOnce
      (PNP.TM.seq (writeAndHalt Symbol.one Direction.stay) (PNP.TM.seq moveRightOnce walkRightToNonblank))))
    _ _ _ 1 ((gg + 3) + (1 + (1 + (1 + (gg + 2))))) s1
    (seq_runBounded_compose walkLeftToNonblank _ _ _ _ (gg + 3) (1 + (1 + (1 + (gg + 2)))) s2
      (seq_runBounded_compose moveRightOnce _ _ _ _ 1 (1 + (1 + (gg + 2))) s3
        (seq_runBounded_compose (writeAndHalt Symbol.one Direction.stay) _ _ _ _ 1 (1 + (gg + 2)) s4
          (seq_runBounded_compose moveRightOnce walkRightToNonblank _ _ _ 1 (gg + 2) s5 s6))))
  exact runBounded_mono (by omega) hc

/-- **The full pull** (from `built = 0`): seed the first `one`, then run the loop. From
    `⟨blank^(gg+1) ++ (ws::wtail), one, one^(bcont+1) ++ (mark::trail)⟩` (no built block, `ws`
    the wall head) to `⟨blank^(gg+1) ++ (one^(bcont+2) ++ (ws::wtail)), mark, trail⟩`. -/
theorem pullLoop_run_from0 (gg bcont : Nat) (ws : Symbol) (wtail trail : List Symbol)
    (hws : ws ≠ Symbol.blank) :
    RunTo pullLoop
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: trail) }
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (ws :: wtail)),
        head := Symbol.mark, right := trail } := by
  obtain ⟨N', hcfg, hrun, hnoexit⟩ := pullBody_running_seed gg bcont ws wtail (Symbol.mark :: trail) hws
  obtain ⟨M, hMhalt, hMrun⟩ := pullLoop_run gg 0 bcont (ws :: wtail) trail
  have h_iter : steps (loop_with_exit pullBody Symbol.mark)
      ⟨MachineState.running pullBody.start,
        { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
          right := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: trail) }⟩ (N' + 1)
      = ⟨MachineState.running pullBody.start, pullInv gg 0 bcont (ws :: wtail) (Symbol.mark :: trail)⟩ := by
    rw [loop_with_exit_runs_body_then_loops pullBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
  refine ⟨(N' + 1) + M, ?_, ?_⟩
  · show steps (loop_with_exit pullBody Symbol.mark)
          ⟨MachineState.running pullBody.start,
            { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
              right := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: trail) }⟩
          ((N' + 1) + M) = _
    rw [steps_add, h_iter, show bcont + 2 = 0 + bcont + 2 from by omega]
    exact hMhalt
  · intro i hi
    rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
    · exact loop_with_exit_running_single pullBody Symbol.mark _ N'
        hrun hnoexit (congrArg Config.state hcfg) i (by omega)
    · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
      show ∃ q, (steps (loop_with_exit pullBody Symbol.mark)
          ⟨MachineState.running pullBody.start,
            { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
              right := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: trail) }⟩
          ((N' + 1) + i')).state = MachineState.running q
      rw [steps_add, h_iter]
      exact hMrun i' (by omega)

/-- **`pullLoop_run_from0` step bound (§4e/L1).** The full pull (seed + loop) halt-accepts in
    `≤ (bcont+2)·(2·gg + 9) + 1` steps: the seed body (`≤ 2·gg + 9`) composed onto `pullLoop`
    over `bcont+1` source `one`s (`≤ (bcont+1)·(2·gg + 9) + 1`). Mirrors `pullLoop_run_from0`. -/
theorem pullLoop_runBounded_from0 (gg bcont : Nat) (ws : Symbol) (wtail trail : List Symbol)
    (hws : ws ≠ Symbol.blank) :
    RunBounded pullLoop
      { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: trail) }
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (ws :: wtail)),
        head := Symbol.mark, right := trail }
      ((bcont + 2) * (2 * gg + 9) + 1) := by
  have hbound : ∃ M, M ≤ (bcont + 2) * (2 * gg + 9) + 1 ∧
      steps pullLoop ⟨MachineState.running pullBody.start,
        { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
          right := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: trail) }⟩ M
      = ⟨MachineState.halted HaltState.accept,
          { left := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ (ws :: wtail)),
            head := Symbol.mark, right := trail }⟩ := by
    obtain ⟨N', hcfg, hrun, hnoexit⟩ := pullBody_running_seed gg bcont ws wtail (Symbol.mark :: trail) hws
    have hcount : N' + 1 ≤ 2 * gg + 9 :=
      run_count_le_runBounded pullBody
        (pullBody_runBounded_seed gg bcont ws wtail (Symbol.mark :: trail) hws (Nat.le_refl _))
        (congrArg Config.state hcfg) (fun i hi => hrun i (Nat.lt_succ_iff.mp hi))
    obtain ⟨M, hMle, hMhalt, _⟩ := pullLoop_runBounded gg 0 bcont (ws :: wtail) trail
    have h_iter : steps (loop_with_exit pullBody Symbol.mark)
        ⟨MachineState.running pullBody.start,
          { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
            right := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: trail) }⟩ (N' + 1)
        = ⟨MachineState.running pullBody.start, pullInv gg 0 bcont (ws :: wtail) (Symbol.mark :: trail)⟩ := by
      rw [loop_with_exit_runs_body_then_loops pullBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
    refine ⟨(N' + 1) + M, ?_, ?_⟩
    · have hmul : (bcont + 2) * (2 * gg + 9) = (bcont + 1) * (2 * gg + 9) + (2 * gg + 9) :=
        Nat.add_one_mul (bcont + 1) (2 * gg + 9)
      rw [hmul]; omega
    · show steps (loop_with_exit pullBody Symbol.mark)
            ⟨MachineState.running pullBody.start,
              { left := List.replicate (gg + 1) Symbol.blank ++ (ws :: wtail), head := Symbol.one,
                right := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: trail) }⟩
            ((N' + 1) + M)
          = ⟨MachineState.halted HaltState.accept,
              { left := List.replicate (gg + 1) Symbol.blank ++
                  (List.replicate (bcont + 2) Symbol.one ++ (ws :: wtail)),
                head := Symbol.mark, right := trail }⟩
      rw [steps_add, h_iter, show bcont + 2 = 0 + bcont + 2 from by omega]
      exact hMhalt
  obtain ⟨M, hMle, hMcfg⟩ := hbound
  exact runBounded_of_run_halted pullLoop _ _ _ (pullLoop_run_from0 gg bcont ws wtail trail hws)
    (steps_accept_mono pullLoop _ hMle (congrArg Config.state hMcfg))

/-- **Blank-budget guess inverse.** From a `blank`-headed budget tape the guess
    can only halt-accept immediately, so any accepting run leaves the tape
    unchanged (`cert = []`). -/
theorem reachIn_ntmGuessBounded_blank_halt_inv (L : List Symbol) (tf : Tape) (k : Nat)
    (h : NTM.reachIn ntmGuessBounded
      { state := MachineState.running 0, tape := { left := L, head := Symbol.blank, right := [] } }
      { state := MachineState.halted HaltState.accept, tape := tf } k) :
    tf = { left := L, head := Symbol.blank, right := [] } := by
  have cls : ∀ (kk : Nat) (c : Config 1),
      NTM.reachIn ntmGuessBounded
        { state := MachineState.running 0, tape := { left := L, head := Symbol.blank, right := [] } } c kk →
      c = { state := MachineState.running 0, tape := { left := L, head := Symbol.blank, right := [] } } ∨
      c = { state := MachineState.halted HaltState.accept, tape := { left := L, head := Symbol.blank, right := [] } } := by
    intro kk
    induction kk with
    | zero => intro c hr; simp only [NTM.reachIn] at hr; exact Or.inl hr
    | succ k ih =>
        intro c hr
        obtain ⟨c'', hrk, hstep⟩ := hr
        rcases ih c'' hrk with h0 | h1
        · subst h0
          rcases stepRel_ntmGuessBounded_inv hstep with ⟨hmark, _⟩ | hhalt
          · simp at hmark
          · exact Or.inr (hhalt.trans rfl)
        · subst h1
          exact Or.inr (stepRel_halted ntmGuessBounded ⟨HaltState.accept, rfl⟩ hstep)
  rcases cls k _ h with h0 | h1
  · simp at h0
  · exact congrArg Config.tape h1

/-- **`B = 0` correctness.** With the measure machine laying the `blank`-headed
    budget, the NTM accepts iff `tm` accepts `input` (i.e. the empty certificate). -/
theorem boundedGuessCheck_accepts_iff_zero {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input : BitString) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : TapeEquiv tf (budgetTapeFor 0 input)) :
    nAccepts (boundedGuessCheck Mb tm) input ↔ accepts tm (input ++ []) := by
  have hmarkfree : ∀ s ∈ (input ++ ([] : BitString)).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨b, _, rfl⟩ := hs; cases b <;> decide
  obtain ⟨tout, hRunClean, hTE⟩ :=
    cleanupReposition_run ((input ++ []).map bitToSymbol) 0 hmarkfree
  have hTapeEq : TapeEquiv tout (initTape (input ++ [])) := by
    rw [← symInitTape_map (input ++ [])]; exact hTE
  -- the cleanup input tape = the blank budget tape (content = input ++ [], r = 0)
  have hpgt : (budgetTapeFor 0 input)
      = { left := ((input ++ []).map bitToSymbol).reverse ++ [Symbol.mark],
          head := Symbol.blank, right := List.replicate 0 Symbol.mark } := by
    simp [budgetTapeFor]
  constructor
  · -- →
    intro h
    obtain ⟨t1, ⟨k₁, hM1⟩, hRest1acc⟩ :=
      nseq_reachAccept_imp (TM.toNTM Mb)
        (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
        (NTM.initConfig (TM.toNTM Mb) input) ⟨_, rfl⟩ h
    have ht1 : t1 = tf :=
      RunTo_halt_tape_unique hMb ((reachIn_toNTM Mb _ _ k₁).mp hM1).symm
    subst ht1
    replace hRest1acc := (nReachAccept_TapeEquiv _ _ hTEb).mp hRest1acc
    obtain ⟨t2, ⟨kg, hGuess⟩, hRest2acc⟩ :=
      nseq_reachAccept_imp ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
        { state := MachineState.running 0, tape := budgetTapeFor 0 input } ⟨_, rfl⟩ hRest1acc
    have ht2 : t2 = budgetTapeFor 0 input := by
      have := reachIn_ntmGuessBounded_blank_halt_inv
        ((input.map bitToSymbol).reverse ++ [Symbol.mark]) t2 kg (by
          simpa [budgetTapeFor] using hGuess)
      simpa [budgetTapeFor] using this
    subst ht2
    obtain ⟨t3, ⟨kc, hClean⟩, hVerifyAcc⟩ :=
      nseq_reachAccept_imp (TM.toNTM cleanupReposition) (TM.toNTM tm)
        { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 input }
        ⟨_, rfl⟩ hRest2acc
    have ht3 : t3 = tout := by
      apply RunTo_halt_tape_unique hRunClean
      rw [hpgt] at hClean
      exact ((reachIn_toNTM cleanupReposition _ _ kc).mp hClean).symm
    subst ht3
    exact (reachAccept_toNTM_TapeEquiv tm hTapeEq).mp hVerifyAcc
  · -- ←
    intro hacc
    have hGuess : ∃ k, NTM.reachIn ntmGuessBounded
        { state := MachineState.running 0, tape := budgetTapeFor 0 input }
        { state := MachineState.halted HaltState.accept, tape := budgetTapeFor 0 input } k := by
      refine ⟨1, ?_⟩
      have := (reachIn_one ntmGuessBounded _ _).mpr
        (stepRel_ntmGuessBounded_halt (budgetTapeFor 0 input))
      simpa [budgetTapeFor, Tape.write] using this
    have hClean : ∃ k, NTM.reachIn (TM.toNTM cleanupReposition)
        { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 input }
        { state := MachineState.halted HaltState.accept, tape := tout } k := by
      obtain ⟨Nc, hNc, _⟩ := hRunClean
      refine ⟨Nc, (reachIn_toNTM cleanupReposition _ _ Nc).mpr ?_⟩
      rw [hpgt]; exact hNc.symm
    have hVerify : ∃ k cf, NTM.reachIn (TM.toNTM tm)
        { state := MachineState.running tm.start, tape := tout } cf k ∧
        cf.state = MachineState.halted HaltState.accept :=
      (reachAccept_toNTM_TapeEquiv tm hTapeEq).mpr hacc
    obtain ⟨Nm, hNm, _⟩ := hMb
    have hMeasure : ∃ k, NTM.reachIn (TM.toNTM Mb) (NTM.initConfig (TM.toNTM Mb) input)
        { state := MachineState.halted HaltState.accept, tape := tf } k :=
      ⟨Nm, (reachIn_toNTM Mb _ _ Nm).mpr (by exact hNm.symm)⟩
    have hRest2 := nseq_reachAccept_of (TM.toNTM cleanupReposition) (TM.toNTM tm)
      { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 input }
      tout ⟨_, rfl⟩ hClean hVerify
    have hRest1 := nseq_reachAccept_of ntmGuessBounded
      (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
      { state := MachineState.running 0, tape := budgetTapeFor 0 input }
      (budgetTapeFor 0 input) ⟨_, rfl⟩ hGuess hRest2
    replace hRest1 := (nReachAccept_TapeEquiv _ _ hTEb).mpr hRest1
    exact nseq_reachAccept_of (TM.toNTM Mb)
      (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
      (NTM.initConfig (TM.toNTM Mb) input) tf
      ⟨_, rfl⟩ hMeasure hRest1

/-- **Exact-budget correctness.** With the measure machine laying the budget for
    bound `B`, the NTM accepts iff some certificate of length `≤ B` makes `tm`
    accept `input ++ cert`. Combines the `B ≥ 1` iff (via `m = B − 1`) and the
    `B = 0` corner. -/
theorem boundedGuessCheck_accepts_iff_exact {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input : BitString) (B : Nat) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : TapeEquiv tf (budgetTapeFor B input)) :
    nAccepts (boundedGuessCheck Mb tm) input ↔
      ∃ cert : BitString, cert.length ≤ B ∧ accepts tm (input ++ cert) := by
  cases B with
  | zero =>
      rw [boundedGuessCheck_accepts_iff_zero Mb tm input tf hMb hTEb]
      constructor
      · intro hacc; exact ⟨[], Nat.le_refl 0, hacc⟩
      · rintro ⟨cert, hlen, hacc⟩
        obtain rfl : cert = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
        exact hacc
  | succ m =>
      rw [boundedGuessCheck_accepts_iff Mb tm input m tf hMb
        (by simpa [budgetTapeFor] using hTEb)]

-- ============================================================================
-- §11.6 (postlude assembly): the loop-free glue (plan 34 §4a–4d)
-- ============================================================================

/-- **General `walkLeftToBlank` run-form (4a).** Walk left over a non-blank PREFIX
    `pre` (head `h` also non-blank) to the first interior `blank`: from
    `⟨pre ++ blank :: rest, h, R⟩` reach `⟨rest, blank, pre.reverse ++ h :: R⟩`.
    Mirror of `walkRightToNonblank_run`, via `run_of_parts` over the existing
    `walkLeftToBlank_interior_*` pieces. -/
theorem walkLeftToBlank_interior_run (pre rest R : List Symbol) (h : Symbol)
    (h_h : h ≠ Symbol.blank) (h_pre : ∀ s ∈ pre, s ≠ Symbol.blank) :
    RunTo walkLeftToBlank ⟨pre ++ Symbol.blank :: rest, h, R⟩
      ⟨rest, Symbol.blank, pre.reverse ++ h :: R⟩ :=
  run_of_parts walkLeftToBlank
    ⟨MachineState.running ⟨0, by omega⟩, ⟨pre ++ Symbol.blank :: rest, h, R⟩⟩
    (pre.length + 2) ⟨rest, Symbol.blank, pre.reverse ++ h :: R⟩
    (walkLeftToBlank_interior_acceptsAt pre rest h_h h_pre)
    (walkLeftToBlank_interior_tape_at pre rest h_h h_pre)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkLeftToBlank_interior_running_at i R pre rest h h_h h_pre (by omega)⟩)

/-- **General `walkRightToBlank` interior run-form.** Walk right over a non-blank
    PREFIX `pre` (head `h` also non-blank) to the first interior `blank`: from
    `⟨L, h, pre ++ blank :: rest⟩` reach `⟨pre.reverse ++ h :: L, blank, rest⟩`. -/
theorem walkRightToBlank_interior_run (L pre rest : List Symbol) (h : Symbol)
    (h_h : h ≠ Symbol.blank) (h_pre : ∀ s ∈ pre, s ≠ Symbol.blank) :
    RunTo walkRightToBlank ⟨L, h, pre ++ Symbol.blank :: rest⟩
      ⟨pre.reverse ++ h :: L, Symbol.blank, rest⟩ :=
  run_of_parts walkRightToBlank
    ⟨MachineState.running ⟨0, by omega⟩, ⟨L, h, pre ++ Symbol.blank :: rest⟩⟩
    (pre.length + 2) ⟨pre.reverse ++ h :: L, Symbol.blank, rest⟩
    (walkRightToBlank_interior_acceptsAt pre L h rest h_h h_pre)
    (walkRightToBlank_interior_tape_at pre L h rest h_h h_pre)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkRightToBlank_interior_running_at i L pre h rest h_h h_pre (by omega)⟩)

-- §4b: setup — `blankScrap` output → `pullLoop_run_from0` input, then pull.
-- The acc `one`-block (`one^(bcont+2)`) is slid left across the `blank^(gg+2)` gap
-- to abut the wall (`mark_sep :: wall`); a fresh separator `mark` and a sentinel
-- `mark` are written so `pullLoop_run_from0` applies directly.

/-- The setup composite (7 gadgets) of plan-34 §4b. -/
def setupPull :=
  PNP.TM.seq moveRightOnce
    (PNP.TM.seq (writeAndHalt Symbol.mark Direction.stay)
      (PNP.TM.seq moveRightOnce
        (PNP.TM.seq walkRightToNonblank
          (PNP.TM.seq walkRightToBlank
            (PNP.TM.seq (writeAndHalt Symbol.mark Direction.stay)
              (PNP.TM.seq walkLeftToBlank moveRightOnce))))))

/-- **Setup run (§4b).** From `blankScrap`'s output shape
    `⟨wall, bit, blank^(gg+2) ++ (one^(bcont+2) ++ blank^(m+4))⟩` (head on the rightmost
    input bit, gap, accumulator `one^(bcont+2)`, trailing junk), reach
    `pullLoop_run_from0`'s input
    `⟨blank^(gg+1) ++ (mark :: bit :: wall), one, one^(bcont+1) ++ (mark :: blank^(m+3))⟩`. -/
theorem setupPull_run (gg bcont m : Nat) (bit : Symbol) (wall : List Symbol)
    (hbit : bit ≠ Symbol.blank) :
    RunTo setupPull
      { left := wall, head := bit,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++
          (Symbol.mark :: List.replicate (m + 3) Symbol.blank) } := by
  -- A: moveRight onto the gap.
  have sA : RunTo moveRightOnce
      { left := wall, head := bit,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := bit :: wall, head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } := by
    have heq : Tape.moveRight
          { left := wall, head := bit,
            right := List.replicate (gg + 2) Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
        = { left := bit :: wall, head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } := by
      rw [show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := wall, head := bit,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) })
    rw [heq] at h; exact h
  -- B: write the separator mark.
  have sB : RunTo (writeAndHalt Symbol.mark Direction.stay)
      { left := bit :: wall, head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        { left := bit :: wall, head := Symbol.blank,
          right := List.replicate (gg + 1) Symbol.blank ++
            (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) })
    simpa [applyMove, Tape.write] using h
  -- C: moveRight onto the gap (past the separator mark).
  have sC : RunTo moveRightOnce
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := Symbol.mark :: bit :: wall, head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } := by
    have heq : Tape.moveRight
          { left := bit :: wall, head := Symbol.mark,
            right := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
        = { left := Symbol.mark :: bit :: wall, head := Symbol.blank,
            right := List.replicate gg Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) })
    rw [heq] at h; exact h
  -- D: walk right over the remaining gap to the accumulator's leftmost `one`.
  have sD : RunTo walkRightToNonblank
      { left := Symbol.mark :: bit :: wall, head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank } := by
    have h := walkRightToNonblank_run (Symbol.mark :: bit :: wall) gg Symbol.one
      (List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank) (by decide)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.one] ++
            (List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank)
          = List.replicate gg Symbol.blank ++
            (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) from by
          rw [List.append_assoc,
              show [Symbol.one] ++ (List.replicate (bcont + 1) Symbol.one ++
                  List.replicate (m + 4) Symbol.blank)
                = List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank from by
                rw [show List.replicate (bcont + 2) Symbol.one
                      = Symbol.one :: List.replicate (bcont + 1) Symbol.one from rfl]; rfl]] at h
    exact h
  -- E: walk right over the accumulator `one`-block to the trailing blank.
  have sE : RunTo walkRightToBlank
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank }
      { left := List.replicate (bcont + 2) Symbol.one ++
          (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank } := by
    have h := walkRightToBlank_interior_run
      (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall))
      (List.replicate (bcont + 1) Symbol.one) (List.replicate (m + 3) Symbol.blank)
      Symbol.one (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [show List.replicate (bcont + 1) Symbol.one ++ Symbol.blank :: List.replicate (m + 3) Symbol.blank
          = List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank from by
          rw [show Symbol.blank :: List.replicate (m + 3) Symbol.blank
                = List.replicate (m + 4) Symbol.blank from rfl]] at h
    rw [List.reverse_replicate,
        show List.replicate (bcont + 1) Symbol.one ++ Symbol.one ::
              (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall))
            = List.replicate (bcont + 2) Symbol.one ++
              (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)) from by
          rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']] at h
    exact h
  -- F: write the sentinel mark at the trailing blank.
  have sF : RunTo (writeAndHalt Symbol.mark Direction.stay)
      { left := List.replicate (bcont + 2) Symbol.one ++
          (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank }
      { left := List.replicate (bcont + 2) Symbol.one ++
          (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.mark, right := List.replicate (m + 3) Symbol.blank } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        { left := List.replicate (bcont + 2) Symbol.one ++
            (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)),
          head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank })
    simpa [applyMove, Tape.write] using h
  -- G: walk left over the acc back to the gap.
  have sG : RunTo walkLeftToBlank
      { left := List.replicate (bcont + 2) Symbol.one ++
          (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.mark, right := List.replicate (m + 3) Symbol.blank }
      { left := List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (bcont + 2) Symbol.one ++
          (Symbol.mark :: List.replicate (m + 3) Symbol.blank) } := by
    have h := walkLeftToBlank_interior_run (List.replicate (bcont + 2) Symbol.one)
      (List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall))
      (List.replicate (m + 3) Symbol.blank) Symbol.mark (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [show List.replicate (bcont + 2) Symbol.one ++ Symbol.blank ::
              (List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall))
            = List.replicate (bcont + 2) Symbol.one ++
              (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)) from by
          rw [show Symbol.blank :: (List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall))
                = List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall) from rfl]] at h
    rw [List.reverse_replicate] at h
    exact h
  -- H: moveRight onto the accumulator's leftmost `one`.
  have sH : RunTo moveRightOnce
      { left := List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (bcont + 2) Symbol.one ++
          (Symbol.mark :: List.replicate (m + 3) Symbol.blank) }
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++
          (Symbol.mark :: List.replicate (m + 3) Symbol.blank) } := by
    have heq : Tape.moveRight
          { left := List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall),
            head := Symbol.blank,
            right := List.replicate (bcont + 2) Symbol.one ++
              (Symbol.mark :: List.replicate (m + 3) Symbol.blank) }
        = { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
            head := Symbol.one,
            right := List.replicate (bcont + 1) Symbol.one ++
              (Symbol.mark :: List.replicate (m + 3) Symbol.blank) } := by
      rw [show List.replicate (bcont + 2) Symbol.one
            = Symbol.one :: List.replicate (bcont + 1) Symbol.one from rfl, List.cons_append,
          show List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)
            = Symbol.blank :: (List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall)) from rfl]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (bcont + 2) Symbol.one ++
          (Symbol.mark :: List.replicate (m + 3) Symbol.blank) })
    rw [heq] at h; exact h
  exact RunTo.seq sA (RunTo.seq sB (RunTo.seq sC (RunTo.seq sD
    (RunTo.seq sE (RunTo.seq sF (RunTo.seq sG sH))))))

/-- **`setupPull` step bound (§4e/L1).** The 8-gadget setup (slide the acc into `pullLoop`'s
    input shape) halt-accepts in `≤ gg + 2·bcont + 14` steps. Mirrors `setupPull_run`. -/
theorem setupPull_runBounded (gg bcont m : Nat) (bit : Symbol) (wall : List Symbol)
    (hbit : bit ≠ Symbol.blank) {B : Nat} (hB : gg + 2 * bcont + 14 ≤ B) :
    RunBounded setupPull
      { left := wall, head := bit,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++
          (Symbol.mark :: List.replicate (m + 3) Symbol.blank) } B := by
  have sA : RunBounded moveRightOnce
      { left := wall, head := bit,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := bit :: wall, head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } 1 := by
    have heq : Tape.moveRight
          { left := wall, head := bit,
            right := List.replicate (gg + 2) Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
        = { left := bit :: wall, head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } := by
      rw [show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have sB : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      { left := bit :: wall, head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.mark Direction.stay _) (Nat.le_refl 1)
  have sC : RunBounded moveRightOnce
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := Symbol.mark :: bit :: wall, head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } 1 := by
    have heq : Tape.moveRight
          { left := bit :: wall, head := Symbol.mark,
            right := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
        = { left := Symbol.mark :: bit :: wall, head := Symbol.blank,
            right := List.replicate gg Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have sD : RunBounded walkRightToNonblank
      { left := Symbol.mark :: bit :: wall, head := Symbol.blank,
        right := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank } (gg + 2) := by
    have h := walkRightToNonblank_runBounded (Symbol.mark :: bit :: wall)
      (List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank) gg Symbol.one
      (by decide) (B := gg + 2) (by omega)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.one] ++
            (List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank)
          = List.replicate gg Symbol.blank ++
            (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) from by
          rw [List.append_assoc,
              show [Symbol.one] ++ (List.replicate (bcont + 1) Symbol.one ++
                  List.replicate (m + 4) Symbol.blank)
                = List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank from by
                rw [show List.replicate (bcont + 2) Symbol.one
                      = Symbol.one :: List.replicate (bcont + 1) Symbol.one from rfl]; rfl]] at h
    exact h
  have sE : RunBounded walkRightToBlank
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank }
      { left := List.replicate (bcont + 2) Symbol.one ++
          (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank } (bcont + 3) := by
    have h := walkRightToBlank_interior_runBounded
      (List.replicate (bcont + 1) Symbol.one)
      (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall))
      (List.replicate (m + 3) Symbol.blank)
      Symbol.one (by decide) (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
      (B := bcont + 3) (by simp)
    rw [show List.replicate (bcont + 1) Symbol.one ++ Symbol.blank :: List.replicate (m + 3) Symbol.blank
          = List.replicate (bcont + 1) Symbol.one ++ List.replicate (m + 4) Symbol.blank from by
          rw [show Symbol.blank :: List.replicate (m + 3) Symbol.blank
                = List.replicate (m + 4) Symbol.blank from rfl]] at h
    rw [List.reverse_replicate,
        show List.replicate (bcont + 1) Symbol.one ++ Symbol.one ::
              (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall))
            = List.replicate (bcont + 2) Symbol.one ++
              (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)) from by
          rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']] at h
    exact h
  have sF : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      { left := List.replicate (bcont + 2) Symbol.one ++
          (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank }
      { left := List.replicate (bcont + 2) Symbol.one ++
          (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.mark, right := List.replicate (m + 3) Symbol.blank } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.mark Direction.stay _) (Nat.le_refl 1)
  have sG : RunBounded walkLeftToBlank
      { left := List.replicate (bcont + 2) Symbol.one ++
          (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.mark, right := List.replicate (m + 3) Symbol.blank }
      { left := List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (bcont + 2) Symbol.one ++
          (Symbol.mark :: List.replicate (m + 3) Symbol.blank) } (bcont + 4) := by
    have h := walkLeftToBlank_interior_runBounded (List.replicate (bcont + 2) Symbol.one)
      (List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall))
      (List.replicate (m + 3) Symbol.blank) Symbol.mark (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide) (B := bcont + 4) (by simp)
    rw [show List.replicate (bcont + 2) Symbol.one ++ Symbol.blank ::
              (List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall))
            = List.replicate (bcont + 2) Symbol.one ++
              (List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)) from by
          rw [show Symbol.blank :: (List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall))
                = List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall) from rfl]] at h
    rw [List.reverse_replicate] at h
    exact h
  have sH : RunBounded moveRightOnce
      { left := List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (bcont + 2) Symbol.one ++
          (Symbol.mark :: List.replicate (m + 3) Symbol.blank) }
      { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (bcont + 1) Symbol.one ++
          (Symbol.mark :: List.replicate (m + 3) Symbol.blank) } 1 := by
    have heq : Tape.moveRight
          { left := List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall),
            head := Symbol.blank,
            right := List.replicate (bcont + 2) Symbol.one ++
              (Symbol.mark :: List.replicate (m + 3) Symbol.blank) }
        = { left := List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall),
            head := Symbol.one,
            right := List.replicate (bcont + 1) Symbol.one ++
              (Symbol.mark :: List.replicate (m + 3) Symbol.blank) } := by
      rw [show List.replicate (bcont + 2) Symbol.one
            = Symbol.one :: List.replicate (bcont + 1) Symbol.one from rfl, List.cons_append,
          show List.replicate (gg + 1) Symbol.blank ++ (Symbol.mark :: bit :: wall)
            = Symbol.blank :: (List.replicate gg Symbol.blank ++ (Symbol.mark :: bit :: wall)) from rfl]
      simp [Tape.moveRight]
    exact runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have hc := seq_runBounded_compose moveRightOnce _ _ _ _ _ _ sA
    (seq_runBounded_compose (writeAndHalt Symbol.mark Direction.stay) _ _ _ _ _ _ sB
      (seq_runBounded_compose moveRightOnce _ _ _ _ _ _ sC
        (seq_runBounded_compose walkRightToNonblank _ _ _ _ _ _ sD
          (seq_runBounded_compose walkRightToBlank _ _ _ _ _ _ sE
            (seq_runBounded_compose (writeAndHalt Symbol.mark Direction.stay) _ _ _ _ _ _ sF
              (seq_runBounded_compose walkLeftToBlank moveRightOnce _ _ _ _ _ sG sH))))))
  exact runBounded_mono (by omega) hc

-- §4c: post-pull — from `pullLoop_run_from0`'s output (acc abutting the wall, head
-- on the sentinel `mark`, a `blank^(gg+1)` gap to its left), erase the sentinel,
-- step left onto the acc, drop one `one` into the abutting separator, then
-- `flipOnesToMarkLeft` relabels the remaining `one^(B-1)` to budget `mark`s.

/-- The post-pull composite (6 gadgets) of plan-34 §4c. -/
def postPull :=
  PNP.TM.seq (writeAndHalt Symbol.blank Direction.stay)
    (PNP.TM.seq moveLeftOnce
      (PNP.TM.seq walkLeftToNonblank
        (PNP.TM.seq (writeAndHalt Symbol.blank Direction.stay)
          (PNP.TM.seq moveLeftOnce flipOnesToMarkLeft))))

/-- **Post-pull run (§4c).** From `pullLoop_run_from0`'s output
    `⟨blank^(gg+1) ++ (one^(bcont+2) ++ (mark :: bit :: wall)), mark, blank^(m+3)⟩`
    reach the pre-budget layout
    `⟨bit :: wall, mark, mark^(bcont+1) ++ (blank^(gg+2) ++ blank^(m+4))⟩`
    (the separator `mark` is the head budget cell; `mark^(bcont+1)` are the `B-1`
    further budget cells; the remainder is trailing blanks). -/
theorem postPull_run (gg bcont m : Nat) (bit : Symbol) (wall : List Symbol) :
    RunTo postPull
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.mark, right := List.replicate (m + 3) Symbol.blank }
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } := by
  -- p1: erase the sentinel mark.
  have p1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.mark, right := List.replicate (m + 3) Symbol.blank }
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := List.replicate (gg + 1) Symbol.blank ++
            (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
          head := Symbol.mark, right := List.replicate (m + 3) Symbol.blank })
    simpa [applyMove, Tape.write] using h
  -- p2: step left onto the gap.
  have p2 : RunTo moveLeftOnce
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank }
      { left := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 4) Symbol.blank } := by
    have heq : Tape.moveLeft
          { left := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
            head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank }
        = { left := List.replicate gg Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
            head := Symbol.blank, right := List.replicate (m + 4) Symbol.blank } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append,
          show List.replicate (m + 4) Symbol.blank
            = Symbol.blank :: List.replicate (m + 3) Symbol.blank from rfl]
      simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank })
    rw [heq] at h; exact h
  -- p3: walk left over the gap onto the accumulator's rightmost `one`.
  have p3 : RunTo walkLeftToNonblank
      { left := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 4) Symbol.blank }
      { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank } := by
    have h := walkLeftToNonblank_run (List.replicate (m + 4) Symbol.blank) gg Symbol.one
      (List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall)) (by decide)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.one] ++
            (List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall))
          = List.replicate gg Symbol.blank ++
            (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)) from by
          rw [List.append_assoc,
              show [Symbol.one] ++ (List.replicate (bcont + 1) Symbol.one ++
                  (Symbol.mark :: bit :: wall))
                = List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall) from by
                rw [show List.replicate (bcont + 2) Symbol.one
                      = Symbol.one :: List.replicate (bcont + 1) Symbol.one from rfl]; rfl]] at h
    exact h
  -- p4: blank the accumulator's rightmost `one`.
  have p4 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank }
      { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
          head := Symbol.one,
          right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank })
    simpa [applyMove, Tape.write] using h
  -- p5: step left onto the new rightmost `one`.
  have p5 : RunTo moveLeftOnce
      { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank }
      { left := List.replicate bcont Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank } := by
    have heq : Tape.moveLeft
          { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
            head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank }
        = { left := List.replicate bcont Symbol.one ++ (Symbol.mark :: bit :: wall),
            head := Symbol.one,
            right := List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank } := by
      rw [show List.replicate (bcont + 1) Symbol.one
            = Symbol.one :: List.replicate bcont Symbol.one from rfl, List.cons_append,
          show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank })
    rw [heq] at h; exact h
  -- p6: relabel the remaining `one^(bcont+1)` to budget marks (head lands on the separator).
  have p6 := flipOnesToMarkLeft_run bcont Symbol.mark (bit :: wall)
    (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) (by decide)
  exact RunTo.seq p1 (RunTo.seq p2 (RunTo.seq p3 (RunTo.seq p4 (RunTo.seq p5 p6))))

/-- **`postPull` step bound (§4e/L1).** The 6-gadget post-pull (erase sentinel, drop one acc
    `one`, relabel the rest to budget `mark`s) halt-accepts in `≤ gg + bcont + 8` steps. Mirrors
    `postPull_run`. -/
theorem postPull_runBounded (gg bcont m : Nat) (bit : Symbol) (wall : List Symbol) {B : Nat}
    (hB : gg + bcont + 8 ≤ B) :
    RunBounded postPull
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.mark, right := List.replicate (m + 3) Symbol.blank }
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } B := by
  have p1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.mark, right := List.replicate (m + 3) Symbol.blank }
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have p2 : RunBounded moveLeftOnce
      { left := List.replicate (gg + 1) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank }
      { left := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 4) Symbol.blank } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate (gg + 1) Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
            head := Symbol.blank, right := List.replicate (m + 3) Symbol.blank }
        = { left := List.replicate gg Symbol.blank ++
              (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
            head := Symbol.blank, right := List.replicate (m + 4) Symbol.blank } := by
      rw [show List.replicate (gg + 1) Symbol.blank
            = Symbol.blank :: List.replicate gg Symbol.blank from rfl, List.cons_append,
          show List.replicate (m + 4) Symbol.blank
            = Symbol.blank :: List.replicate (m + 3) Symbol.blank from rfl]
      simp [Tape.moveLeft]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have p3 : RunBounded walkLeftToNonblank
      { left := List.replicate gg Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)),
        head := Symbol.blank, right := List.replicate (m + 4) Symbol.blank }
      { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank } (gg + 2) := by
    have h := walkLeftToNonblank_runBounded (List.replicate (m + 4) Symbol.blank) gg Symbol.one
      (List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall)) (by decide)
      (B := gg + 2) (by omega)
    rw [show List.replicate gg Symbol.blank ++ [Symbol.one] ++
            (List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall))
          = List.replicate gg Symbol.blank ++
            (List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall)) from by
          rw [List.append_assoc,
              show [Symbol.one] ++ (List.replicate (bcont + 1) Symbol.one ++
                  (Symbol.mark :: bit :: wall))
                = List.replicate (bcont + 2) Symbol.one ++ (Symbol.mark :: bit :: wall) from by
                rw [show List.replicate (bcont + 2) Symbol.one
                      = Symbol.one :: List.replicate (bcont + 1) Symbol.one from rfl]; rfl]] at h
    exact h
  have p4 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank }
      { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have p5 : RunBounded moveLeftOnce
      { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.blank,
        right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank }
      { left := List.replicate bcont Symbol.one ++ (Symbol.mark :: bit :: wall),
        head := Symbol.one,
        right := List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank } 1 := by
    have heq : Tape.moveLeft
          { left := List.replicate (bcont + 1) Symbol.one ++ (Symbol.mark :: bit :: wall),
            head := Symbol.blank,
            right := List.replicate (gg + 1) Symbol.blank ++ List.replicate (m + 4) Symbol.blank }
        = { left := List.replicate bcont Symbol.one ++ (Symbol.mark :: bit :: wall),
            head := Symbol.one,
            right := List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank } := by
      rw [show List.replicate (bcont + 1) Symbol.one
            = Symbol.one :: List.replicate bcont Symbol.one from rfl, List.cons_append,
          show List.replicate (gg + 2) Symbol.blank
            = Symbol.blank :: List.replicate (gg + 1) Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveLeft]
    exact runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) heq)) (Nat.le_refl 1)
  have p6 := flipOnesToMarkLeft_runBounded bcont Symbol.mark (bit :: wall)
    (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) (by decide)
    (B := bcont + 2) (Nat.le_refl _)
  have hc := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ _ _ p1
    (seq_runBounded_compose moveLeftOnce _ _ _ _ _ _ p2
      (seq_runBounded_compose walkLeftToNonblank _ _ _ _ _ _ p3
        (seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ _ _ p4
          (seq_runBounded_compose moveLeftOnce flipOnesToMarkLeft _ _ _ _ _ p5 p6))))
  exact runBounded_mono (by omega) hc

-- §4b+§4c: the full postlude — setup, pull, post — composed into one machine, run
-- from `blankScrap`'s output all the way to the pre-budget layout `t_c4`.

/-- The complete postlude machine: setup (slide acc to the wall) · pull · post. -/
def fullPostlude := PNP.TM.seq setupPull (PNP.TM.seq pullLoop postPull)

/-- **Full postlude run.** From `blankScrap`'s output shape
    `⟨wall, bit, blank^(gg+2) ++ (one^(bcont+2) ++ blank^(m+4))⟩` reach the pre-budget
    layout `⟨bit :: wall, mark, mark^(bcont+1) ++ blanks⟩`. -/
theorem fullPostlude_run (gg bcont m : Nat) (bit : Symbol) (wall : List Symbol)
    (hbit : bit ≠ Symbol.blank) :
    RunTo fullPostlude
      { left := wall, head := bit,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } := by
  have hsetup := setupPull_run gg bcont m bit wall hbit
  have hpull := pullLoop_run_from0 gg bcont Symbol.mark (bit :: wall)
    (List.replicate (m + 3) Symbol.blank) (by decide)
  have hpost := postPull_run gg bcont m bit wall
  exact RunTo.seq hsetup (RunTo.seq hpull hpost)

/-- **`fullPostlude` step bound (§4e/L1).** setup · pull · post halt-accepts within the sum of the
    three component bounds (`O(gg·bcont)`, dominated by `pullLoop`'s `(bcont+2)·(2·gg+9)`). Mirrors
    `fullPostlude_run`. -/
theorem fullPostlude_runBounded (gg bcont m : Nat) (bit : Symbol) (wall : List Symbol)
    (hbit : bit ≠ Symbol.blank) {B : Nat}
    (hB : (gg + 2 * bcont + 14) + (((bcont + 2) * (2 * gg + 9) + 1) + (gg + bcont + 8)) ≤ B) :
    RunBounded fullPostlude
      { left := wall, head := bit,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } B := by
  have hsetup := setupPull_runBounded gg bcont m bit wall hbit (Nat.le_refl _)
  have hpull := pullLoop_runBounded_from0 gg bcont Symbol.mark (bit :: wall)
    (List.replicate (m + 3) Symbol.blank) (by decide)
  have hpost := postPull_runBounded gg bcont m bit wall (Nat.le_refl _)
  have hc := seq_runBounded_compose setupPull (PNP.TM.seq pullLoop postPull) _ _ _ _ _ hsetup
    (seq_runBounded_compose pullLoop postPull _ _ _ _ _ hpull hpost)
  exact runBounded_mono hB hc

/-- **Pre-budget layout is `TapeEquiv` to the exact budget tape.** Trailing blanks
    are ignored, the separator `mark` is the head budget cell, the relabeled
    `mark^(bcont+1)` are the remaining `B-1` budget cells, and the wall `bit :: wall`
    is the reversed input plus the closing separator. -/
theorem postPull_tapeEquiv (gg bcont m : Nat) (bit : Symbol) (wall : List Symbol)
    (input : BitString)
    (hwall : bit :: wall = (input.map bitToSymbol).reverse ++ [Symbol.mark]) :
    TapeEquiv
      { left := bit :: wall, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) }
      (budgetTapeFor (bcont + 2) input) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [hwall]
    show ListEquiv ((input.map bitToSymbol).reverse ++ [Symbol.mark])
      (budgetTapeFor (bcont + 2) input).left
    simp only [budgetTapeFor]
    exact ListEquiv.refl _
  · show ListEquiv
      (List.replicate (bcont + 1) Symbol.mark ++
        (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank))
      (budgetTapeFor (bcont + 2) input).right
    simp only [budgetTapeFor]
    rw [← List.append_assoc]
    exact ListEquiv.trans
      (listEquiv_append_blanks
        (List.replicate (bcont + 1) Symbol.mark ++ List.replicate (gg + 2) Symbol.blank) (m + 4))
      (listEquiv_append_blanks (List.replicate (bcont + 1) Symbol.mark) (gg + 2))

-- §4d: assembly — the full postlude entry (clearMaster · blankScrap · fullPostlude)
-- run from the Horner-fold output `stageReady`, then the upstream pipeline.

/-- The complete postlude: erase the master, blank the scrap, slide+pull the acc to the
    wall, relabel to budget marks. -/
def postludeEntry := PNP.TM.seq clearMaster (PNP.TM.seq blankScrap fullPostlude)

/-- **Postlude entry run.** From the Horner-fold output `stageReady m (bcont+1) La` with
    `La = scrapPre ++ bit :: rest` (scrap all `{blank,mark}`, `bit` an input bit, scrap
    length `gg+1`), reach the pre-budget layout. -/
theorem postludeEntry_run (m gg bcont : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one)
    (hlen : scrapPre.length = gg + 1) :
    RunTo postludeEntry
      (stageReady m (bcont + 1) (scrapPre ++ bit :: rest))
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } := by
  have hbit_ne : bit ≠ Symbol.blank := by rcases hbit with h | h <;> (rw [h]; decide)
  have hc := clearMaster_run m (bcont + 1) (scrapPre ++ bit :: rest)
  have hb := blankScrap_run (bcont + 1) m scrapPre rest bit hscrap hbit
  rw [hlen] at hb
  have hf := fullPostlude_run gg bcont m bit rest hbit_ne
  -- align blankScrap's output (gap `blank^(gg+1+1)`, acc `one^(bcont+1+1)`) with fullPostlude's input.
  have hb' : RunTo blankScrap
      { left := List.replicate (bcont + 1) Symbol.one ++
          Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one, right := List.replicate (m + 4) Symbol.blank }
      { left := rest, head := bit,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) } := hb
  exact RunTo.seq hc (RunTo.seq hb' hf)

/-- **`postludeEntry` step bound (§4e/L1).** clearMaster · blankScrap · fullPostlude halt-accepts
    within the sum of the three component bounds. Mirrors `postludeEntry_run`. -/
theorem postludeEntry_runBounded (m gg bcont : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one)
    (hlen : scrapPre.length = gg + 1) {B : Nat}
    (hB : (2 * m + 10) + ((bcont + gg + 6)
          + ((gg + 2 * bcont + 14) + (((bcont + 2) * (2 * gg + 9) + 1) + (gg + bcont + 8)))) ≤ B) :
    RunBounded postludeEntry
      (stageReady m (bcont + 1) (scrapPre ++ bit :: rest))
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } B := by
  have hbit_ne : bit ≠ Symbol.blank := by rcases hbit with h | h <;> (rw [h]; decide)
  have hc := clearMaster_runBounded m (bcont + 1) (scrapPre ++ bit :: rest) (Nat.le_refl _)
  have hb := blankScrap_runBounded (bcont + 1) m scrapPre rest bit hscrap hbit
    (B := bcont + gg + 6) (by rw [hlen]; omega)
  rw [hlen] at hb
  have hf := fullPostlude_runBounded gg bcont m bit rest hbit_ne (Nat.le_refl _)
  have hb' : RunBounded blankScrap
      { left := List.replicate (bcont + 1) Symbol.one ++
          Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one, right := List.replicate (m + 4) Symbol.blank }
      { left := rest, head := bit,
        right := List.replicate (gg + 2) Symbol.blank ++
          (List.replicate (bcont + 2) Symbol.one ++ List.replicate (m + 4) Symbol.blank) }
      (bcont + gg + 6) := hb
  have hcomp := seq_runBounded_compose clearMaster (PNP.TM.seq blankScrap fullPostlude)
    _ _ _ _ _ hc (seq_runBounded_compose blankScrap fullPostlude _ _ _ _ _ hb' hf)
  exact runBounded_mono hB hcomp

/-- **`laFold` accretes only `{blank,mark}` scrap on the left of `La`.** Each Horner
    stage prepends a `blank^(bb+1) ++ mark :: blank^(r+1) ++ [mark]` block, so the fold's
    scrap is `S ++ La` with `S` all `{blank,mark}`. -/
theorem laFold_scrap (bb : Nat) : ∀ (r : Nat) (La : List Symbol) (tail : List Nat),
    ∃ S : List Symbol, (∀ s ∈ S, s = Symbol.blank ∨ s = Symbol.mark) ∧
      laFold bb r La tail = S ++ La := by
  intro r La tail
  induction tail generalizing r La with
  | nil => exact ⟨[], by intro s hs; simp at hs, rfl⟩
  | cons ai rest ih =>
      obtain ⟨S', hS', heq⟩ := ih (ai + (r * (bb + 1) + bb))
        (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La))
      refine ⟨S' ++ (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
          (List.replicate (r + 1) Symbol.blank ++ [Symbol.mark])), ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with h | h
        · exact hS' s h
        rcases List.mem_append.mp h with h2 | h2
        · exact Or.inl (List.eq_of_mem_replicate h2)
        rcases List.mem_cons.mp h2 with h3 | h3
        · exact Or.inr h3
        rcases List.mem_append.mp h3 with h4 | h4
        · exact Or.inl (List.eq_of_mem_replicate h4)
        · exact Or.inr (List.mem_singleton.mp h4)
      · show laFold bb (ai + (r * (bb + 1) + bb))
              (List.replicate (bb + 1) Symbol.blank ++ Symbol.mark ::
                (List.replicate (r + 1) Symbol.blank ++ Symbol.mark :: La)) rest = _
        rw [heq, List.append_assoc S' _ La]
        congr 1
        simp [List.append_assoc]

/-- The shared upstream machine: measure `n`, lay the leading coeff, Horner-fold the rest.
    Reaches `stageReady` (master intact) with the accumulator `= eval p n` and the input
    embedded in the scrap. -/
def measureFoldUpstream (ad : Nat) (tail : List Nat) :=
  PNP.TM.seq measureN (PNP.TM.seq (measurePrelude (ad + 1)) (foldHorner tail).2)

/-- **Shared upstream run + decomposition.** For normalized `p` and nonempty input, the
    upstream reaches `stageReady rest_in.length (rFold …) (scrapPre ++ bit :: rest)` with the
    scrap all `{blank,mark}`, `bit` an input bit, and `bit :: rest = RInput ++ [mark]`. -/
theorem foldUpstream_run (b : PNP.Strings.Bit) (rest_in : List PNP.Strings.Bit)
    (ad : Nat) (tail : List Nat) :
    ∃ (scrapPre rest : List Symbol) (bit : Symbol),
      (∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one) ∧
      (bit = Symbol.zero ∨ bit = Symbol.one) ∧
      bit :: rest = ((b :: rest_in).map bitToSymbol).reverse ++ [Symbol.mark] ∧
      1 ≤ scrapPre.length ∧
      RunTo (measureFoldUpstream ad tail) (initTape (b :: rest_in))
        (stageReady rest_in.length (rFold rest_in.length ad tail) (scrapPre ++ bit :: rest)) := by
  obtain ⟨RInput, hRInput⟩ :
      ∃ R, ((b :: rest_in).map bitToSymbol).reverse = R := ⟨_, rfl⟩
  have hRI_ne : RInput ≠ [] := by rw [← hRInput]; simp
  obtain ⟨bit, tl, hbittl⟩ : ∃ bit tl, RInput = bit :: tl := by
    cases hc : RInput with
    | nil => exact absurd hc hRI_ne
    | cons a l => exact ⟨a, l, rfl⟩
  have hbit : bit = Symbol.zero ∨ bit = Symbol.one := by
    have hmem : bit ∈ RInput := by rw [hbittl]; exact List.mem_cons_self ..
    rw [← hRInput, List.mem_reverse, List.mem_map] at hmem
    obtain ⟨b', _, hb'⟩ := hmem
    cases b' <;> simp [bitToSymbol] at hb' <;> simp [← hb']
  have h1 := measureN_run b rest_in
  rw [show 2 * (rest_in.length + 1) = (2 * rest_in.length + 1) + 1 from by omega, hRInput] at h1
  have h2 := measurePrelude_run RInput (2 * rest_in.length + 1) rest_in.length ad
  have h3 := foldHorner_run tail rest_in.length ad
    (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
        Symbol.mark :: (RInput ++ [Symbol.mark])))
  obtain ⟨S, hS, hSeq⟩ := laFold_scrap rest_in.length ad
    (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
        Symbol.mark :: (RInput ++ [Symbol.mark]))) tail
  obtain ⟨scrapPre, hscrapPre⟩ :
      ∃ sp, S ++ (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++ [Symbol.mark])) = sp :=
    ⟨_, rfl⟩
  have hLa : laFold rest_in.length ad
      (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
          Symbol.mark :: (RInput ++ [Symbol.mark]))) tail
      = scrapPre ++ bit :: (tl ++ [Symbol.mark]) := by
    rw [hSeq, ← hscrapPre, List.append_assoc]
    congr 1
    rw [hbittl]
    simp [List.append_assoc]
  have hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one := by
    intro s hs
    rw [← hscrapPre] at hs
    rcases List.mem_append.mp hs with h | h
    · rcases hS s h with h' | h' <;> (rw [h']; exact ⟨by decide, by decide⟩)
    · rcases List.mem_append.mp h with h2 | h2
      · rw [List.eq_of_mem_replicate h2]; exact ⟨by decide, by decide⟩
      rcases List.mem_cons.mp h2 with h3 | h3
      · rw [h3]; exact ⟨by decide, by decide⟩
      rcases List.mem_append.mp h3 with h4 | h4
      · rw [List.eq_of_mem_replicate h4]; exact ⟨by decide, by decide⟩
      · rw [List.mem_singleton.mp h4]; exact ⟨by decide, by decide⟩
  refine ⟨scrapPre, tl ++ [Symbol.mark], bit, hscrap, hbit, ?_, ?_, ?_⟩
  · rw [hRInput, hbittl]; rfl
  · rw [← hscrapPre]; simp [List.length_append]; omega
  · rw [hLa] at h3
    exact RunTo.seq h1 (RunTo.seq h2 h3)

/-- The `measureN` step bound (named form of `measureN_runBounded`'s hypothesis LHS). -/
def measureNBound (n : Nat) : Nat :=
  ((((n + 5) + ((n + 1) * (6 * (n + 1) + 13) + 1))
      + ((5 * n + 15) + ((n + 1) * (6 * n + 21) + 1)))
    + (1 + (2 * n + 3)))
  + ((2 * n + 5) + ((n + 1) * (2 * (0 + 2 * n) + 2 * (0 + n) + 12) + 1))

/-- The `measurePrelude` step bound (named form of `measurePrelude_runBounded`'s hypothesis LHS). -/
def measurePreludeBound (gp m ad : Nat) : Nat :=
  (gp + m + 6) + (1 + (1 + ((ad + 1 + 1)
      + ((ad + 4) + (((m + 1) * (2 * (0 + m) + 2 * ad + 2 * (0 + m) + 16) + 1)
        + ((m + ad + m + 9) + (1 + (m + 4))))))))

/-- The total step bound of the shared upstream `measureN · measurePrelude · foldHorner`. -/
def measureFoldUpstreamBound (n ad : Nat) (tail : List Nat) : Nat :=
  measureNBound n + (measurePreludeBound (2 * n + 1) n ad + foldHornerBound n ad tail)

/-- A bound on the upstream scrap-prefix length: the Horner scrap (`≤ |tail|·(n+rFold+4)`)
    plus the fixed `measureN`/`measurePrelude` layout (`3n+5`). Poly in `n` once `rFold` is. -/
def scrapPreLengthBound (n ad : Nat) (tail : List Nat) : Nat :=
  tail.length * (n + rFold n ad tail + 4) + (3 * n + 5)

/-- **`measureFoldUpstream` step bound (§4e/L1).** The shared upstream halt-accepts in
    `≤ measureFoldUpstreamBound n ad tail` steps (a polynomial in `n` for fixed `p`). Mirrors
    `foldUpstream_run` with the `measureN`/`measurePrelude`/`foldHorner` `_runBounded` leaves. -/
theorem measureFoldUpstream_runBounded (b : PNP.Strings.Bit) (rest_in : List PNP.Strings.Bit)
    (ad : Nat) (tail : List Nat) :
    ∃ (scrapPre rest : List Symbol) (bit : Symbol),
      (∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one) ∧
      (bit = Symbol.zero ∨ bit = Symbol.one) ∧
      bit :: rest = ((b :: rest_in).map bitToSymbol).reverse ++ [Symbol.mark] ∧
      1 ≤ scrapPre.length ∧
      scrapPre.length ≤ scrapPreLengthBound rest_in.length ad tail ∧
      RunBounded (measureFoldUpstream ad tail) (initTape (b :: rest_in))
        (stageReady rest_in.length (rFold rest_in.length ad tail) (scrapPre ++ bit :: rest))
        (measureFoldUpstreamBound rest_in.length ad tail) := by
  obtain ⟨RInput, hRInput⟩ :
      ∃ R, ((b :: rest_in).map bitToSymbol).reverse = R := ⟨_, rfl⟩
  have hRI_ne : RInput ≠ [] := by rw [← hRInput]; simp
  obtain ⟨bit, tl, hbittl⟩ : ∃ bit tl, RInput = bit :: tl := by
    cases hc : RInput with
    | nil => exact absurd hc hRI_ne
    | cons a l => exact ⟨a, l, rfl⟩
  have hbit : bit = Symbol.zero ∨ bit = Symbol.one := by
    have hmem : bit ∈ RInput := by rw [hbittl]; exact List.mem_cons_self ..
    rw [← hRInput, List.mem_reverse, List.mem_map] at hmem
    obtain ⟨b', _, hb'⟩ := hmem
    cases b' <;> simp [bitToSymbol] at hb' <;> simp [← hb']
  have h1 := measureN_runBounded b rest_in (B := measureNBound rest_in.length) (Nat.le_refl _)
  rw [show 2 * (rest_in.length + 1) = (2 * rest_in.length + 1) + 1 from by omega, hRInput] at h1
  have h2 := measurePrelude_runBounded RInput (2 * rest_in.length + 1) rest_in.length ad
    (B := measurePreludeBound (2 * rest_in.length + 1) rest_in.length ad) (Nat.le_refl _)
  have h3 := foldHorner_runBounded tail rest_in.length ad
    (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
        Symbol.mark :: (RInput ++ [Symbol.mark])))
  obtain ⟨S, hS, hSeq⟩ := laFold_scrap rest_in.length ad
    (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
        Symbol.mark :: (RInput ++ [Symbol.mark]))) tail
  obtain ⟨scrapPre, hscrapPre⟩ :
      ∃ sp, S ++ (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++ [Symbol.mark])) = sp :=
    ⟨_, rfl⟩
  have hLa : laFold rest_in.length ad
      (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
          Symbol.mark :: (RInput ++ [Symbol.mark]))) tail
      = scrapPre ++ bit :: (tl ++ [Symbol.mark]) := by
    rw [hSeq, ← hscrapPre, List.append_assoc]
    congr 1
    rw [hbittl]
    simp [List.append_assoc]
  have hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one := by
    intro s hs
    rw [← hscrapPre] at hs
    rcases List.mem_append.mp hs with h | h
    · rcases hS s h with h' | h' <;> (rw [h']; exact ⟨by decide, by decide⟩)
    · rcases List.mem_append.mp h with h2 | h2
      · rw [List.eq_of_mem_replicate h2]; exact ⟨by decide, by decide⟩
      rcases List.mem_cons.mp h2 with h3 | h3
      · rw [h3]; exact ⟨by decide, by decide⟩
      rcases List.mem_append.mp h3 with h4 | h4
      · rw [List.eq_of_mem_replicate h4]; exact ⟨by decide, by decide⟩
      · rw [List.mem_singleton.mp h4]; exact ⟨by decide, by decide⟩
  refine ⟨scrapPre, tl ++ [Symbol.mark], bit, hscrap, hbit, ?_, ?_, ?_, ?_⟩
  · rw [hRInput, hbittl]; rfl
  · rw [← hscrapPre]; simp [List.length_append]; omega
  · -- scrapPre.length ≤ scrapPreLengthBound: Horner scrap + fixed layout.
    have hlen := laFold_length_le rest_in.length ad
      (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
          Symbol.mark :: (RInput ++ [Symbol.mark]))) tail
    rw [hSeq, List.length_append] at hlen
    have hScard : S.length ≤ tail.length * (rest_in.length + rFold rest_in.length ad tail + 4) := by
      omega
    rw [← hscrapPre, List.length_append]
    have htrail : (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++ [Symbol.mark])).length
        = 3 * rest_in.length + 5 := by
      simp [List.length_append, List.length_cons, List.length_replicate]; omega
    rw [htrail]
    unfold scrapPreLengthBound
    omega
  · rw [hLa] at h3
    exact seq_runBounded_compose measureN _ _ _ _ _ _ h1
      (seq_runBounded_compose (measurePrelude (ad + 1)) _ _ _ _ _ _ h2 h3)

/-- **The assembled measure-and-budget machine** for a polynomial whose reverse is
    `(ad+1) :: tail` (leading coeff `ad+1 ≥ 1`, i.e. normalized): measure `n`, lay the
    leading coeff, fold the rest by Horner, then run the postlude to deposit the budget. -/
def measureBudgetMachine (ad : Nat) (tail : List Nat) :=
  PNP.TM.seq measureN
    (PNP.TM.seq (measurePrelude (ad + 1))
      (PNP.TM.seq (foldHorner tail).2 postludeEntry))

/-- **Clause (a), nonempty-input main path (plan-34 §4d).** For a normalized polynomial
    `p` (`p.reverse = (ad+1) :: tail`) and any nonempty input with `eval p n ≥ 2`, the
    assembled machine runs from `initTape input` to a tape `TapeEquiv` to
    `budgetTapeFor (eval p input.length) input`. -/
theorem measureBudget_nonempty (p : Polynomial) (b : PNP.Strings.Bit)
    (rest_in : List PNP.Strings.Bit) (ad : Nat) (tail : List Nat)
    (hp : p.reverse = (ad + 1) :: tail)
    (hB : 2 ≤ Polynomial.eval p (b :: rest_in).length) :
    ∃ tf : Tape, RunTo (measureBudgetMachine ad tail) (initTape (b :: rest_in)) tf ∧
      TapeEquiv tf (budgetTapeFor (Polynomial.eval p (b :: rest_in).length) (b :: rest_in)) := by
  -- Abbreviate the reversed input `RInput`.
  obtain ⟨RInput, hRInput⟩ :
      ∃ R, ((b :: rest_in).map bitToSymbol).reverse = R := ⟨_, rfl⟩
  -- RInput is nonempty; split off its head bit.
  have hRI_ne : RInput ≠ [] := by rw [← hRInput]; simp
  obtain ⟨bit, tl, hbittl⟩ : ∃ bit tl, RInput = bit :: tl := by
    cases hc : RInput with
    | nil => exact absurd hc hRI_ne
    | cons a l => exact ⟨a, l, rfl⟩
  have hbit : bit = Symbol.zero ∨ bit = Symbol.one := by
    have hmem : bit ∈ RInput := by rw [hbittl]; exact List.mem_cons_self ..
    rw [← hRInput, List.mem_reverse, List.mem_map] at hmem
    obtain ⟨b', _, hb'⟩ := hmem
    cases b' <;> simp [bitToSymbol] at hb' <;> simp [← hb']
  -- Stage 1: measure `n`.
  have h1 := measureN_run b rest_in
  rw [show 2 * (rest_in.length + 1) = (2 * rest_in.length + 1) + 1 from by omega, hRInput] at h1
  -- Stage 2: prelude — lay the leading coefficient.
  have h2 := measurePrelude_run RInput (2 * rest_in.length + 1) rest_in.length ad
  -- Stage 3: Horner fold over the remaining coefficients.
  have h3 := foldHorner_run tail rest_in.length ad
    (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
        Symbol.mark :: (RInput ++ [Symbol.mark])))
  -- The fold's accumulator equals `eval p n - 1`.
  have hacc : rFold rest_in.length ad tail + 1 = Polynomial.eval p (rest_in.length + 1) :=
    foldHorner_acc_eval p rest_in.length ad tail hp
  have hBlen : Polynomial.eval p (b :: rest_in).length
      = Polynomial.eval p (rest_in.length + 1) := rfl
  obtain ⟨bcont, hBc⟩ : ∃ bcont, Polynomial.eval p (rest_in.length + 1) = bcont + 2 :=
    ⟨Polynomial.eval p (rest_in.length + 1) - 2, by rw [hBlen] at hB; omega⟩
  have hrF : rFold rest_in.length ad tail = bcont + 1 := by omega
  -- Characterize the fold's scrap.
  obtain ⟨S, hS, hSeq⟩ := laFold_scrap rest_in.length ad
    (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
        Symbol.mark :: (RInput ++ [Symbol.mark]))) tail
  -- Abbreviate the scrap prefix.
  obtain ⟨scrapPre, hscrapPre⟩ :
      ∃ sp, S ++ (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++ [Symbol.mark])) = sp :=
    ⟨_, rfl⟩
  have hLa : laFold rest_in.length ad
      (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
          Symbol.mark :: (RInput ++ [Symbol.mark]))) tail
      = scrapPre ++ bit :: (tl ++ [Symbol.mark]) := by
    rw [hSeq, ← hscrapPre, List.append_assoc]
    congr 1
    rw [hbittl]
    simp [List.append_assoc]
  -- The scrap is all `{blank,mark}` and nonempty.
  have hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one := by
    intro s hs
    rw [← hscrapPre] at hs
    rcases List.mem_append.mp hs with h | h
    · rcases hS s h with h' | h' <;> (rw [h']; exact ⟨by decide, by decide⟩)
    · rcases List.mem_append.mp h with h2 | h2
      · rw [List.eq_of_mem_replicate h2]; exact ⟨by decide, by decide⟩
      rcases List.mem_cons.mp h2 with h3 | h3
      · rw [h3]; exact ⟨by decide, by decide⟩
      rcases List.mem_append.mp h3 with h4 | h4
      · rw [List.eq_of_mem_replicate h4]; exact ⟨by decide, by decide⟩
      · rw [List.mem_singleton.mp h4]; exact ⟨by decide, by decide⟩
  obtain ⟨gg, hgg⟩ : ∃ gg, scrapPre.length = gg + 1 := by
    refine ⟨scrapPre.length - 1, ?_⟩
    rw [← hscrapPre]; simp [List.length_append]; omega
  -- Stage 4: postlude.
  have h4 := postludeEntry_run rest_in.length gg bcont scrapPre (tl ++ [Symbol.mark]) bit
    hscrap hbit hgg
  -- rewrite the fold output to the postlude's input shape.
  rw [hrF, hLa] at h3
  -- TapeEquiv to the exact budget tape.
  have hTE := postPull_tapeEquiv gg bcont rest_in.length bit (tl ++ [Symbol.mark]) (b :: rest_in)
    (by rw [hRInput, hbittl]; rfl)
  refine ⟨_, RunTo.seq h1 (RunTo.seq h2 (RunTo.seq h3 h4)), ?_⟩
  rw [hBlen, hBc]; exact hTE

/-- **Clause (a), empty-input branch (plan-34 §4d).** For the empty input (`eval p 0 = a₀`,
    the constant term), a per-`p` machine lays the budget directly: `markPrelude` for `a₀ = 0`
    (blank-headed `budgetTapeFor 0`), else `layMarksEmpty (a₀-1)`. The result is `budgetTapeFor
    (eval p 0) []` on the nose (`TapeEquiv.refl`). -/
theorem measureBudget_empty (p : Polynomial) :
    ∃ (Ne : Nat) (Me : TM Ne) (tf : Tape), RunTo Me (initTape ([] : BitString)) tf ∧
      TapeEquiv tf (budgetTapeFor (Polynomial.eval p ([] : BitString).length) ([] : BitString)) := by
  have hlen : ([] : BitString).length = 0 := rfl
  rw [hlen]
  obtain hz | ⟨c, hc⟩ : Polynomial.eval p 0 = 0 ∨ ∃ c, Polynomial.eval p 0 = c + 1 := by
    cases Polynomial.eval p 0 with
    | zero => exact Or.inl rfl
    | succ c => exact Or.inr ⟨c, rfl⟩
  · rw [hz]; exact ⟨_, markPrelude, _, emptyBudget_zero_run, TapeEquiv.refl _⟩
  · rw [hc]; exact ⟨_, layMarksEmpty c, _, layMarksEmpty_run c, TapeEquiv.refl _⟩

-- §4d corner: the `B = 1` postlude (`eval p n = 1`). No pull — the single-cell budget is
-- just the separator `mark` abutting `RInput`. Erase the lone acc `one`, blank the scrap, and
-- reposition the head as a `mark` right of `RInput ++ [mark]`.

/-- The `B = 1` postlude: clearMaster, then erase the acc `one`, step onto the separator,
    blank the scrap to the input, step onto the first blanked cell, write the budget `mark`. -/
def postludeEntryB1 :=
  PNP.TM.seq clearMaster
    (PNP.TM.seq (writeAndHalt Symbol.blank Direction.stay)
      (PNP.TM.seq moveLeftOnce
        (PNP.TM.seq blankLeftToBit
          (PNP.TM.seq moveRightOnce (writeAndHalt Symbol.mark Direction.stay)))))

/-- **`B = 1` postlude run.** From `stageReady m 0 (scrapPre ++ bit :: rest)` (the fold output
    when `eval p n = 1`, so the acc is the single head `one`), reach `⟨bit :: rest, mark,
    blanks⟩` — the head a `mark` abutting `bit :: rest = RInput ++ [mark]`. -/
theorem postludeEntryB1_run (m : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) :
    RunTo postludeEntryB1 (stageReady m 0 (scrapPre ++ bit :: rest))
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } := by
  -- clearMaster: acc is a single `one`, head on it, separator+scrap to its left.
  have hc : RunTo clearMaster (stageReady m 0 (scrapPre ++ bit :: rest))
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.one,
        right := List.replicate (m + 4) Symbol.blank } := by
    have h := clearMaster_run m 0 (scrapPre ++ bit :: rest)
    rwa [List.replicate_zero, List.nil_append] at h
  -- p1: erase the acc `one`.
  have p1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.one,
        right := List.replicate (m + 4) Symbol.blank }
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.blank,
        right := List.replicate (m + 4) Symbol.blank } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.one,
          right := List.replicate (m + 4) Symbol.blank })
    simpa [applyMove, Tape.write] using h
  -- p2: step left onto the separator.
  have p2 : RunTo moveLeftOnce
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.blank,
        right := List.replicate (m + 4) Symbol.blank }
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := List.replicate (m + 5) Symbol.blank } := by
    have heq : Tape.moveLeft
          { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.blank,
            right := List.replicate (m + 4) Symbol.blank }
        = { left := scrapPre ++ bit :: rest, head := Symbol.mark,
            right := List.replicate (m + 5) Symbol.blank } := by
      rw [show List.replicate (m + 5) Symbol.blank
            = Symbol.blank :: List.replicate (m + 4) Symbol.blank from rfl]
      simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.blank,
        right := List.replicate (m + 4) Symbol.blank })
    rw [heq] at h; exact h
  -- p3: blank the separator + scrap, halting on the first input bit.
  have p3 := blankLeftToBit_run scrapPre rest (List.replicate (m + 5) Symbol.blank)
    Symbol.mark bit (by decide) (by decide) hscrap hbit
  -- p4: step right onto the first blanked cell.
  have p4 : RunTo moveRightOnce
      { left := rest, head := bit,
        right := List.replicate (scrapPre.length + 1) Symbol.blank ++
          List.replicate (m + 5) Symbol.blank }
      { left := bit :: rest, head := Symbol.blank,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } := by
    have heq : Tape.moveRight
          { left := rest, head := bit,
            right := List.replicate (scrapPre.length + 1) Symbol.blank ++
              List.replicate (m + 5) Symbol.blank }
        = { left := bit :: rest, head := Symbol.blank,
            right := List.replicate scrapPre.length Symbol.blank ++
              List.replicate (m + 5) Symbol.blank } := by
      rw [show List.replicate (scrapPre.length + 1) Symbol.blank
            = Symbol.blank :: List.replicate scrapPre.length Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := rest, head := bit,
        right := List.replicate (scrapPre.length + 1) Symbol.blank ++
          List.replicate (m + 5) Symbol.blank })
    rw [heq] at h; exact h
  -- p5: write the single budget mark.
  have p5 : RunTo (writeAndHalt Symbol.mark Direction.stay)
      { left := bit :: rest, head := Symbol.blank,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank }
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        { left := bit :: rest, head := Symbol.blank,
          right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank })
    simpa [applyMove, Tape.write] using h
  exact RunTo.seq hc (RunTo.seq p1 (RunTo.seq p2 (RunTo.seq p3 (RunTo.seq p4 p5))))

/-- **`B = 1` postlude step bound (§4e/L1).** Mirrors `postludeEntryB1_run`: clearMaster · erase
    acc · step left · blank scrap · step right · write the single budget mark, halt-accepting
    within the sum of the six component bounds. -/
theorem postludeEntryB1_runBounded (m : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) {B : Nat}
    (hB : (2 * m + 10) + (1 + (1 + ((scrapPre.length + 2) + (1 + 1)))) ≤ B) :
    RunBounded postludeEntryB1 (stageReady m 0 (scrapPre ++ bit :: rest))
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } B := by
  have hc : RunBounded clearMaster (stageReady m 0 (scrapPre ++ bit :: rest))
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.one,
        right := List.replicate (m + 4) Symbol.blank } (2 * m + 10) := by
    have h := clearMaster_runBounded m 0 (scrapPre ++ bit :: rest) (Nat.le_refl _)
    rwa [List.replicate_zero, List.nil_append] at h
  have p1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.one,
        right := List.replicate (m + 4) Symbol.blank }
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.blank,
        right := List.replicate (m + 4) Symbol.blank } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have p2 : RunBounded moveLeftOnce
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.blank,
        right := List.replicate (m + 4) Symbol.blank }
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := List.replicate (m + 5) Symbol.blank } 1 := by
    have heq : Tape.moveLeft
          { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.blank,
            right := List.replicate (m + 4) Symbol.blank }
        = { left := scrapPre ++ bit :: rest, head := Symbol.mark,
            right := List.replicate (m + 5) Symbol.blank } := by
      rw [show List.replicate (m + 5) Symbol.blank
            = Symbol.blank :: List.replicate (m + 4) Symbol.blank from rfl]
      simp [Tape.moveLeft]
    have h := moveLeftOnce_runBounded
      { left := Symbol.mark :: (scrapPre ++ bit :: rest), head := Symbol.blank,
        right := List.replicate (m + 4) Symbol.blank } (Nat.le_refl 1)
    rw [heq] at h; exact h
  have p3 : RunBounded blankLeftToBit
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := List.replicate (m + 5) Symbol.blank }
      { left := rest, head := bit,
        right := List.replicate (scrapPre.length + 1) Symbol.blank ++
          List.replicate (m + 5) Symbol.blank } (scrapPre.length + 2) :=
    blankLeftToBit_runBounded scrapPre rest (List.replicate (m + 5) Symbol.blank)
      Symbol.mark bit (by decide) (by decide) hscrap hbit (Nat.le_refl _)
  have p4 : RunBounded moveRightOnce
      { left := rest, head := bit,
        right := List.replicate (scrapPre.length + 1) Symbol.blank ++
          List.replicate (m + 5) Symbol.blank }
      { left := bit :: rest, head := Symbol.blank,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } 1 := by
    have heq : Tape.moveRight
          { left := rest, head := bit,
            right := List.replicate (scrapPre.length + 1) Symbol.blank ++
              List.replicate (m + 5) Symbol.blank }
        = { left := bit :: rest, head := Symbol.blank,
            right := List.replicate scrapPre.length Symbol.blank ++
              List.replicate (m + 5) Symbol.blank } := by
      rw [show List.replicate (scrapPre.length + 1) Symbol.blank
            = Symbol.blank :: List.replicate scrapPre.length Symbol.blank from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := moveRightOnce_runBounded
      { left := rest, head := bit,
        right := List.replicate (scrapPre.length + 1) Symbol.blank ++
          List.replicate (m + 5) Symbol.blank } (Nat.le_refl 1)
    rw [heq] at h; exact h
  have p5 : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      { left := bit :: rest, head := Symbol.blank,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank }
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.mark Direction.stay _) (Nat.le_refl 1)
  have hcomp := seq_runBounded_compose clearMaster _ _ _ _ _ _ hc
    (seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ _ _ p1
      (seq_runBounded_compose moveLeftOnce _ _ _ _ _ _ p2
        (seq_runBounded_compose blankLeftToBit _ _ _ _ _ _ p3
          (seq_runBounded_compose moveRightOnce _ _ _ _ _ _ p4 p5))))
  exact runBounded_mono hB hcomp

-- §4d unification: ONE machine via two `dispatchStart` runtime branches. (A) input head:
-- blank ⇒ empty machine, bit ⇒ nonempty. (B) after `moveLeftOnce`+`relabelTest` at the fold's
-- `stageReady` (master intact): the cell left of the acc head is `mark` (B=1, relabeled to
-- `blank`) or `one` (B≥2) — `dispatchStart` then routes to the B=1 / B≥2 postlude.

/-- **Relabel-test**: `mark ↦ blank` (else keep), halt. Converts the B=1 separator `mark` into
    a `blank` so `dispatchStart` (which routes blank→A, bit→B) can branch B=1 vs B≥2. -/
def relabelTest : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.mark => { nextState := MachineState.halted HaltState.accept,
                       write := Symbol.blank, move := Direction.stay }
    | s => { nextState := MachineState.halted HaltState.accept, write := s, move := Direction.stay }

theorem step_relabelTest_mark (L R : List Symbol) :
    step relabelTest ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.mark, R⟩⟩
      = ⟨MachineState.halted HaltState.accept, ⟨L, Symbol.blank, R⟩⟩ := by
  unfold step; simp [relabelTest, Tape.read, Tape.write, applyMove]

theorem step_relabelTest_one (L R : List Symbol) :
    step relabelTest ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.one, R⟩⟩
      = ⟨MachineState.halted HaltState.accept, ⟨L, Symbol.one, R⟩⟩ := by
  unfold step; simp [relabelTest, Tape.read, Tape.write, applyMove]

theorem relabelTest_run_mark (L R : List Symbol) :
    RunTo relabelTest ⟨L, Symbol.mark, R⟩ ⟨L, Symbol.blank, R⟩ :=
  RunTo.ofStep relabelTest (step_relabelTest_mark L R)

theorem relabelTest_run_one (L R : List Symbol) :
    RunTo relabelTest ⟨L, Symbol.one, R⟩ ⟨L, Symbol.one, R⟩ :=
  RunTo.ofStep relabelTest (step_relabelTest_one L R)

theorem relabelTest_runBounded_mark (L R : List Symbol) {B : Nat} (hB : 1 ≤ B) :
    RunBounded relabelTest ⟨L, Symbol.mark, R⟩ ⟨L, Symbol.blank, R⟩ B :=
  runBounded_of_step relabelTest _ _ B (step_relabelTest_mark L R) hB

theorem relabelTest_runBounded_one (L R : List Symbol) {B : Nat} (hB : 1 ≤ B) :
    RunBounded relabelTest ⟨L, Symbol.one, R⟩ ⟨L, Symbol.one, R⟩ B :=
  runBounded_of_step relabelTest _ _ B (step_relabelTest_one L R) hB

/-- The `B = 1` dispatch branch: from the relabeled config (head `blank`, was the separator),
    rewrite the separator `mark` back, step onto the acc, then run the `B = 1` postlude. -/
def dispBranchB1 :=
  PNP.TM.seq (writeAndHalt Symbol.mark Direction.stay)
    (PNP.TM.seq moveRightOnce postludeEntryB1)

/-- The `B ≥ 2` dispatch branch: step back onto the acc, then run the `B ≥ 2` postlude. -/
def dispBranchB2 :=
  PNP.TM.seq moveRightOnce postludeEntry

/-- The `B = 1` assembled machine: measure · prelude · fold · `B = 1` postlude. -/
def measureBudgetMachineB1 (ad : Nat) (tail : List Nat) :=
  PNP.TM.seq measureN
    (PNP.TM.seq (measurePrelude (ad + 1))
      (PNP.TM.seq (foldHorner tail).2 postludeEntryB1))

/-- **Clause (a), nonempty-input `B = 1` corner.** For normalized `p` and any nonempty input
    with `eval p n = 1` (e.g. `p ≡ 1`), the `B = 1` machine reaches `budgetTapeFor 1 input`
    (up to trailing blanks). -/
theorem measureBudget_nonempty_B1 (p : Polynomial) (b : PNP.Strings.Bit)
    (rest_in : List PNP.Strings.Bit) (ad : Nat) (tail : List Nat)
    (hp : p.reverse = (ad + 1) :: tail)
    (hB : Polynomial.eval p (b :: rest_in).length = 1) :
    ∃ tf : Tape, RunTo (measureBudgetMachineB1 ad tail) (initTape (b :: rest_in)) tf ∧
      TapeEquiv tf (budgetTapeFor (Polynomial.eval p (b :: rest_in).length) (b :: rest_in)) := by
  obtain ⟨RInput, hRInput⟩ :
      ∃ R, ((b :: rest_in).map bitToSymbol).reverse = R := ⟨_, rfl⟩
  have hRI_ne : RInput ≠ [] := by rw [← hRInput]; simp
  obtain ⟨bit, tl, hbittl⟩ : ∃ bit tl, RInput = bit :: tl := by
    cases hc : RInput with
    | nil => exact absurd hc hRI_ne
    | cons a l => exact ⟨a, l, rfl⟩
  have hbit : bit = Symbol.zero ∨ bit = Symbol.one := by
    have hmem : bit ∈ RInput := by rw [hbittl]; exact List.mem_cons_self ..
    rw [← hRInput, List.mem_reverse, List.mem_map] at hmem
    obtain ⟨b', _, hb'⟩ := hmem
    cases b' <;> simp [bitToSymbol] at hb' <;> simp [← hb']
  -- Stage 1–3: identical upstream to the B ≥ 2 path.
  have h1 := measureN_run b rest_in
  rw [show 2 * (rest_in.length + 1) = (2 * rest_in.length + 1) + 1 from by omega, hRInput] at h1
  have h2 := measurePrelude_run RInput (2 * rest_in.length + 1) rest_in.length ad
  have h3 := foldHorner_run tail rest_in.length ad
    (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
        Symbol.mark :: (RInput ++ [Symbol.mark])))
  have hacc : rFold rest_in.length ad tail + 1 = Polynomial.eval p (rest_in.length + 1) :=
    foldHorner_acc_eval p rest_in.length ad tail hp
  have hBlen : Polynomial.eval p (b :: rest_in).length
      = Polynomial.eval p (rest_in.length + 1) := rfl
  have hrF : rFold rest_in.length ad tail = 0 := by rw [hBlen] at hB; omega
  obtain ⟨S, hS, hSeq⟩ := laFold_scrap rest_in.length ad
    (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
      (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
        Symbol.mark :: (RInput ++ [Symbol.mark]))) tail
  obtain ⟨scrapPre, hscrapPre⟩ :
      ∃ sp, S ++ (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++ [Symbol.mark])) = sp :=
    ⟨_, rfl⟩
  have hLa : laFold rest_in.length ad
      (List.replicate (rest_in.length + 1) Symbol.blank ++ Symbol.mark ::
        (List.replicate (2 * rest_in.length + 1 + 1) Symbol.blank ++
          Symbol.mark :: (RInput ++ [Symbol.mark]))) tail
      = scrapPre ++ bit :: (tl ++ [Symbol.mark]) := by
    rw [hSeq, ← hscrapPre, List.append_assoc]
    congr 1
    rw [hbittl]
    simp [List.append_assoc]
  have hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one := by
    intro s hs
    rw [← hscrapPre] at hs
    rcases List.mem_append.mp hs with h | h
    · rcases hS s h with h' | h' <;> (rw [h']; exact ⟨by decide, by decide⟩)
    · rcases List.mem_append.mp h with h2 | h2
      · rw [List.eq_of_mem_replicate h2]; exact ⟨by decide, by decide⟩
      rcases List.mem_cons.mp h2 with h3 | h3
      · rw [h3]; exact ⟨by decide, by decide⟩
      rcases List.mem_append.mp h3 with h4 | h4
      · rw [List.eq_of_mem_replicate h4]; exact ⟨by decide, by decide⟩
      · rw [List.mem_singleton.mp h4]; exact ⟨by decide, by decide⟩
  -- Stage 4: the B = 1 postlude.
  have h4 := postludeEntryB1_run rest_in.length scrapPre (tl ++ [Symbol.mark]) bit hscrap hbit
  rw [hrF, hLa] at h3
  refine ⟨_, RunTo.seq h1 (RunTo.seq h2 (RunTo.seq h3 h4)), ?_⟩
  rw [hBlen, (by rw [hBlen] at hB; exact hB : Polynomial.eval p (rest_in.length + 1) = 1)]
  -- TapeEquiv to budgetTapeFor 1.
  refine ⟨rfl, ?_, ?_⟩
  · show ListEquiv (bit :: (tl ++ [Symbol.mark])) (budgetTapeFor 1 (b :: rest_in)).left
    simp only [budgetTapeFor]
    rw [hRInput, hbittl]
    exact ListEquiv.refl _
  · show ListEquiv
      (List.replicate scrapPre.length Symbol.blank ++ List.replicate (rest_in.length + 5) Symbol.blank)
      (budgetTapeFor 1 (b :: rest_in)).right
    simp only [budgetTapeFor, List.replicate]
    exact ListEquiv.trans (listEquiv_append_blanks _ (rest_in.length + 5))
      (by simpa using listEquiv_append_blanks ([] : List Symbol) scrapPre.length)

-- ============================================================================
-- §4d UNIFICATION: ONE machine for ALL inputs (the clause-(a) discharge).
-- `Mb := dispatchStart Me (nonemptyMachine ad tail)` — branch on the input head
-- (blank ⇒ empty machine `Me`; bit ⇒ nonempty). The nonempty machine folds, then
-- `moveLeftOnce · relabelTest · dispatchStart dispBranchB1 dispBranchB2` branches on
-- the cell left of the acc head (B=1 vs B≥2).
-- ============================================================================

/-- **B=1 pre-budget layout ≈ `budgetTapeFor 1`.** Trailing blanks ignored; the single
    separator `mark` is the head budget cell; the wall is `RInput ++ [mark]`. -/
theorem postB1_tapeEquiv (a c : Nat) (bit : Symbol) (rest : List Symbol) (input : BitString)
    (hwall : bit :: rest = (input.map bitToSymbol).reverse ++ [Symbol.mark]) :
    TapeEquiv
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate a Symbol.blank ++ List.replicate c Symbol.blank }
      (budgetTapeFor 1 input) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [hwall]
    show ListEquiv ((input.map bitToSymbol).reverse ++ [Symbol.mark]) (budgetTapeFor 1 input).left
    simp only [budgetTapeFor]
    exact ListEquiv.refl _
  · show ListEquiv (List.replicate a Symbol.blank ++ List.replicate c Symbol.blank)
      (budgetTapeFor 1 input).right
    simp only [budgetTapeFor, List.replicate]
    exact ListEquiv.trans (listEquiv_append_blanks _ c)
      (by simpa using listEquiv_append_blanks ([] : List Symbol) a)

/-- `dispatchStart`'s empty branch as a `RunTo` lift. -/
theorem dispatchStart_runA {nA nB : Nat} (A : TM nA) (B : TM nB) (t tA : Tape)
    (h_read : t.read = Symbol.blank) (hA : RunTo A t tA) : RunTo (dispatchStart A B) t tA := by
  obtain ⟨NA, hhalt, hrun⟩ := hA
  obtain ⟨h1, h2⟩ := dispatchStart_A_run A B t h_read NA tA hhalt hrun
  exact ⟨1 + NA, h1, h2⟩

/-- `dispatchStart`'s nonempty branch as a `RunTo` lift. -/
theorem dispatchStart_runB {nA nB : Nat} (A : TM nA) (B : TM nB) (t tB : Tape)
    (h_read : t.read = Symbol.zero ∨ t.read = Symbol.one) (hB : RunTo B t tB) :
    RunTo (dispatchStart A B) t tB := by
  obtain ⟨NB, hhalt, hrun⟩ := hB
  obtain ⟨h1, h2⟩ := dispatchStart_B_run A B t h_read NB tB hhalt hrun
  exact ⟨1 + NB, h1, h2⟩

/-- **`dispatchStart` step-bound lift, empty branch.** A bounded run of `A` from a blank-headed
    tape lifts to a bounded run of `dispatchStart A B` with one extra dispatch step. -/
theorem dispatchStart_runBounded_A {nA nB : Nat} (A : TM nA) (B : TM nB) (t tA : Tape) {Bd : Nat}
    (h_read : t.read = Symbol.blank) (hA : RunBounded A t tA Bd) :
    RunBounded (dispatchStart A B) t tA (1 + Bd) := by
  obtain ⟨NA, hNA, hhalt, hrun⟩ := hA
  obtain ⟨h1, h2⟩ := dispatchStart_A_run A B t h_read NA tA hhalt hrun
  exact ⟨1 + NA, by omega, h1, h2⟩

/-- **`dispatchStart` step-bound lift, nonempty branch.** A bounded run of `B` from a bit-headed
    tape lifts to a bounded run of `dispatchStart A B` with one extra dispatch step. -/
theorem dispatchStart_runBounded_B {nA nB : Nat} (A : TM nA) (B : TM nB) (t tB : Tape) {Bd : Nat}
    (h_read : t.read = Symbol.zero ∨ t.read = Symbol.one) (hB : RunBounded B t tB Bd) :
    RunBounded (dispatchStart A B) t tB (1 + Bd) := by
  obtain ⟨NB, hNB, hhalt, hrun⟩ := hB
  obtain ⟨h1, h2⟩ := dispatchStart_B_run A B t h_read NB tB hhalt hrun
  exact ⟨1 + NB, by omega, h1, h2⟩

/-- **B=1 dispatch branch run.** From the relabeled config (head `blank`, separator just
    erased), restore the separator and `stageReady`, then run the `B=1` postlude. -/
theorem dispBranchB1_run (m : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) :
    RunTo dispBranchB1
      { left := scrapPre ++ bit :: rest, head := Symbol.blank,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } := by
  have s1 : RunTo (writeAndHalt Symbol.mark Direction.stay)
      { left := scrapPre ++ bit :: rest, head := Symbol.blank,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        { left := scrapPre ++ bit :: rest, head := Symbol.blank,
          right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) })
    simpa [applyMove, Tape.write] using h
  have s2 : RunTo moveRightOnce
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      (stageReady m 0 (scrapPre ++ bit :: rest)) := by
    have heq : Tape.moveRight
          { left := scrapPre ++ bit :: rest, head := Symbol.mark,
            right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
        = stageReady m 0 (scrapPre ++ bit :: rest) := by
      simp [stageReady, Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) })
    rw [heq] at h; exact h
  exact RunTo.seq s1 (RunTo.seq s2 (postludeEntryB1_run m scrapPre rest bit hscrap hbit))

/-- **B≥2 dispatch branch run.** Step back onto the acc (restoring `stageReady`), then run
    the `B≥2` postlude. -/
theorem dispBranchB2_run (m gg bcont : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) (hgg : scrapPre.length = gg + 1) :
    RunTo dispBranchB2
      { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } := by
  have s1 : RunTo moveRightOnce
      { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      (stageReady m (bcont + 1) (scrapPre ++ bit :: rest)) := by
    have heq : Tape.moveRight
          { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
            head := Symbol.one,
            right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
        = stageReady m (bcont + 1) (scrapPre ++ bit :: rest) := by
      simp only [stageReady]
      rw [show List.replicate (bcont + 1) Symbol.one
            = Symbol.one :: List.replicate bcont Symbol.one from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) })
    rw [heq] at h; exact h
  exact RunTo.seq s1 (postludeEntry_run m gg bcont scrapPre rest bit hscrap hbit hgg)

/-- **B=1 dispatch branch step bound (§4e/L1).** Mirrors `dispBranchB1_run`. -/
theorem dispBranchB1_runBounded (m : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) {B : Nat}
    (hB : 1 + (1 + ((2 * m + 10) + (1 + (1 + ((scrapPre.length + 2) + (1 + 1)))))) ≤ B) :
    RunBounded dispBranchB1
      { left := scrapPre ++ bit :: rest, head := Symbol.blank,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } B := by
  have s1 : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      { left := scrapPre ++ bit :: rest, head := Symbol.blank,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.mark Direction.stay _) (Nat.le_refl 1)
  have s2 : RunBounded moveRightOnce
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      (stageReady m 0 (scrapPre ++ bit :: rest)) 1 := by
    have heq : Tape.moveRight
          { left := scrapPre ++ bit :: rest, head := Symbol.mark,
            right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
        = stageReady m 0 (scrapPre ++ bit :: rest) := by
      simp [stageReady, Tape.moveRight]
    have h := moveRightOnce_runBounded
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      (Nat.le_refl 1)
    rw [heq] at h; exact h
  have hp := postludeEntryB1_runBounded m scrapPre rest bit hscrap hbit (Nat.le_refl _)
  have hcomp := seq_runBounded_compose (writeAndHalt Symbol.mark Direction.stay) _ _ _ _ _ _ s1
    (seq_runBounded_compose moveRightOnce _ _ _ _ _ _ s2 hp)
  exact runBounded_mono hB hcomp

/-- **B≥2 dispatch branch step bound (§4e/L1).** Mirrors `dispBranchB2_run`. -/
theorem dispBranchB2_runBounded (m gg bcont : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) (hgg : scrapPre.length = gg + 1) {B : Nat}
    (hB : 1 + ((2 * m + 10) + ((bcont + gg + 6)
          + ((gg + 2 * bcont + 14) + (((bcont + 2) * (2 * gg + 9) + 1) + (gg + bcont + 8))))) ≤ B) :
    RunBounded dispBranchB2
      { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } B := by
  have s1 : RunBounded moveRightOnce
      { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      (stageReady m (bcont + 1) (scrapPre ++ bit :: rest)) 1 := by
    have heq : Tape.moveRight
          { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
            head := Symbol.one,
            right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
        = stageReady m (bcont + 1) (scrapPre ++ bit :: rest) := by
      simp only [stageReady]
      rw [show List.replicate (bcont + 1) Symbol.one
            = Symbol.one :: List.replicate bcont Symbol.one from rfl, List.cons_append]
      simp [Tape.moveRight]
    have h := moveRightOnce_runBounded
      { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
      (Nat.le_refl 1)
    rw [heq] at h; exact h
  have hp := postludeEntry_runBounded m gg bcont scrapPre rest bit hscrap hbit hgg (Nat.le_refl _)
  have hcomp := seq_runBounded_compose moveRightOnce _ _ _ _ _ _ s1 hp
  exact runBounded_mono hB hcomp

/-- The nonempty postlude: `moveLeftOnce · relabelTest · dispatchStart dispBranchB1 dispBranchB2`. -/
def nonemptyPost :=
  PNP.TM.seq moveLeftOnce (PNP.TM.seq relabelTest (dispatchStart dispBranchB1 dispBranchB2))

/-- **Nonempty postlude run, B=1.** -/
theorem nonemptyPost_run_B1 (m : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) :
    RunTo nonemptyPost (stageReady m 0 (scrapPre ++ bit :: rest))
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } := by
  have mL : RunTo moveLeftOnce (stageReady m 0 (scrapPre ++ bit :: rest))
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } := by
    have heq : Tape.moveLeft (stageReady m 0 (scrapPre ++ bit :: rest))
        = { left := scrapPre ++ bit :: rest, head := Symbol.mark,
            right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } := by
      simp [stageReady, Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce (stageReady m 0 (scrapPre ++ bit :: rest)))
    rw [heq] at h; exact h
  have rl := relabelTest_run_mark (scrapPre ++ bit :: rest)
    (Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]))
  have disp := dispatchStart_runA dispBranchB1 dispBranchB2
    { left := scrapPre ++ bit :: rest, head := Symbol.blank,
      right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
    _ rfl (dispBranchB1_run m scrapPre rest bit hscrap hbit)
  exact RunTo.seq mL (RunTo.seq rl disp)

/-- **Nonempty postlude run, B≥2.** -/
theorem nonemptyPost_run_B2 (m gg bcont : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) (hgg : scrapPre.length = gg + 1) :
    RunTo nonemptyPost (stageReady m (bcont + 1) (scrapPre ++ bit :: rest))
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } := by
  have mL : RunTo moveLeftOnce (stageReady m (bcont + 1) (scrapPre ++ bit :: rest))
      { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } := by
    have heq : Tape.moveLeft (stageReady m (bcont + 1) (scrapPre ++ bit :: rest))
        = { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
            head := Symbol.one,
            right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } := by
      simp only [stageReady]
      rw [show List.replicate (bcont + 1) Symbol.one
            = Symbol.one :: List.replicate bcont Symbol.one from rfl, List.cons_append]
      simp [Tape.moveLeft]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce (stageReady m (bcont + 1) (scrapPre ++ bit :: rest)))
    rw [heq] at h; exact h
  have rl := relabelTest_run_one
    (List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest))
    (Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]))
  have disp := dispatchStart_runB dispBranchB1 dispBranchB2
    { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
      head := Symbol.one,
      right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
    _ (Or.inr rfl) (dispBranchB2_run m gg bcont scrapPre rest bit hscrap hbit hgg)
  exact RunTo.seq mL (RunTo.seq rl disp)

/-- **Nonempty postlude step bound, B=1 (§4e/L1).** `moveLeftOnce · relabelTest ·
    dispatchStart→dispBranchB1`. Clean closed bound `2m + |scrapPre| + 21`. -/
theorem nonemptyPost_runBounded_B1 (m : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) {B : Nat}
    (hB : 2 * m + scrapPre.length + 21 ≤ B) :
    RunBounded nonemptyPost (stageReady m 0 (scrapPre ++ bit :: rest))
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate scrapPre.length Symbol.blank ++ List.replicate (m + 5) Symbol.blank } B := by
  have mL : RunBounded moveLeftOnce (stageReady m 0 (scrapPre ++ bit :: rest))
      { left := scrapPre ++ bit :: rest, head := Symbol.mark,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } 1 := by
    have heq : Tape.moveLeft (stageReady m 0 (scrapPre ++ bit :: rest))
        = { left := scrapPre ++ bit :: rest, head := Symbol.mark,
            right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } := by
      simp [stageReady, Tape.moveLeft]
    have h := moveLeftOnce_runBounded (stageReady m 0 (scrapPre ++ bit :: rest)) (Nat.le_refl 1)
    rw [heq] at h; exact h
  have rl := relabelTest_runBounded_mark (scrapPre ++ bit :: rest)
    (Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark])) (Nat.le_refl 1)
  have disp := dispatchStart_runBounded_A dispBranchB1 dispBranchB2
    { left := scrapPre ++ bit :: rest, head := Symbol.blank,
      right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
    _ rfl (dispBranchB1_runBounded m scrapPre rest bit hscrap hbit (Nat.le_refl _))
  have hcomp := seq_runBounded_compose moveLeftOnce _ _ _ _ _ _ mL
    (seq_runBounded_compose relabelTest _ _ _ _ _ _ rl disp)
  exact runBounded_mono (by omega) hcomp

/-- **Nonempty postlude step bound, B≥2 (§4e/L1).** `moveLeftOnce · relabelTest ·
    dispatchStart→dispBranchB2`. Clean closed bound (quadratic `(bcont+2)·(2gg+9)` kept atomic). -/
theorem nonemptyPost_runBounded_B2 (m gg bcont : Nat) (scrapPre rest : List Symbol) (bit : Symbol)
    (hscrap : ∀ s ∈ scrapPre, s ≠ Symbol.zero ∧ s ≠ Symbol.one)
    (hbit : bit = Symbol.zero ∨ bit = Symbol.one) (hgg : scrapPre.length = gg + 1) {B : Nat}
    (hB : 2 * m + 4 * bcont + 3 * gg + (bcont + 2) * (2 * gg + 9) + 43 ≤ B) :
    RunBounded nonemptyPost (stageReady m (bcont + 1) (scrapPre ++ bit :: rest))
      { left := bit :: rest, head := Symbol.mark,
        right := List.replicate (bcont + 1) Symbol.mark ++
          (List.replicate (gg + 2) Symbol.blank ++ List.replicate (m + 4) Symbol.blank) } B := by
  have mL : RunBounded moveLeftOnce (stageReady m (bcont + 1) (scrapPre ++ bit :: rest))
      { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
        head := Symbol.one,
        right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } 1 := by
    have heq : Tape.moveLeft (stageReady m (bcont + 1) (scrapPre ++ bit :: rest))
        = { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
            head := Symbol.one,
            right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) } := by
      simp only [stageReady]
      rw [show List.replicate (bcont + 1) Symbol.one
            = Symbol.one :: List.replicate bcont Symbol.one from rfl, List.cons_append]
      simp [Tape.moveLeft]
    have h := moveLeftOnce_runBounded (stageReady m (bcont + 1) (scrapPre ++ bit :: rest)) (Nat.le_refl 1)
    rw [heq] at h; exact h
  have rl := relabelTest_runBounded_one
    (List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest))
    (Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark])) (Nat.le_refl 1)
  have disp := dispatchStart_runBounded_B dispBranchB1 dispBranchB2
    { left := List.replicate bcont Symbol.one ++ Symbol.mark :: (scrapPre ++ bit :: rest),
      head := Symbol.one,
      right := Symbol.one :: Symbol.mark :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) }
    _ (Or.inr rfl) (dispBranchB2_runBounded m gg bcont scrapPre rest bit hscrap hbit hgg (Nat.le_refl _))
  have hcomp := seq_runBounded_compose moveLeftOnce _ _ _ _ _ _ mL
    (seq_runBounded_compose relabelTest _ _ _ _ _ _ rl disp)
  exact runBounded_mono (by omega) hcomp

/-- A common upper bound on the nonempty postlude over BOTH branches: take `E := rFold n ad tail`
    (`≥ bcont`) and `sp := scrapPreLengthBound n ad tail` (`≥ |scrapPre| ≥ gg`). Dominates the
    B=1 bound `2n+|scrapPre|+21` and the B≥2 bound `2n+4bcont+3gg+(bcont+2)(2gg+9)+43`. -/
def nonemptyPostBound (n ad : Nat) (tail : List Nat) : Nat :=
  2 * n + 4 * rFold n ad tail + 3 * scrapPreLengthBound n ad tail
    + (rFold n ad tail + 2) * (2 * scrapPreLengthBound n ad tail + 9) + 43

/-- Total nonempty-machine step bound: shared upstream + the common postlude bound. -/
def nonemptyMachineBound (n ad : Nat) (tail : List Nat) : Nat :=
  measureFoldUpstreamBound n ad tail + nonemptyPostBound n ad tail

/-- The full nonempty machine: shared upstream · the (dispatching) nonempty postlude. -/
def nonemptyMachine (ad : Nat) (tail : List Nat) :=
  PNP.TM.seq (measureFoldUpstream ad tail) nonemptyPost

/-- **Nonempty machine run (unified, both B=1 and B≥2).** -/
theorem nonemptyMachine_run (p : Polynomial) (b : PNP.Strings.Bit) (rest_in : List PNP.Strings.Bit)
    (ad : Nat) (tail : List Nat) (hp : p.reverse = (ad + 1) :: tail) :
    ∃ tf : Tape, RunTo (nonemptyMachine ad tail) (initTape (b :: rest_in)) tf ∧
      TapeEquiv tf (budgetTapeFor (Polynomial.eval p (b :: rest_in).length) (b :: rest_in)) := by
  obtain ⟨scrapPre, rest, bit, hscrap, hbit, hwall, hlen1, hup⟩ := foldUpstream_run b rest_in ad tail
  have hacc : rFold rest_in.length ad tail + 1 = Polynomial.eval p (rest_in.length + 1) :=
    foldHorner_acc_eval p rest_in.length ad tail hp
  have hBlen : Polynomial.eval p (b :: rest_in).length
      = Polynomial.eval p (rest_in.length + 1) := rfl
  obtain hr | ⟨bcont, hr⟩ :
      rFold rest_in.length ad tail = 0 ∨ ∃ bcont, rFold rest_in.length ad tail = bcont + 1 := by
    cases rFold rest_in.length ad tail with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨n, rfl⟩
  · rw [hr] at hup
    have hB1 : Polynomial.eval p (b :: rest_in).length = 1 := by rw [hBlen]; omega
    refine ⟨_, RunTo.seq hup (nonemptyPost_run_B1 rest_in.length scrapPre rest bit hscrap hbit), ?_⟩
    rw [hB1]
    exact postB1_tapeEquiv scrapPre.length (rest_in.length + 5) bit rest (b :: rest_in) hwall
  · rw [hr] at hup
    obtain ⟨gg, hgg⟩ : ∃ gg, scrapPre.length = gg + 1 := ⟨scrapPre.length - 1, by omega⟩
    have hB2 : Polynomial.eval p (b :: rest_in).length = bcont + 2 := by rw [hBlen]; omega
    refine ⟨_, RunTo.seq hup
      (nonemptyPost_run_B2 rest_in.length gg bcont scrapPre rest bit hscrap hbit hgg), ?_⟩
    rw [hB2]
    exact postPull_tapeEquiv gg bcont rest_in.length bit rest (b :: rest_in) hwall

/-- **Nonempty machine step bound (§4e/L1).** The full nonempty machine halt-accepts within
    `nonemptyMachineBound n ad tail` (shared upstream + common postlude bound), reaching a tape
    `TapeEquiv` to the budget tape. Mirrors `nonemptyMachine_run`; the per-branch postlude bounds
    are dominated by the common bound via `rFold ≥ bcont`, `scrapPreLengthBound ≥ |scrapPre| ≥ gg`. -/
theorem nonemptyMachine_runBounded (p : Polynomial) (b : PNP.Strings.Bit)
    (rest_in : List PNP.Strings.Bit) (ad : Nat) (tail : List Nat) (hp : p.reverse = (ad + 1) :: tail) :
    ∃ tf : Tape, RunBounded (nonemptyMachine ad tail) (initTape (b :: rest_in)) tf
        (nonemptyMachineBound rest_in.length ad tail) ∧
      TapeEquiv tf (budgetTapeFor (Polynomial.eval p (b :: rest_in).length) (b :: rest_in)) := by
  obtain ⟨scrapPre, rest, bit, hscrap, hbit, hwall, hlen1, hsplen, hup⟩ :=
    measureFoldUpstream_runBounded b rest_in ad tail
  have hacc : rFold rest_in.length ad tail + 1 = Polynomial.eval p (rest_in.length + 1) :=
    foldHorner_acc_eval p rest_in.length ad tail hp
  have hBlen : Polynomial.eval p (b :: rest_in).length
      = Polynomial.eval p (rest_in.length + 1) := rfl
  -- E and sp abbreviations for the common bound.
  obtain hr | ⟨bcont, hr⟩ :
      rFold rest_in.length ad tail = 0 ∨ ∃ bcont, rFold rest_in.length ad tail = bcont + 1 := by
    cases rFold rest_in.length ad tail with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨n, rfl⟩
  · rw [hr] at hup
    have hB1 : Polynomial.eval p (b :: rest_in).length = 1 := by rw [hBlen]; omega
    have hpost := nonemptyPost_runBounded_B1 rest_in.length scrapPre rest bit hscrap hbit
      (B := nonemptyPostBound rest_in.length ad tail) (by
        unfold nonemptyPostBound; omega)
    have hcomp := seq_runBounded_compose (measureFoldUpstream ad tail) nonemptyPost _ _ _ _ _ hup hpost
    refine ⟨_, hcomp, ?_⟩
    rw [hB1]
    exact postB1_tapeEquiv scrapPre.length (rest_in.length + 5) bit rest (b :: rest_in) hwall
  · rw [hr] at hup
    obtain ⟨gg, hgg⟩ : ∃ gg, scrapPre.length = gg + 1 := ⟨scrapPre.length - 1, by omega⟩
    have hB2 : Polynomial.eval p (b :: rest_in).length = bcont + 2 := by rw [hBlen]; omega
    have hquad : (bcont + 2) * (2 * gg + 9)
        ≤ (rFold rest_in.length ad tail + 2)
            * (2 * scrapPreLengthBound rest_in.length ad tail + 9) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hpost := nonemptyPost_runBounded_B2 rest_in.length gg bcont scrapPre rest bit hscrap hbit hgg
      (B := nonemptyPostBound rest_in.length ad tail) (by
        unfold nonemptyPostBound; omega)
    have hcomp := seq_runBounded_compose (measureFoldUpstream ad tail) nonemptyPost _ _ _ _ _ hup hpost
    refine ⟨_, hcomp, ?_⟩
    rw [hB2]
    exact postPull_tapeEquiv gg bcont rest_in.length bit rest (b :: rest_in) hwall

/-- **CLAUSE (a), FULLY DISCHARGED.** For every normalized polynomial `p`
    (`p.reverse = (ad+1) :: tail`) there is a SINGLE deterministic machine `Mb` that, on every
    input, reaches a tape `TapeEquiv` to `budgetTapeFor (eval p |input|) input`. `Mb` branches
    on the input head (empty vs nonempty) and, in the nonempty path, on the accumulator size
    (B=1 vs B≥2), via two `dispatchStart`s. -/
theorem measureBudget_all (p : Polynomial) (ad : Nat) (tail : List Nat)
    (hp : p.reverse = (ad + 1) :: tail) :
    ∃ (Nb : Nat) (Mb : TM Nb), ∀ input : BitString,
      ∃ tf : Tape, RunTo Mb (initTape input) tf ∧
        TapeEquiv tf (budgetTapeFor (Polynomial.eval p input.length) input) := by
  obtain ⟨Ne, Me, tfe, hMe_run, hMe_TE⟩ := measureBudget_empty p
  refine ⟨_, dispatchStart Me (nonemptyMachine ad tail), ?_⟩
  intro input
  cases input with
  | nil =>
      exact ⟨tfe, dispatchStart_runA Me (nonemptyMachine ad tail) (initTape ([] : BitString)) tfe
        rfl hMe_run, hMe_TE⟩
  | cons b rest_in =>
      obtain ⟨tf, hrun, hTE⟩ := nonemptyMachine_run p b rest_in ad tail hp
      refine ⟨tf, dispatchStart_runB Me (nonemptyMachine ad tail) (initTape (b :: rest_in)) tf
        ?_ hrun, hTE⟩
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- **Clause (a) step bound, normalized `p` (§4e/L1).** The unified machine
    `dispatchStart Me (nonemptyMachine ad tail)` halt-accepts within
    `1 + Be + nonemptyMachineBound (|input| - 1) ad tail` on EVERY input — the `dispatchStart`
    step (`+1`) plus the empty-machine constant `Be` (nil branch) or the nonempty bound (cons
    branch, where `|b::rest_in| - 1 = |rest_in|`). One clean bound dominates both branches. -/
theorem measureBudget_all_runBounded (p : Polynomial) (ad : Nat) (tail : List Nat)
    (hp : p.reverse = (ad + 1) :: tail) :
    ∃ (Nb : Nat) (Mb : TM Nb) (Be : Nat), ∀ input : BitString,
      ∃ tf : Tape, RunBounded Mb (initTape input) tf
          (1 + Be + nonemptyMachineBound (input.length - 1) ad tail) ∧
        TapeEquiv tf (budgetTapeFor (Polynomial.eval p input.length) input) := by
  obtain ⟨Ne, Me, tfe, hMe_run, hMe_TE⟩ := measureBudget_empty p
  obtain ⟨Be, hMe_rb⟩ := runTo_runBounded hMe_run
  refine ⟨_, dispatchStart Me (nonemptyMachine ad tail), Be, ?_⟩
  intro input
  cases input with
  | nil =>
      refine ⟨tfe, ?_, hMe_TE⟩
      have h := dispatchStart_runBounded_A Me (nonemptyMachine ad tail)
        (initTape ([] : BitString)) tfe rfl hMe_rb
      exact runBounded_mono (by omega) h
  | cons b rest_in =>
      obtain ⟨tf, hrun, hTE⟩ := nonemptyMachine_runBounded p b rest_in ad tail hp
      refine ⟨tf, ?_, hTE⟩
      have h := dispatchStart_runBounded_B Me (nonemptyMachine ad tail)
        (initTape (b :: rest_in)) tf (by cases b; exact Or.inl rfl; exact Or.inr rfl) hrun
      refine runBounded_mono ?_ h
      simp only [List.length_cons, Nat.add_sub_cancel]
      omega

-- ============================================================================
-- §4d NORMALIZATION: extend clause (a) from normalized `p` to ALL `p`.
-- Drop trailing-zero coeffs (leading zeros in `p.reverse`) — `eval`-invariant. The
-- leftover corner is the all-zero polynomial (`eval ≡ 0`), handled by `zeroMachine`.
-- ============================================================================

/-- Drop the leading zeros of a coefficient-reverse list (= trailing zeros of the poly). -/
def dropLeadZeros : List Nat → List Nat
  | [] => []
  | 0 :: rest => dropLeadZeros rest
  | (a + 1) :: rest => (a + 1) :: rest

/-- Leading zeros are no-ops for `accFold` from `0`. -/
theorem accFold_dropLeadZeros (n : Nat) (q : List Nat) :
    accFold n 0 q = accFold n 0 (dropLeadZeros q) := by
  induction q with
  | nil => rfl
  | cons c rest ih =>
      cases c with
      | zero =>
          show accFold n (0 * n + 0) rest = accFold n 0 (dropLeadZeros (0 :: rest))
          rw [show dropLeadZeros (0 :: rest) = dropLeadZeros rest from rfl, Nat.zero_mul, Nat.add_zero]
          exact ih
      | succ a => rfl

/-- The normalized reverse is empty (all-zero poly) or has a positive leading coeff. -/
theorem dropLeadZeros_dichotomy (q : List Nat) :
    dropLeadZeros q = [] ∨ ∃ a tail, dropLeadZeros q = (a + 1) :: tail := by
  induction q with
  | nil => exact Or.inl rfl
  | cons c rest ih =>
      cases c with
      | zero => rw [show dropLeadZeros (0 :: rest) = dropLeadZeros rest from rfl]; exact ih
      | succ a => exact Or.inr ⟨a, rest, rfl⟩

/-- Merge two adjacent blank runs in front of a (variable) remainder — unambiguous since
    `rest` is opaque. -/
theorem replicate_append_replicate_append (a b : Nat) (x : Symbol) (rest : List Symbol) :
    List.replicate a x ++ (List.replicate b x ++ rest) = List.replicate (a + b) x ++ rest := by
  rw [← List.append_assoc, List.replicate_append_replicate]

/-- **All-zero polynomial, nonempty input.** Lay `budgetTapeFor 0`: measure (reverses input),
    blank the head separator, walk to the master, erase it, return to position 0. -/
def zeroBudgetNonempty :=
  PNP.TM.seq measureN
    (PNP.TM.seq (writeAndHalt Symbol.blank Direction.stay)
      (PNP.TM.seq walkRightToMark
        (PNP.TM.seq eraseRightAll
          (PNP.TM.seq walkLeftToNonblank moveRightOnce))))

theorem zeroBudgetNonempty_run (b : PNP.Strings.Bit) (rest_in : List PNP.Strings.Bit) :
    RunTo zeroBudgetNonempty (initTape (b :: rest_in))
      { left := ((b :: rest_in).map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.blank,
        right := List.replicate (3 * rest_in.length + 5) Symbol.blank } := by
  obtain ⟨RInput, hRInput⟩ :
      ∃ R, ((b :: rest_in).map bitToSymbol).reverse = R := ⟨_, rfl⟩
  have hRI_ne : RInput ≠ [] := by rw [← hRInput]; simp
  obtain ⟨bit, tl, hbittl⟩ : ∃ bit tl, RInput = bit :: tl := by
    cases hc : RInput with
    | nil => exact absurd hc hRI_ne
    | cons a l => exact ⟨a, l, rfl⟩
  have hbit_ne : bit ≠ Symbol.blank := by
    have hmem : bit ∈ RInput := by rw [hbittl]; exact List.mem_cons_self ..
    rw [← hRInput, List.mem_reverse, List.mem_map] at hmem
    obtain ⟨b', _, hb'⟩ := hmem
    cases b' <;> simp [bitToSymbol] at hb' <;> simp [← hb']
  rw [hRInput, hbittl]
  -- measureN
  have hm := measureN_run b rest_in
  rw [hRInput] at hm
  -- s1: blank the head separator.
  have s1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      { left := RInput ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate (2 * (rest_in.length + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (rest_in.length + 1) Symbol.one }
      { left := RInput ++ [Symbol.mark], head := Symbol.blank,
        right := List.replicate (2 * (rest_in.length + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (rest_in.length + 1) Symbol.one } := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        { left := RInput ++ [Symbol.mark], head := Symbol.mark,
          right := List.replicate (2 * (rest_in.length + 1)) Symbol.blank ++
            Symbol.mark :: List.replicate (rest_in.length + 1) Symbol.one })
    simpa [applyMove, Tape.write] using h
  -- s2: walk right over the gap to the master's mark.
  have s2 : RunTo walkRightToMark
      { left := RInput ++ [Symbol.mark], head := Symbol.blank,
        right := List.replicate (2 * (rest_in.length + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (rest_in.length + 1) Symbol.one }
      { left := List.replicate (2 * (rest_in.length + 1) + 1) Symbol.blank ++ (RInput ++ [Symbol.mark]),
        head := Symbol.mark, right := List.replicate (rest_in.length + 1) Symbol.one } := by
    obtain ⟨N, hhalt, hrun⟩ := walkRightToMark_run (RInput ++ [Symbol.mark])
      (List.replicate (2 * (rest_in.length + 1)) Symbol.blank) Symbol.blank
      (List.replicate (rest_in.length + 1) Symbol.one) (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.reverse_replicate, replicate_blank_cons_eq] at hhalt
    exact ⟨N, hhalt, hrun⟩
  -- s3: erase the master block to trailing blanks.
  have s3 : RunTo eraseRightAll
      { left := List.replicate (2 * (rest_in.length + 1) + 1) Symbol.blank ++ (RInput ++ [Symbol.mark]),
        head := Symbol.mark, right := List.replicate (rest_in.length + 1) Symbol.one }
      { left := List.replicate (3 * rest_in.length + 5) Symbol.blank ++ (RInput ++ [Symbol.mark]),
        head := Symbol.blank, right := [] } := by
    have h := eraseRightAll_run
      (List.replicate (2 * (rest_in.length + 1) + 1) Symbol.blank ++ (RInput ++ [Symbol.mark]))
      (List.replicate (rest_in.length + 1) Symbol.one) Symbol.mark (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
    rw [List.length_replicate, replicate_append_replicate_append,
        show (rest_in.length + 1 + 1) + (2 * (rest_in.length + 1) + 1) = 3 * rest_in.length + 5
          from by omega] at h
    exact h
  -- s4: walk left over the blanks back onto the input's first reversed bit.
  have s4 : RunTo walkLeftToNonblank
      { left := List.replicate (3 * rest_in.length + 5) Symbol.blank ++ (RInput ++ [Symbol.mark]),
        head := Symbol.blank, right := [] }
      { left := tl ++ [Symbol.mark], head := bit,
        right := List.replicate (3 * rest_in.length + 6) Symbol.blank } := by
    obtain ⟨N, hhalt, hrun⟩ := walkLeftToNonblank_run [] (3 * rest_in.length + 5) bit
      (tl ++ [Symbol.mark]) hbit_ne
    rw [List.append_nil] at hhalt
    rw [show List.replicate (3 * rest_in.length + 5) Symbol.blank ++ [bit] ++ (tl ++ [Symbol.mark])
          = List.replicate (3 * rest_in.length + 5) Symbol.blank ++ (RInput ++ [Symbol.mark]) from by
          rw [hbittl, List.append_assoc]; rfl] at hhalt hrun
    exact ⟨N, hhalt, hrun⟩
  -- s5: step right onto the budget-0 head cell.
  have s5 : RunTo moveRightOnce
      { left := tl ++ [Symbol.mark], head := bit,
        right := List.replicate (3 * rest_in.length + 6) Symbol.blank }
      { left := bit :: (tl ++ [Symbol.mark]), head := Symbol.blank,
        right := List.replicate (3 * rest_in.length + 5) Symbol.blank } := by
    have heq : Tape.moveRight
          { left := tl ++ [Symbol.mark], head := bit,
            right := List.replicate (3 * rest_in.length + 6) Symbol.blank }
        = { left := bit :: (tl ++ [Symbol.mark]), head := Symbol.blank,
            right := List.replicate (3 * rest_in.length + 5) Symbol.blank } := by
      rw [show List.replicate (3 * rest_in.length + 6) Symbol.blank
            = Symbol.blank :: List.replicate (3 * rest_in.length + 5) Symbol.blank from rfl]
      simp [Tape.moveRight]
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      { left := tl ++ [Symbol.mark], head := bit,
        right := List.replicate (3 * rest_in.length + 6) Symbol.blank })
    rw [heq] at h; exact h
  exact RunTo.seq hm (RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 s5))))

/-- Step bound of `zeroBudgetNonempty`: `measureN` + a constant number of `O(n)` walks/erases. -/
def zeroBudgetNonemptyBound (n : Nat) : Nat :=
  measureNBound n + (1 + ((2 * n + 4) + ((n + 3) + ((3 * n + 7) + 1))))

/-- **`zeroBudgetNonempty` step bound (§4e/L1).** Mirrors `zeroBudgetNonempty_run` with the
    `measureN`/walk/erase `_runBounded` leaves; halt-accepts within `zeroBudgetNonemptyBound n`. -/
theorem zeroBudgetNonempty_runBounded (b : PNP.Strings.Bit) (rest_in : List PNP.Strings.Bit) :
    RunBounded zeroBudgetNonempty (initTape (b :: rest_in))
      { left := ((b :: rest_in).map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.blank,
        right := List.replicate (3 * rest_in.length + 5) Symbol.blank }
      (zeroBudgetNonemptyBound rest_in.length) := by
  obtain ⟨RInput, hRInput⟩ :
      ∃ R, ((b :: rest_in).map bitToSymbol).reverse = R := ⟨_, rfl⟩
  have hRI_ne : RInput ≠ [] := by rw [← hRInput]; simp
  obtain ⟨bit, tl, hbittl⟩ : ∃ bit tl, RInput = bit :: tl := by
    cases hc : RInput with
    | nil => exact absurd hc hRI_ne
    | cons a l => exact ⟨a, l, rfl⟩
  have hbit_ne : bit ≠ Symbol.blank := by
    have hmem : bit ∈ RInput := by rw [hbittl]; exact List.mem_cons_self ..
    rw [← hRInput, List.mem_reverse, List.mem_map] at hmem
    obtain ⟨b', _, hb'⟩ := hmem
    cases b' <;> simp [bitToSymbol] at hb' <;> simp [← hb']
  rw [hRInput, hbittl]
  have hm := measureN_runBounded b rest_in (B := measureNBound rest_in.length) (Nat.le_refl _)
  rw [hRInput] at hm
  have s1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := RInput ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate (2 * (rest_in.length + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (rest_in.length + 1) Symbol.one }
      { left := RInput ++ [Symbol.mark], head := Symbol.blank,
        right := List.replicate (2 * (rest_in.length + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (rest_in.length + 1) Symbol.one } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have s2 : RunBounded walkRightToMark
      { left := RInput ++ [Symbol.mark], head := Symbol.blank,
        right := List.replicate (2 * (rest_in.length + 1)) Symbol.blank ++
          Symbol.mark :: List.replicate (rest_in.length + 1) Symbol.one }
      { left := List.replicate (2 * (rest_in.length + 1) + 1) Symbol.blank ++ (RInput ++ [Symbol.mark]),
        head := Symbol.mark, right := List.replicate (rest_in.length + 1) Symbol.one }
      (2 * rest_in.length + 4) := by
    have h := walkRightToMark_runBounded (RInput ++ [Symbol.mark])
      (List.replicate (2 * (rest_in.length + 1)) Symbol.blank) Symbol.blank
      (List.replicate (rest_in.length + 1) Symbol.one) (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
      (B := 2 * rest_in.length + 4) (by simp [List.length_replicate]; omega)
    rw [List.reverse_replicate, replicate_blank_cons_eq] at h
    exact h
  have s3 : RunBounded eraseRightAll
      { left := List.replicate (2 * (rest_in.length + 1) + 1) Symbol.blank ++ (RInput ++ [Symbol.mark]),
        head := Symbol.mark, right := List.replicate (rest_in.length + 1) Symbol.one }
      { left := List.replicate (3 * rest_in.length + 5) Symbol.blank ++ (RInput ++ [Symbol.mark]),
        head := Symbol.blank, right := [] } (rest_in.length + 3) := by
    have h := eraseRightAll_runBounded
      (List.replicate (2 * (rest_in.length + 1) + 1) Symbol.blank ++ (RInput ++ [Symbol.mark]))
      (List.replicate (rest_in.length + 1) Symbol.one) Symbol.mark (by decide)
      (by intro s hs; rw [List.eq_of_mem_replicate hs]; decide)
      (B := rest_in.length + 3) (by simp [List.length_replicate])
    rw [List.length_replicate, replicate_append_replicate_append,
        show (rest_in.length + 1 + 1) + (2 * (rest_in.length + 1) + 1) = 3 * rest_in.length + 5
          from by omega] at h
    exact h
  have s4 : RunBounded walkLeftToNonblank
      { left := List.replicate (3 * rest_in.length + 5) Symbol.blank ++ (RInput ++ [Symbol.mark]),
        head := Symbol.blank, right := [] }
      { left := tl ++ [Symbol.mark], head := bit,
        right := List.replicate (3 * rest_in.length + 6) Symbol.blank } (3 * rest_in.length + 7) := by
    have h := walkLeftToNonblank_runBounded [] (3 * rest_in.length + 5) bit
      (tl ++ [Symbol.mark]) hbit_ne (B := 3 * rest_in.length + 7) (by omega)
    rw [List.append_nil] at h
    rw [show List.replicate (3 * rest_in.length + 5) Symbol.blank ++ [bit] ++ (tl ++ [Symbol.mark])
          = List.replicate (3 * rest_in.length + 5) Symbol.blank ++ (RInput ++ [Symbol.mark]) from by
          rw [hbittl, List.append_assoc]; rfl] at h
    exact h
  have s5 : RunBounded moveRightOnce
      { left := tl ++ [Symbol.mark], head := bit,
        right := List.replicate (3 * rest_in.length + 6) Symbol.blank }
      { left := bit :: (tl ++ [Symbol.mark]), head := Symbol.blank,
        right := List.replicate (3 * rest_in.length + 5) Symbol.blank } 1 := by
    have heq : Tape.moveRight
          { left := tl ++ [Symbol.mark], head := bit,
            right := List.replicate (3 * rest_in.length + 6) Symbol.blank }
        = { left := bit :: (tl ++ [Symbol.mark]), head := Symbol.blank,
            right := List.replicate (3 * rest_in.length + 5) Symbol.blank } := by
      rw [show List.replicate (3 * rest_in.length + 6) Symbol.blank
            = Symbol.blank :: List.replicate (3 * rest_in.length + 5) Symbol.blank from rfl]
      simp [Tape.moveRight]
    have h := moveRightOnce_runBounded
      { left := tl ++ [Symbol.mark], head := bit,
        right := List.replicate (3 * rest_in.length + 6) Symbol.blank } (Nat.le_refl 1)
    rw [heq] at h; exact h
  have hcomp := seq_runBounded_compose measureN _ _ _ _ _ _ hm
    (seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ _ _ s1
      (seq_runBounded_compose walkRightToMark _ _ _ _ _ _ s2
        (seq_runBounded_compose eraseRightAll _ _ _ _ _ _ s3
          (seq_runBounded_compose walkLeftToNonblank _ _ _ _ _ _ s4 s5))))
  exact runBounded_mono (by unfold zeroBudgetNonemptyBound; omega) hcomp

/-- The all-zero machine for ALL inputs: dispatch empty (`markPrelude`) vs nonempty. -/
def zeroMachine := dispatchStart markPrelude zeroBudgetNonempty

theorem zeroMachine_spec (input : BitString) :
    ∃ tf : Tape, RunTo zeroMachine (initTape input) tf ∧ TapeEquiv tf (budgetTapeFor 0 input) := by
  cases input with
  | nil =>
      exact ⟨budgetTapeFor 0 [], dispatchStart_runA markPrelude zeroBudgetNonempty
        (initTape ([] : BitString)) (budgetTapeFor 0 []) rfl emptyBudget_zero_run, TapeEquiv.refl _⟩
  | cons b rest_in =>
      refine ⟨_, dispatchStart_runB markPrelude zeroBudgetNonempty (initTape (b :: rest_in)) _
        (by cases b; exact Or.inl rfl; exact Or.inr rfl) (zeroBudgetNonempty_run b rest_in), ?_⟩
      refine ⟨rfl, ?_, ?_⟩
      · show ListEquiv (((b :: rest_in).map bitToSymbol).reverse ++ [Symbol.mark])
          (budgetTapeFor 0 (b :: rest_in)).left
        simp only [budgetTapeFor]; exact ListEquiv.refl _
      · show ListEquiv (List.replicate (3 * rest_in.length + 5) Symbol.blank)
          (budgetTapeFor 0 (b :: rest_in)).right
        simp only [budgetTapeFor]
        simpa using listEquiv_append_blanks ([] : List Symbol) (3 * rest_in.length + 5)

/-- **`zeroMachine` step bound (§4e/L1).** Mirrors `zeroMachine_spec`: dispatch `markPrelude`
    (empty, constant `Be`) vs `zeroBudgetNonempty` (cons, `zeroBudgetNonemptyBound |rest|`).
    One clean bound `1 + Be + zeroBudgetNonemptyBound (|input| - 1)` dominates both. -/
theorem zeroMachine_runBounded :
    ∃ Be : Nat, ∀ input : BitString, ∃ tf : Tape,
      RunBounded zeroMachine (initTape input) tf
        (1 + Be + zeroBudgetNonemptyBound (input.length - 1)) ∧
      TapeEquiv tf (budgetTapeFor 0 input) := by
  obtain ⟨Be0, hmp⟩ := runTo_runBounded emptyBudget_zero_run
  refine ⟨Be0, fun input => ?_⟩
  cases input with
  | nil =>
      refine ⟨budgetTapeFor 0 [], ?_, TapeEquiv.refl _⟩
      have h := dispatchStart_runBounded_A markPrelude zeroBudgetNonempty
        (initTape ([] : BitString)) (budgetTapeFor 0 []) rfl hmp
      exact runBounded_mono (by omega) h
  | cons b rest_in =>
      have h0 := dispatchStart_runBounded_B markPrelude zeroBudgetNonempty
        (initTape (b :: rest_in)) _ (by cases b; exact Or.inl rfl; exact Or.inr rfl)
        (zeroBudgetNonempty_runBounded b rest_in)
      have h : RunBounded zeroMachine (initTape (b :: rest_in))
          { left := ((b :: rest_in).map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.blank,
            right := List.replicate (3 * rest_in.length + 5) Symbol.blank }
          (1 + Be0 + zeroBudgetNonemptyBound ((b :: rest_in).length - 1)) := by
        refine runBounded_mono ?_ h0
        simp only [List.length_cons, Nat.add_sub_cancel]; omega
      refine ⟨_, h, ?_⟩
      refine ⟨rfl, ?_, ?_⟩
      · show ListEquiv (((b :: rest_in).map bitToSymbol).reverse ++ [Symbol.mark])
          (budgetTapeFor 0 (b :: rest_in)).left
        simp only [budgetTapeFor]; exact ListEquiv.refl _
      · show ListEquiv (List.replicate (3 * rest_in.length + 5) Symbol.blank)
          (budgetTapeFor 0 (b :: rest_in)).right
        simp only [budgetTapeFor]
        simpa using listEquiv_append_blanks ([] : List Symbol) (3 * rest_in.length + 5)

/-- **CLAUSE (a), FULLY GENERAL — every polynomial.** For ANY `p` there is a single machine
    `Mb` that, on every input, reaches a tape `TapeEquiv` to `budgetTapeFor (eval p |input|)
    input`. Normalizes `p` (drops trailing-zero coeffs); the all-zero corner uses `zeroMachine`,
    the rest uses `measureBudget_all`. -/
theorem measureBudget_general (p : Polynomial) :
    ∃ (Nb : Nat) (Mb : TM Nb), ∀ input : BitString,
      ∃ tf : Tape, RunTo Mb (initTape input) tf ∧
        TapeEquiv tf (budgetTapeFor (Polynomial.eval p input.length) input) := by
  rcases dropLeadZeros_dichotomy p.reverse with hnil | ⟨a, tail, hcons⟩
  · have hz : ∀ n, Polynomial.eval p n = 0 := by
      intro n; rw [eval_eq_accFold, accFold_dropLeadZeros, hnil]; rfl
    refine ⟨_, zeroMachine, fun input => ?_⟩
    obtain ⟨tf, hrun, hTE⟩ := zeroMachine_spec input
    refine ⟨tf, hrun, ?_⟩
    rw [hz input.length]; exact hTE
  · obtain ⟨Nb, Mb, hMb⟩ :=
      measureBudget_all (((a + 1) :: tail).reverse) a tail (by rw [List.reverse_reverse])
    refine ⟨Nb, Mb, fun input => ?_⟩
    obtain ⟨tf, hrun, hTE⟩ := hMb input
    refine ⟨tf, hrun, ?_⟩
    have heval : Polynomial.eval p input.length
        = Polynomial.eval (((a + 1) :: tail).reverse) input.length := by
      rw [eval_eq_accFold, eval_eq_accFold, List.reverse_reverse,
          accFold_dropLeadZeros _ p.reverse, hcons]
    rw [heval]; exact hTE

/-- **CLAUSE (a) step bound, FULLY GENERAL (§4e/L1).** For ANY `p` there is a single machine
    `Mb` and a Nat-valued bound function `Bnd : Nat → Nat` (a closed expression in `|input|`)
    with `RunBounded Mb (initTape input) tf (Bnd |input|)` and the budget `TapeEquiv` on EVERY
    input. The remaining work to discharge `measureMachine_polyBounded` is purely arithmetic:
    exhibit a `Polynomial pM` with `Bnd n ≤ Polynomial.eval pM n` for all `n`. -/
theorem measureBudget_general_runBounded (p : Polynomial) :
    ∃ (Nb : Nat) (Mb : TM Nb) (Bnd : Nat → Nat), ∀ input : BitString,
      ∃ tf : Tape, RunBounded Mb (initTape input) tf (Bnd input.length) ∧
        TapeEquiv tf (budgetTapeFor (Polynomial.eval p input.length) input) := by
  rcases dropLeadZeros_dichotomy p.reverse with hnil | ⟨a, tail, hcons⟩
  · have hz : ∀ n, Polynomial.eval p n = 0 := by
      intro n; rw [eval_eq_accFold, accFold_dropLeadZeros, hnil]; rfl
    obtain ⟨Be, hZ⟩ := zeroMachine_runBounded
    refine ⟨_, zeroMachine, fun n => 1 + Be + zeroBudgetNonemptyBound (n - 1), fun input => ?_⟩
    obtain ⟨tf, hrun, hTE⟩ := hZ input
    refine ⟨tf, hrun, ?_⟩
    rw [hz input.length]; exact hTE
  · obtain ⟨Nb, Mb, Be, hMb⟩ :=
      measureBudget_all_runBounded (((a + 1) :: tail).reverse) a tail (by rw [List.reverse_reverse])
    refine ⟨Nb, Mb, fun n => 1 + Be + nonemptyMachineBound (n - 1) a tail, fun input => ?_⟩
    obtain ⟨tf, hrun, hTE⟩ := hMb input
    refine ⟨tf, hrun, ?_⟩
    have heval : Polynomial.eval p input.length
        = Polynomial.eval (((a + 1) :: tail).reverse) input.length := by
      rw [eval_eq_accFold, eval_eq_accFold, List.reverse_reverse,
          accFold_dropLeadZeros _ p.reverse, hcons]
    rw [heval]; exact hTE

-- ============================================================================
-- §4e/L1 MAGNITUDE ANALYSIS: the Nat-valued bound functions are polynomially
-- dominated (`Polynomial.PolyDom`), so the per-input step bound `Bnd |input|`
-- of `measureBudget_general_runBounded` is `≤ Polynomial.eval pM |input|` —
-- the last fact needed to discharge `measureMachine_polyBounded`.
--
-- Each leaf bound is a polynomial in its arguments; the `repeat' first | …`
-- script discharges `PolyDom` by structurally splitting `+`/`*` down to the
-- `id`/`const`/parameter leaves (no nonlinear arithmetic / Mathlib needed).
-- ============================================================================

open Polynomial in
/-- Generic discharge tactic for a `PolyDom` goal whose body is built from `n`, the
    parameter function `r`, and constants via `+`/`*`. -/
theorem polyDom_measureNBound : PolyDom (fun n => measureNBound n) := by
  unfold measureNBound
  repeat' first
    | exact polyDom_id | exact polyDom_const _
    | apply polyDom_add | apply polyDom_mul

open Polynomial in
theorem polyDom_measurePreludeBound (ad : Nat) :
    PolyDom (fun n => measurePreludeBound (2 * n + 1) n ad) := by
  unfold measurePreludeBound
  repeat' first
    | exact polyDom_id | exact polyDom_const _
    | apply polyDom_add | apply polyDom_mul

open Polynomial in
/-- `hornerStageBound n (r n) ai` is `PolyDom` whenever the running accumulator `r` is. -/
theorem polyDom_hornerStageBound (ai : Nat) {r : Nat → Nat} (hr : PolyDom r) :
    PolyDom (fun n => hornerStageBound n (r n) ai) := by
  unfold hornerStageBound
  repeat' first
    | exact polyDom_id | exact hr | exact polyDom_const _
    | apply polyDom_add | apply polyDom_mul

open Polynomial in
/-- **`rFold n a tail` is `PolyDom`** — it is `eval (((a+1)::tail).reverse) (n+1) - 1`, a
    polynomial in `n+1`, hence (via `polyDom_shift`) a polynomial in `n`. -/
theorem polyDom_rFold (a : Nat) (tail : List Nat) : PolyDom (fun n => rFold n a tail) := by
  -- rFold n a tail + 1 = eval q (n+1) for q = ((a+1)::tail).reverse.
  have hq : ∀ n, rFold n a tail
      = Polynomial.eval (((a + 1) :: tail).reverse) (n + 1) - 1 := by
    intro n
    have h := foldHorner_acc_eval (((a + 1) :: tail).reverse) n a tail (by rw [List.reverse_reverse])
    omega
  refine polyDom_of_le (fun n => by rw [hq n]; exact Nat.sub_le _ 1) ?_
  exact polyDom_shift (polyDom_eval (((a + 1) :: tail).reverse))

open Polynomial in
/-- **`foldHornerBound n (r n) tail` is `PolyDom`** for any `PolyDom` running accumulator `r`.
    Induction on `tail`: the head stage is `polyDom_hornerStageBound`, the recursive call uses
    the updated (still `PolyDom`) accumulator `fun n => ai + (r n * (n+1) + n)`. -/
theorem polyDom_foldHornerBound :
    ∀ (tail : List Nat) {r : Nat → Nat}, PolyDom r →
      PolyDom (fun n => foldHornerBound n (r n) tail)
  | [], r, _ => by
      show PolyDom (fun _ => 1)
      exact polyDom_const 1
  | ai :: rest, r, hr => by
      show PolyDom (fun n => hornerStageBound n (r n) ai
        + foldHornerBound n (ai + (r n * (n + 1) + n)) rest)
      refine polyDom_add (polyDom_hornerStageBound ai hr) ?_
      refine polyDom_foldHornerBound rest ?_
      have h1 : PolyDom (fun n => r n * (n + 1)) :=
        polyDom_mul hr (polyDom_add polyDom_id (polyDom_const 1))
      exact polyDom_add (polyDom_const ai) (polyDom_add h1 polyDom_id)

open Polynomial in
/-- **`scrapPreLengthBound n a tail` is `PolyDom`** (`|tail|·(n + rFold + 4) + (3n+5)`). -/
theorem polyDom_scrapPreLengthBound (a : Nat) (tail : List Nat) :
    PolyDom (fun n => scrapPreLengthBound n a tail) := by
  unfold scrapPreLengthBound
  have hrF := polyDom_rFold a tail
  repeat' first
    | exact polyDom_id | exact hrF | exact polyDom_const _
    | apply polyDom_add | apply polyDom_mul

open Polynomial in
/-- **`measureFoldUpstreamBound n a tail` is `PolyDom`.** -/
theorem polyDom_measureFoldUpstreamBound (a : Nat) (tail : List Nat) :
    PolyDom (fun n => measureFoldUpstreamBound n a tail) := by
  unfold measureFoldUpstreamBound
  exact polyDom_add polyDom_measureNBound
    (polyDom_add (polyDom_measurePreludeBound a) (polyDom_foldHornerBound tail (polyDom_const a)))

open Polynomial in
/-- **`nonemptyPostBound n a tail` is `PolyDom`** (the quadratic `(rFold+2)·(2·scrap+9)`). -/
theorem polyDom_nonemptyPostBound (a : Nat) (tail : List Nat) :
    PolyDom (fun n => nonemptyPostBound n a tail) := by
  unfold nonemptyPostBound
  have hrF := polyDom_rFold a tail
  have hsp := polyDom_scrapPreLengthBound a tail
  refine polyDom_add (polyDom_add (polyDom_add (polyDom_add
    (polyDom_mul (polyDom_const 2) polyDom_id) (polyDom_mul (polyDom_const 4) hrF))
    (polyDom_mul (polyDom_const 3) hsp))
    (polyDom_mul (polyDom_add hrF (polyDom_const 2))
      (polyDom_add (polyDom_mul (polyDom_const 2) hsp) (polyDom_const 9))))
    (polyDom_const 43)

open Polynomial in
/-- **`nonemptyMachineBound n a tail` is `PolyDom`.** -/
theorem polyDom_nonemptyMachineBound (a : Nat) (tail : List Nat) :
    PolyDom (fun n => nonemptyMachineBound n a tail) := by
  unfold nonemptyMachineBound
  exact polyDom_add (polyDom_measureFoldUpstreamBound a tail) (polyDom_nonemptyPostBound a tail)

open Polynomial in
/-- **`zeroBudgetNonemptyBound n` is `PolyDom`.** -/
theorem polyDom_zeroBudgetNonemptyBound : PolyDom (fun n => zeroBudgetNonemptyBound n) := by
  unfold zeroBudgetNonemptyBound
  refine polyDom_add polyDom_measureNBound ?_
  repeat' first
    | exact polyDom_id | exact polyDom_const _
    | apply polyDom_add | apply polyDom_mul

/-- **§4e/L1 CAPSTONE — the measure machine is polynomial-step-bounded.** For ANY polynomial `p`
    there is a single machine `Mb` and a `Polynomial pM` with, on EVERY input, a `RunBounded`
    halt-accepting run within `eval pM |input|` steps reaching a tape `TapeEquiv` to
    `budgetTapeFor (eval p |input|) input`. This is exactly `measureMachine_polyBounded` — proven,
    no axiom: `measureBudget_general_runBounded`'s Nat bound is `PolyDom` (every component bound is
    a polynomial in `|input|`), so `runBounded_mono` lifts it to `eval pM`. -/
theorem measureMachine_polyBounded_proof (p : Polynomial) :
    ∃ (Nb : Nat) (Mb : TM Nb) (pM : Polynomial), ∀ input : BitString, ∃ tf : Tape,
      RunBounded Mb (initTape input) tf (Polynomial.eval pM input.length)
      ∧ TapeEquiv tf (budgetTapeFor (Polynomial.eval p input.length) input) := by
  rcases dropLeadZeros_dichotomy p.reverse with hnil | ⟨a, tail, hcons⟩
  · have hz : ∀ n, Polynomial.eval p n = 0 := by
      intro n; rw [eval_eq_accFold, accFold_dropLeadZeros, hnil]; rfl
    obtain ⟨Be, hZ⟩ := zeroMachine_runBounded
    obtain ⟨pM, hpM⟩ : Polynomial.PolyDom (fun n => 1 + Be + zeroBudgetNonemptyBound (n - 1)) :=
      Polynomial.polyDom_add (Polynomial.polyDom_const (1 + Be))
        (Polynomial.polyDom_pred polyDom_zeroBudgetNonemptyBound)
    refine ⟨_, zeroMachine, pM, fun input => ?_⟩
    obtain ⟨tf, hrun, hTE⟩ := hZ input
    refine ⟨tf, runBounded_mono (hpM input.length) hrun, ?_⟩
    rw [hz input.length]; exact hTE
  · obtain ⟨Nb, Mb, Be, hMb⟩ :=
      measureBudget_all_runBounded (((a + 1) :: tail).reverse) a tail (by rw [List.reverse_reverse])
    obtain ⟨pM, hpM⟩ : Polynomial.PolyDom (fun n => 1 + Be + nonemptyMachineBound (n - 1) a tail) :=
      Polynomial.polyDom_add (Polynomial.polyDom_const (1 + Be))
        (Polynomial.polyDom_pred (polyDom_nonemptyMachineBound a tail))
    refine ⟨Nb, Mb, pM, fun input => ?_⟩
    obtain ⟨tf, hrun, hTE⟩ := hMb input
    refine ⟨tf, runBounded_mono (hpM input.length) hrun, ?_⟩
    have heval : Polynomial.eval p input.length
        = Polynomial.eval (((a + 1) :: tail).reverse) input.length := by
      rw [eval_eq_accFold, eval_eq_accFold, List.reverse_reverse,
          accFold_dropLeadZeros _ p.reverse, hcons]
    rw [heval]; exact hTE

-- ============================================================================
-- §4e STEP BOUNDS (clause b) — toward `nPolyTime (boundedGuessCheck Mb tm)`.
--
-- Layered plan (see doc/plan/36_handoff.md):
--   L0 name the measure machine concretely (it is currently `∃ Mb`);
--   L1 a polynomial step bound `RunBounded Mb (initTape input) tf (q |input|)` — the bulk;
--   L2 bounded `nseq` path composition (this section's bridges);
--   L3 per-phase NTM bounds (guess / cleanup / verify);
--   L4 assemble into `nPolyTime`.
-- This section starts L2 with the deterministic→NTM accepting-path bridge.
-- ============================================================================

/-- **Deterministic step bound → NTM accepting-path bound (L1→L2 bridge).** A
    `RunBounded M (initTape input) tf B` (deterministic halt-accept in `≤ B` steps)
    lifts to a `B`-bounded accepting `reachIn` path of `TM.toNTM M` from its initial
    config. This is the form the outer `Mb` phase of `boundedGuessCheck` consumes via
    `nseq_reachAccept_of` (whose `h1` wants `∃ k, reachIn (toNTM Mb) (initConfig …) {accept,tf} k`).
    The accompanying bound `k ≤ B` is what makes the eventual path polynomial. -/
theorem runBounded_toNTM_initConfig_reachAccept {n : Nat} (M : TM n) (input : BitString)
    {tf : Tape} {B : Nat} (h : RunBounded M (initTape input) tf B) :
    ∃ k, k ≤ B ∧ NTM.reachIn (TM.toNTM M) (NTM.initConfig (TM.toNTM M) input)
      { state := MachineState.halted HaltState.accept, tape := tf } k := by
  obtain ⟨N, hN, hcfg, _⟩ := h
  exact ⟨N, hN, (reachIn_toNTM M _ _ N).mpr hcfg.symm⟩

/-- **Bounded left-phase to the redirect (L2).** The path-length-tracking variant of
    `reachIn_nseq_to_redirect`: the redirect path has length `≤ k`, the length of `M₁`'s
    accepting path. (Running steps map 1-1 into `nseq`; trailing halted no-ops only shorten.) -/
theorem reachIn_nseq_to_redirect_bounded {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (t : Tape) (k : Nat) :
    ∀ (c : Config n), (∃ q, c.state = MachineState.running q) →
      NTM.reachIn M₁ c { state := MachineState.halted HaltState.accept, tape := t } k →
      ∃ k', k' ≤ k ∧ NTM.reachIn (nseq M₁ M₂) (liftConfigLeft m c)
              { state := MachineState.running (liftFinRight n M₂.start), tape := t } k' := by
  induction k with
  | zero =>
      intro c hrun hreach
      obtain ⟨q, hq⟩ := hrun
      rw [show c = { state := MachineState.halted HaltState.accept, tape := t } from hreach.symm] at hq
      simp at hq
  | succ k ih =>
      intro c hrun hreach
      obtain ⟨c'', hreach'', hstep⟩ := hreach
      cases hcs : c''.state with
      | running q'' =>
          have hr1 := reachIn_nseq_left_running M₁ M₂ c k c'' hreach'' ⟨q'', hcs⟩
          have hstep' := stepRel_nseq_redirect M₁ M₂ (c := c'') ⟨q'', hcs⟩ rfl hstep
          exact ⟨k + 1, Nat.le_refl _, liftConfigLeft m c'', hr1, hstep'⟩
      | halted hh =>
          have heq : ({ state := MachineState.halted HaltState.accept, tape := t } : Config n) = c'' :=
            stepRel_halted M₁ ⟨hh, hcs⟩ hstep
          rw [← heq] at hreach''
          obtain ⟨k', hk'le, hr'⟩ := ih c hrun hreach''
          exact ⟨k', Nat.le_trans hk'le (Nat.le_succ k), hr'⟩

/-- **Bounded `nseq` composition (L2).** Path-length-tracking variant of `nseq_reachAccept_of`:
    if `M₁` accepts (leaving tape `t`) in `≤ b₁` steps from a running `c`, and `M₂` accepts from
    `{running M₂.start, t}` in `≤ b₂` steps, then `nseq M₁ M₂` accepts from `liftConfigLeft m c`
    in `≤ b₁ + b₂` steps. Nest 3× to bound `boundedGuessCheck`'s four phases. -/
theorem nseq_reachAccept_of_bounded {n m : Nat} (M₁ : NTM n) (M₂ : NTM m) (c : Config n) (t : Tape)
    (b₁ b₂ : Nat)
    (hc : ∃ q, c.state = MachineState.running q)
    (h1 : ∃ k, k ≤ b₁ ∧ NTM.reachIn M₁ c { state := MachineState.halted HaltState.accept, tape := t } k)
    (h2 : ∃ k cf, k ≤ b₂ ∧
            NTM.reachIn M₂ { state := MachineState.running M₂.start, tape := t } cf k ∧
            cf.state = MachineState.halted HaltState.accept) :
    ∃ k cf, k ≤ b₁ + b₂ ∧ NTM.reachIn (nseq M₁ M₂) (liftConfigLeft m c) cf k ∧
            cf.state = MachineState.halted HaltState.accept := by
  obtain ⟨k₁, hk₁le, hk₁⟩ := h1
  obtain ⟨k₂, cf, hk₂le, hk₂, hcf⟩ := h2
  obtain ⟨k', hk'le, hreach1⟩ := reachIn_nseq_to_redirect_bounded M₁ M₂ t k₁ c hc hk₁
  have hreach2 := reachIn_nseq_right M₁ M₂
    { state := MachineState.running M₂.start, tape := t } k₂ cf hk₂
  have hstart : liftConfigRight n { state := MachineState.running M₂.start, tape := t }
      = { state := MachineState.running (liftFinRight n M₂.start), tape := t } := by
    simp only [liftConfigRight, liftStateRight]
  rw [hstart] at hreach2
  exact ⟨k' + k₂, liftConfigRight n cf, by omega,
    reachIn_trans (nseq M₁ M₂) hreach1 hreach2, by
      simp only [liftConfigRight, hcf, liftStateRight]⟩

/-- **Generic-start `RunBounded` → NTM accepting-path bound (L2/L4).** Like
    `runBounded_toNTM_initConfig_reachAccept` but from an arbitrary start tape `t` (not necessarily
    `initTape input`) — the form the cleanup phase needs (it starts from the post-guess tape, not an
    initial config). -/
theorem runBounded_toNTM_reachAccept {n : Nat} (M : TM n) {t tf : Tape} {B : Nat}
    (h : RunBounded M t tf B) :
    ∃ k, k ≤ B ∧ NTM.reachIn (TM.toNTM M)
      { state := MachineState.running M.start, tape := t }
      { state := MachineState.halted HaltState.accept, tape := tf } k := by
  obtain ⟨N, hN, hcfg, _⟩ := h
  exact ⟨N, hN, (reachIn_toNTM M _ _ N).mpr hcfg.symm⟩

/-- **Bounded NTM-acceptance transport across `TapeEquiv` (L4).** The length-bounded analog of
    `nReachAccept_TapeEquiv` (forward): a `≤ b` accepting path from `⟨s, t₁⟩` transports to a `≤ b`
    accepting path from `⟨s, t₂⟩`. `reachIn_TapeEquiv` preserves the path length, so the bound is
    kept. Used at the `Mb`-output boundary (`tf ↔ budgetTapeFor B input`). -/
theorem nReachAccept_TapeEquiv_bounded {n : Nat} (ntm : NTM n) (s : MachineState n)
    {t₁ t₂ : Tape} (ht : TapeEquiv t₁ t₂) {b : Nat}
    (h : ∃ k cf, k ≤ b ∧ NTM.reachIn ntm { state := s, tape := t₁ } cf k ∧
          cf.state = MachineState.halted HaltState.accept) :
    ∃ k cf, k ≤ b ∧ NTM.reachIn ntm { state := s, tape := t₂ } cf k ∧
          cf.state = MachineState.halted HaltState.accept := by
  obtain ⟨k, cf, hkb, hr, hacc⟩ := h
  obtain ⟨cf', hr', hst, _⟩ := reachIn_TapeEquiv ntm s ht cf k hr
  exact ⟨k, cf', hkb, hr', by rw [← hst]; exact hacc⟩

/-- **Verify-phase bound (L3).** A poly-time verifier that accepts `y` has an accepting
    `toNTM` path of length `≤ eval q |y|`. The accept is visible exactly at the halt step
    `eval q |y|`: if it accepts earlier, acceptance persists (`steps_accept_mono`); if it
    halts first (`haltsIn`), the halted config is fixed so the later accept reflects back. -/
theorem polyTime_accepts_reachBounded {n : Nat} (tm : TM n) (q : Polynomial)
    (htime : timeComplexity tm (Polynomial.eval q)) (y : BitString) (hacc : accepts tm y) :
    ∃ k cf, k ≤ Polynomial.eval q y.length ∧
      NTM.reachIn (TM.toNTM tm) (NTM.initConfig (TM.toNTM tm) y) cf k ∧
      cf.state = MachineState.halted HaltState.accept := by
  have hhalt : Config.IsHalted
      (steps tm (initConfig tm y) (Polynomial.eval q y.length)) := htime y
  obtain ⟨k, hk⟩ := hacc
  have hstateB : (steps tm (initConfig tm y) (Polynomial.eval q y.length)).state
      = MachineState.halted HaltState.accept := by
    rcases Nat.lt_or_ge k (Polynomial.eval q y.length) with hlt | hge
    · exact steps_accept_mono tm (initConfig tm y) (Nat.le_of_lt hlt) hk
    · obtain ⟨d, rfl⟩ : ∃ d, k = Polynomial.eval q y.length + d := ⟨k - Polynomial.eval q y.length, by omega⟩
      rw [steps_add, steps_halted_fixed tm _ hhalt d] at hk
      exact hk
  exact ⟨Polynomial.eval q y.length, steps tm (initConfig tm y) (Polynomial.eval q y.length),
    Nat.le_refl _, (reachIn_toNTM tm _ _ _).mpr rfl, hstateB⟩

/-- **`eraseRightMarks` step bound (L3 cleanup leaf).** The sweep erasing `r` budget marks (head +
    `r` on the right) halt-accepts in exactly `r + 2` steps, so `RunBounded … B` for any `B ≥ r+2`.
    Built straight from `RunBounded`'s existential at `N = r + 2` (the exact halt time established by
    `eraseRightMarks_run`); defeq handles `eraseRightMarks.start = ⟨0,_⟩`. -/
theorem eraseRightMarks_runBounded (r : Nat) (L : List Symbol) {B : Nat} (hB : r + 2 ≤ B) :
    RunBounded eraseRightMarks
      { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark }
      { left := List.replicate (r + 1) Symbol.blank ++ L, head := Symbol.blank, right := [] } B := by
  have hr : steps eraseRightMarks
      { state := MachineState.running ⟨0, by omega⟩,
        tape := { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark } } r
      = { state := MachineState.running ⟨0, by omega⟩,
          tape := { left := List.replicate r Symbol.blank ++ L, head := Symbol.mark, right := [] } } := by
    have := eraseRightMarks_config_at r L r (Nat.le_refl r)
    simpa using this
  have hrp1 : steps eraseRightMarks
      { state := MachineState.running ⟨0, by omega⟩,
        tape := { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark } } (r + 1)
      = { state := MachineState.running ⟨0, by omega⟩,
          tape := { left := List.replicate (r + 1) Symbol.blank ++ L, head := Symbol.blank, right := [] } } := by
    rw [steps_succ, hr, step_eraseRightMarks_mark _ rfl]
    simp [Tape.write, Tape.moveRight, List.replicate_succ]
  -- Build the `RunBounded` existential at the exact halt time `N = r + 2`, proving the config
  -- facts in `⟨0,_⟩`-form (matching the step lemmas) and closing by `exact` (defeq reconciles
  -- `eraseRightMarks.start ≡ ⟨0,_⟩`, which `rw` on the goal would not).
  have hcfg : steps eraseRightMarks
      { state := MachineState.running ⟨0, by omega⟩,
        tape := { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark } } (r + 2)
      = { state := MachineState.halted HaltState.accept,
          tape := { left := List.replicate (r + 1) Symbol.blank ++ L, head := Symbol.blank, right := [] } } := by
    rw [show r + 2 = (r + 1) + 1 from rfl, steps_succ, hrp1, step_eraseRightMarks_blank _ rfl]
  have hrun : ∀ i < r + 2, ∃ q, (steps eraseRightMarks
      { state := MachineState.running ⟨0, by omega⟩,
        tape := { left := L, head := Symbol.mark, right := List.replicate r Symbol.mark } } i).state
        = MachineState.running q := by
    intro i hi
    rcases Nat.lt_or_ge i (r + 1) with hlt | hge
    · rw [eraseRightMarks_config_at r L i (by omega)]; exact ⟨_, rfl⟩
    · obtain rfl : i = r + 1 := by omega
      rw [hrp1]; exact ⟨_, rfl⟩
  exact ⟨r + 2, hB, hcfg, hrun⟩

/-- **`moveRightErase` step bound (L3 cleanup).** `seq moveRightOnce eraseRightMarks` from
    `⟨X, blank, mark^r⟩` halt-accepts in `≤ r + 2` steps (step right onto the budget block, then
    erase its `r` marks). Mirrors `moveRightErase_run` with `seq_runBounded_compose`. -/
theorem moveRightErase_runBounded (r : Nat) (X : List Symbol) {B : Nat} (hB : r + 2 ≤ B) :
    RunBounded (seq moveRightOnce eraseRightMarks)
      { left := X, head := Symbol.blank, right := List.replicate r Symbol.mark }
      { left := List.replicate (r + 1) Symbol.blank ++ X, head := Symbol.blank, right := [] } B := by
  cases r with
  | zero =>
      have hMove : RunBounded moveRightOnce
          { left := X, head := Symbol.blank, right := [] }
          { left := Symbol.blank :: X, head := Symbol.blank, right := [] } 1 :=
        runBounded_of_step moveRightOnce _ _ 1
          ((step_moveRightOnce _).trans (congrArg
            (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
            (by simp [Tape.moveRight]))) (Nat.le_refl 1)
      have hErase : RunBounded eraseRightMarks
          { left := Symbol.blank :: X, head := Symbol.blank, right := [] }
          { left := Symbol.blank :: X, head := Symbol.blank, right := [] } 1 :=
        runBounded_of_step eraseRightMarks _ _ 1
          (step_eraseRightMarks_blank _ rfl) (Nat.le_refl 1)
      have hcomp := seq_runBounded_compose moveRightOnce eraseRightMarks _ _ _ 1 1 hMove hErase
      exact runBounded_mono hB (by simpa using hcomp)
  | succ r' =>
      have hMove : RunBounded moveRightOnce
          { left := X, head := Symbol.blank, right := List.replicate (r' + 1) Symbol.mark }
          { left := Symbol.blank :: X, head := Symbol.mark, right := List.replicate r' Symbol.mark } 1 :=
        runBounded_of_step moveRightOnce _ _ 1
          ((step_moveRightOnce _).trans (congrArg
            (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
            (by simp [Tape.moveRight, List.replicate_succ]))) (Nat.le_refl 1)
      have hErase := eraseRightMarks_runBounded r' (Symbol.blank :: X) (Nat.le_refl (r' + 2))
      have hcomp := seq_runBounded_compose moveRightOnce eraseRightMarks _ _ _ 1 (r' + 2) hMove hErase
      rw [replicate_blank_cons_eq (r' + 1) X] at hcomp
      exact runBounded_mono hB (by simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hcomp)

/-- **`postlude` step bound (L3 cleanup).** From `⟨content.reverse ++ [mark], blank, []⟩`
    (`content = s₀ :: ss`, mark-free) it halt-accepts in `≤ |ss| + 5` steps: walk left to the
    sentinel mark (`|content| + 2`), blank it (1), step right onto position 0 (1). Mirrors
    `postlude_run` with `seq_runBounded_compose`. -/
theorem postlude_runBounded (s₀ : Symbol) (ss : List Symbol)
    (h_no_mark : ∀ s ∈ (s₀ :: ss), s ≠ Symbol.mark) {B : Nat} (hB : ss.length + 5 ≤ B) :
    RunBounded postlude
      { left := (s₀ :: ss).reverse ++ [Symbol.mark], head := Symbol.blank, right := [] }
      { left := [Symbol.blank], head := s₀, right := ss ++ [Symbol.blank] } B := by
  have h_pre : ∀ s ∈ (s₀ :: ss).reverse, s ≠ Symbol.mark :=
    fun s hs => h_no_mark s (List.mem_reverse.mp hs)
  have hWalk : RunBounded walkLeftToMark
      { left := (s₀ :: ss).reverse ++ [Symbol.mark], head := Symbol.blank, right := [] }
      { left := [], head := Symbol.mark, right := (s₀ :: ss) ++ [Symbol.blank] }
      ((s₀ :: ss).reverse.length + 2) := by
    have h := walkLeftToMark_runBounded (s₀ :: ss).reverse [] Symbol.blank []
      (by simp) h_pre (Nat.le_refl _)
    rw [List.reverse_reverse] at h
    simpa using h
  have hErase : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      { left := [], head := Symbol.mark, right := (s₀ :: ss) ++ [Symbol.blank] }
      { left := [], head := Symbol.blank, right := (s₀ :: ss) ++ [Symbol.blank] } 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have hMove : RunBounded moveRightOnce
      { left := [], head := Symbol.blank, right := (s₀ :: ss) ++ [Symbol.blank] }
      { left := [Symbol.blank], head := s₀, right := ss ++ [Symbol.blank] } 1 :=
    runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by simp [Tape.moveRight]))) (Nat.le_refl 1)
  have hInner := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) moveRightOnce
    _ _ _ 1 1 hErase hMove
  have hAll := seq_runBounded_compose walkLeftToMark
    (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce)
    _ _ _ ((s₀ :: ss).reverse.length + 2) (1 + 1) hWalk hInner
  refine runBounded_mono ?_ hAll
  simp only [List.length_reverse, List.length_cons]; omega

/-- **`cleanupReposition` step bound (L3 cleanup, capstone).** From the post-guess tape
    `⟨content.reverse ++ [mark], blank, mark^r⟩` (content mark-free) it halt-accepts in
    `≤ |content| + 2r + 7` steps at a tape `TapeEquiv` to `symInitTape content`. Mirrors
    `cleanupReposition_run` (`moveRightErase` then `postlude`) with `seq_runBounded_compose`.
    For the verifier path `content = (input ++ cert) bit-syms`, `r = m - |cert|`, both poly. -/
theorem cleanupReposition_runBounded (content : List Symbol) (r : Nat)
    (h_no_mark : ∀ s ∈ content, s ≠ Symbol.mark) {B : Nat}
    (hB : content.length + 2 * r + 7 ≤ B) :
    ∃ tout, RunBounded cleanupReposition
        { left := content.reverse ++ [Symbol.mark], head := Symbol.blank,
          right := List.replicate r Symbol.mark } tout B
      ∧ TapeEquiv tout (symInitTape content) := by
  have hME := moveRightErase_runBounded r (content.reverse ++ [Symbol.mark]) (Nat.le_refl (r + 2))
  obtain ⟨s₀, ss, hpad⟩ :
      ∃ s₀ ss, content ++ List.replicate (r + 1) Symbol.blank = s₀ :: ss := by
    cases content with
    | nil => exact ⟨Symbol.blank, List.replicate r Symbol.blank, by
        rw [List.nil_append, List.replicate_succ]⟩
    | cons c cs => exact ⟨c, cs ++ List.replicate (r + 1) Symbol.blank, rfl⟩
  have hss : ss.length = content.length + r := by
    have hlen := congrArg List.length hpad
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
    omega
  have hnm : ∀ s ∈ content ++ List.replicate (r + 1) Symbol.blank, s ≠ Symbol.mark := by
    intro s hs
    rw [List.mem_append] at hs
    rcases hs with hs | hs
    · exact h_no_mark s hs
    · rw [List.eq_of_mem_replicate hs]; decide
  have hPost := postlude_runBounded s₀ ss (by rw [← hpad]; exact hnm) (Nat.le_refl (ss.length + 5))
  have htin_eq : (s₀ :: ss).reverse ++ [Symbol.mark]
      = List.replicate (r + 1) Symbol.blank ++ (content.reverse ++ [Symbol.mark]) := by
    rw [← hpad, List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [htin_eq] at hPost
  have hcomp := seq_runBounded_compose (seq moveRightOnce eraseRightMarks) postlude
    _ _ _ (r + 2) (ss.length + 5) hME hPost
  refine ⟨_, runBounded_mono ?_ hcomp, ?_⟩
  · rw [hss]; omega
  · have key := symInitTape_append_blanks content (r + 1)
    rw [hpad] at key
    exact TapeEquiv.trans (layoutFinal_TapeEquiv s₀ ss) key

/-- **Bounded forward path (L4 core).** The step-counted analog of `boundedGuessCheck_accepts_of`
    (canonical `mark^m` budget, `B = m+1`): given a `RunBounded` measure machine, a fitting
    certificate, and a poly-time verifier, `boundedGuessCheck Mb tm` has an accepting path of length
    `≤ bM + ((|cert|+1) + ((|content|+2r+7) + eval q |input++cert|))` (`content = (input++cert)`
    bit-syms, `r = m - |cert|`). Mirrors the four-phase chain with the bounded composition tools. -/
theorem boundedGuessCheck_reachBounded {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input : BitString) (m : Nat) (tf : Tape) (bM : Nat)
    (hMbB : RunBounded Mb (initTape input) tf bM)
    (hTEb : TapeEquiv tf
      { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate m Symbol.mark })
    (cert : BitString) (hfit : cert.length ≤ m + 1)
    (q : Polynomial) (htime : timeComplexity tm (Polynomial.eval q))
    (hacc : accepts tm (input ++ cert)) :
    ∃ k cf, k ≤ bM + ((cert.length + 1)
          + ((((input ++ cert).map bitToSymbol).length + 2 * (m - cert.length) + 7)
            + Polynomial.eval q (input ++ cert).length))
        ∧ NTM.reachIn (boundedGuessCheck Mb tm) (NTM.initConfig (boundedGuessCheck Mb tm) input) cf k
        ∧ cf.state = MachineState.halted HaltState.accept := by
  -- Post-guess tape closed form (same as `boundedGuessCheck_accepts_of`).
  have hpg : (writeBitsRight cert
        { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
          right := List.replicate m Symbol.mark }).write Symbol.blank
      = { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
          head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } := by
    rw [writeBitsRight_mark_block cert ((input.map bitToSymbol).reverse ++ [Symbol.mark]) m hfit]
    congr 1
    rw [List.map_append, List.reverse_append, List.append_assoc]
  have hmarkfree : ∀ s ∈ (input ++ cert).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs
    rw [List.mem_map] at hs
    obtain ⟨b, _, rfl⟩ := hs
    cases b <;> decide
  -- Phase 3 (cleanup) BOUNDED.
  obtain ⟨tout, hRunCleanB, hTE⟩ :=
    cleanupReposition_runBounded ((input ++ cert).map bitToSymbol) (m - cert.length)
      hmarkfree (Nat.le_refl _)
  have hTapeEq : TapeEquiv tout (initTape (input ++ cert)) := by
    rw [← symInitTape_map (input ++ cert)]; exact hTE
  -- Phase 4 (verify) BOUNDED: bounded path from the canonical init config, transported to `tout`.
  have hVerifyB : ∃ k cf, k ≤ Polynomial.eval q (input ++ cert).length ∧
      NTM.reachIn (TM.toNTM tm)
        { state := MachineState.running tm.start, tape := tout } cf k ∧
      cf.state = MachineState.halted HaltState.accept :=
    nReachAccept_TapeEquiv_bounded (TM.toNTM tm) (MachineState.running tm.start) hTapeEq.symm
      (polyTime_accepts_reachBounded tm q htime (input ++ cert) hacc)
  -- Phase 3 as a bounded `reachIn`.
  have hCleanB : ∃ k, k ≤ ((input ++ cert).map bitToSymbol).length + 2 * (m - cert.length) + 7 ∧
      NTM.reachIn (TM.toNTM cleanupReposition)
        { state := MachineState.running cleanupReposition.start,
          tape := { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                    head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
        { state := MachineState.halted HaltState.accept, tape := tout } k :=
    runBounded_toNTM_reachAccept cleanupReposition hRunCleanB
  -- Phase 2 (guess) BOUNDED (exact length `cert.length + 1`).
  have hGuessB : ∃ k, k ≤ cert.length + 1 ∧ NTM.reachIn ntmGuessBounded
      { state := MachineState.running 0,
        tape := { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                  right := List.replicate m Symbol.mark } }
      { state := MachineState.halted HaltState.accept,
        tape := { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                  head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
      k := by
    have h := nReachAccept_ntmGuessBounded cert
      ((input.map bitToSymbol).reverse ++ [Symbol.mark]) [] m hfit
    rw [List.append_nil] at h
    rw [hpg] at h
    exact ⟨cert.length + 1, Nat.le_refl _, h⟩
  -- Phase 1 (measure) BOUNDED.
  have hMeasureB : ∃ k, k ≤ bM ∧ NTM.reachIn (TM.toNTM Mb) (NTM.initConfig (TM.toNTM Mb) input)
      { state := MachineState.halted HaltState.accept, tape := tf } k :=
    runBounded_toNTM_initConfig_reachAccept Mb input hMbB
  -- Chain the four phases (inner → outer) with bounds.
  have hRest2B := nseq_reachAccept_of_bounded (TM.toNTM cleanupReposition) (TM.toNTM tm)
    { state := MachineState.running cleanupReposition.start,
      tape := { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
    tout _ _ ⟨_, rfl⟩ hCleanB hVerifyB
  have hRest1B := nseq_reachAccept_of_bounded ntmGuessBounded
    (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
    { state := MachineState.running 0,
      tape := { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                right := List.replicate m Symbol.mark } }
    { left := ((input ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
      head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark }
    _ _ ⟨_, rfl⟩ hGuessB hRest2B
  -- Transport the rest's bounded run from the canonical budget tape back to `Mb`'s output `tf`.
  replace hRest1B := nReachAccept_TapeEquiv_bounded _ _ hTEb.symm hRest1B
  have hTop := nseq_reachAccept_of_bounded (TM.toNTM Mb)
    (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
    (NTM.initConfig (TM.toNTM Mb) input) tf _ _ ⟨_, rfl⟩ hMeasureB hRest1B
  exact hTop

/-- **Bounded forward path, B=0 corner (L4).** The step-counted analog of the `←` direction of
    `boundedGuessCheck_accepts_iff_zero`: with the blank budget tape `budgetTapeFor 0 input`, the
    guess halts immediately (empty cert), so the accepting path has length
    `≤ bM + (1 + ((|content|+7) + eval q |input|))`. -/
theorem boundedGuessCheck_reachBounded_zero {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input : BitString) (tf : Tape) (bM : Nat)
    (hMbB : RunBounded Mb (initTape input) tf bM)
    (hTEb : TapeEquiv tf (budgetTapeFor 0 input))
    (q : Polynomial) (htime : timeComplexity tm (Polynomial.eval q))
    (hacc : accepts tm (input ++ [])) :
    ∃ k cf, k ≤ bM + (1 + ((((input ++ ([] : BitString)).map bitToSymbol).length + 2 * 0 + 7)
              + Polynomial.eval q (input ++ ([] : BitString)).length))
        ∧ NTM.reachIn (boundedGuessCheck Mb tm) (NTM.initConfig (boundedGuessCheck Mb tm) input) cf k
        ∧ cf.state = MachineState.halted HaltState.accept := by
  have hmarkfree : ∀ s ∈ (input ++ ([] : BitString)).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨b, _, rfl⟩ := hs; cases b <;> decide
  obtain ⟨tout, hRunCleanB, hTE⟩ :=
    cleanupReposition_runBounded ((input ++ []).map bitToSymbol) 0 hmarkfree (Nat.le_refl _)
  have hTapeEq : TapeEquiv tout (initTape (input ++ [])) := by
    rw [← symInitTape_map (input ++ [])]; exact hTE
  have hpgt : (budgetTapeFor 0 input)
      = { left := ((input ++ []).map bitToSymbol).reverse ++ [Symbol.mark],
          head := Symbol.blank, right := List.replicate 0 Symbol.mark } := by
    simp [budgetTapeFor]
  have hGuessB : ∃ k, k ≤ 1 ∧ NTM.reachIn ntmGuessBounded
      { state := MachineState.running 0, tape := budgetTapeFor 0 input }
      { state := MachineState.halted HaltState.accept, tape := budgetTapeFor 0 input } k := by
    refine ⟨1, Nat.le_refl _, ?_⟩
    have := (reachIn_one ntmGuessBounded _ _).mpr
      (stepRel_ntmGuessBounded_halt (budgetTapeFor 0 input))
    simpa [budgetTapeFor, Tape.write] using this
  have hCleanB : ∃ k, k ≤ ((input ++ []).map bitToSymbol).length + 2 * 0 + 7 ∧
      NTM.reachIn (TM.toNTM cleanupReposition)
        { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 input }
        { state := MachineState.halted HaltState.accept, tape := tout } k := by
    obtain ⟨k, hkle, hr⟩ := runBounded_toNTM_reachAccept cleanupReposition hRunCleanB
    refine ⟨k, hkle, ?_⟩
    rw [hpgt]; exact hr
  have hVerifyB : ∃ k cf, k ≤ Polynomial.eval q (input ++ ([] : BitString)).length ∧
      NTM.reachIn (TM.toNTM tm) { state := MachineState.running tm.start, tape := tout } cf k ∧
      cf.state = MachineState.halted HaltState.accept :=
    nReachAccept_TapeEquiv_bounded (TM.toNTM tm) (MachineState.running tm.start) hTapeEq.symm
      (polyTime_accepts_reachBounded tm q htime (input ++ []) hacc)
  have hMeasureB : ∃ k, k ≤ bM ∧ NTM.reachIn (TM.toNTM Mb) (NTM.initConfig (TM.toNTM Mb) input)
      { state := MachineState.halted HaltState.accept, tape := tf } k :=
    runBounded_toNTM_initConfig_reachAccept Mb input hMbB
  have hRest2B := nseq_reachAccept_of_bounded (TM.toNTM cleanupReposition) (TM.toNTM tm)
    { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 input }
    tout _ _ ⟨_, rfl⟩ hCleanB hVerifyB
  have hRest1B := nseq_reachAccept_of_bounded ntmGuessBounded
    (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
    { state := MachineState.running 0, tape := budgetTapeFor 0 input }
    (budgetTapeFor 0 input) _ _ ⟨_, rfl⟩ hGuessB hRest2B
  replace hRest1B := nReachAccept_TapeEquiv_bounded _ _ hTEb.symm hRest1B
  have hTop := nseq_reachAccept_of_bounded (TM.toNTM Mb)
    (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
    (NTM.initConfig (TM.toNTM Mb) input) tf _ _ ⟨_, rfl⟩ hMeasureB hRest1B
  exact hTop

/-- **`eval` is monotone in its argument (L4 poly bound).** Nat-coefficient polynomials are
    monotone, so a longer effective length only increases the bound (used to bound
    `eval q |input++cert|` by `eval q (n + B)` etc.). -/
theorem eval_mono_arg (q : Polynomial) {a b : Nat} (h : a ≤ b) :
    Polynomial.eval q a ≤ Polynomial.eval q b := by
  induction q with
  | nil => exact Nat.le_refl 0
  | cons c rest ih =>
      show c + a * Polynomial.eval rest a ≤ c + b * Polynomial.eval rest b
      have hmul : a * Polynomial.eval rest a ≤ b * Polynomial.eval rest b :=
        Nat.mul_le_mul h ih
      omega

/-- **Conditional clause (b) — `nPolyTime` reduced to a measure-machine bound (L4 capstone).**
    If `Mb` lays `budgetTapeFor (eval p n) input` within `eval pM n` steps (`RunBounded` + the
    clause-(a) `TapeEquiv`), and `tm` is poly-time, then `boundedGuessCheck Mb tm` runs in
    polynomial time. Reduces all of clause (b) to L1 (discharging the `hMb` hypothesis). The witness
    polynomial covers `eval pM n + n + 4·eval p n + 8 + eval q (n + eval p n)`. -/
theorem clauseB_of_measureBound {Nb N : Nat} (Mb : TM Nb) (tm : TM N) (p pM q : Polynomial)
    (htime : timeComplexity tm (Polynomial.eval q))
    (hMb : ∀ input : BitString, ∃ tf, RunBounded Mb (initTape input) tf
              (Polynomial.eval pM input.length)
            ∧ TapeEquiv tf (budgetTapeFor (Polynomial.eval p input.length) input)) :
    nPolyTime (boundedGuessCheck Mb tm) := by
  refine ⟨Polynomial.add pM (Polynomial.add [0, 1]
      (Polynomial.add (Polynomial.add p (Polynomial.add p (Polynomial.add p p)))
        (Polynomial.add [8] (Polynomial.compose q (Polynomial.add [0, 1] p))))), ?_⟩
  intro input hAcc
  obtain ⟨tf, hRunB, hTEbudget⟩ := hMb input
  have hRunTo : RunTo Mb (initTape input) tf := runBounded_to_run hRunB
  obtain ⟨cert, hcertlen, hcertacc⟩ :=
    (boundedGuessCheck_accepts_iff_exact Mb tm input (Polynomial.eval p input.length) tf
      hRunTo hTEbudget).mp hAcc
  -- Closed value of the witness polynomial at `n = |input|`.
  have e01 : Polynomial.eval [0, 1] input.length = input.length := by
    show 0 + input.length * (1 + input.length * 0) = input.length
    simp
  have e8 : Polynomial.eval [8] input.length = 8 := by
    show 8 + input.length * 0 = 8
    simp
  have hpTot : Polynomial.eval (Polynomial.add pM (Polynomial.add [0, 1]
        (Polynomial.add (Polynomial.add p (Polynomial.add p (Polynomial.add p p)))
          (Polynomial.add [8] (Polynomial.compose q (Polynomial.add [0, 1] p)))))) input.length
      = Polynomial.eval pM input.length + input.length
        + 4 * Polynomial.eval p input.length + 8
        + Polynomial.eval q (input.length + Polynomial.eval p input.length) := by
    simp only [Polynomial.eval_add, Polynomial.eval_compose, e01, e8]
    omega
  -- Monotonicity: the verifier bound at the true length is `≤` the bound at `n + eval p n`.
  rcases Nat.eq_zero_or_pos (Polynomial.eval p input.length) with hB0 | hBpos
  · -- B = 0: empty certificate.
    rw [hB0] at hTEbudget hcertlen
    obtain rfl : cert = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hcertlen)
    obtain ⟨k, cf, hk, hreach, hcfacc⟩ :=
      boundedGuessCheck_reachBounded_zero Mb tm input tf _ hRunB hTEbudget q htime hcertacc
    refine ⟨k, cf, hreach, hcfacc, Nat.le_trans hk ?_⟩
    rw [hpTot]
    have hlen : ((input ++ ([] : BitString)).map bitToSymbol).length = input.length := by
      simp
    have hqlen : ((input ++ ([] : BitString)) : BitString).length = input.length := by
      simp
    have hmono : Polynomial.eval q input.length
        ≤ Polynomial.eval q (input.length + Polynomial.eval p input.length) :=
      eval_mono_arg q (Nat.le_add_right _ _)
    rw [hlen, hqlen]; omega
  · -- B = m + 1.
    obtain ⟨m, hm⟩ : ∃ m, Polynomial.eval p input.length = m + 1 :=
      ⟨Polynomial.eval p input.length - 1, by omega⟩
    have hTEb' : TapeEquiv tf
        { left := (input.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
          right := List.replicate m Symbol.mark } := by
      rw [hm] at hTEbudget; simpa [budgetTapeFor] using hTEbudget
    have hcertlen' : cert.length ≤ m + 1 := by rw [← hm]; exact hcertlen
    obtain ⟨k, cf, hk, hreach, hcfacc⟩ :=
      boundedGuessCheck_reachBounded Mb tm input m tf _ hRunB hTEb' cert hcertlen' q htime hcertacc
    refine ⟨k, cf, hreach, hcfacc, Nat.le_trans hk ?_⟩
    rw [hpTot]
    have hlen : ((input ++ cert).map bitToSymbol).length = input.length + cert.length := by
      rw [List.length_map, List.length_append]
    have hqlen : (input ++ cert).length = input.length + cert.length := List.length_append
    have hmono : Polynomial.eval q (input.length + cert.length)
        ≤ Polynomial.eval q (input.length + Polynomial.eval p input.length) :=
      eval_mono_arg q (by rw [hm]; omega)
    rw [hlen, hqlen]; omega

end PNP.Complexity
