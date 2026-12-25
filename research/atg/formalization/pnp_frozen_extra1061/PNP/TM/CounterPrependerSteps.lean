import PNP.TM.Combinators
import PNP.Complexity.Polynomial
open PNP.TM PNP.Strings PNP.Complexity

/-!
# Step-count bounds for `counterPrependerCore` (WTF Wave 2, item 10b)

This file mirrors the run-form library of `PNP.TM.Combinators` with a
*step-bounded* variant `RunBounded M t tfin B`, which is the existing run-form
(`∃ N, steps … N = ⟨accept, tfin⟩ ∧ ∀ i<N, running`) PLUS the bound `N ≤ B`.

The goal is `counterPrependerCore_steps_le`: the halt time of
`counterPrependerCore c` on `x` is bounded by a fixed degree-4 polynomial in
`c + |x|`. This is the load-bearing fact for discharging the step-count clause
of the `smn_TM_exists` axiom (see `doc/plan/WTF/24_step_count_plan.md`).

All bounds are *coarse* — we never need the exact count, only a degree-correct
polynomial upper bound.
-/

namespace PNP.TM

/-- **Step-bounded run-form.** `RunBounded M t tfin B` says `M`, started on tape
    `t` in its initial running state, halt-accepts at some step `N ≤ B` with
    final tape `tfin`, running at every earlier step. It is the existing run-form
    augmented with the explicit bound `N ≤ B`. -/
def RunBounded {n : Nat} (M : TM n) (t tfin : Tape) (B : Nat) : Prop :=
  ∃ N, N ≤ B ∧
    steps M ⟨MachineState.running M.start, t⟩ N = ⟨MachineState.halted HaltState.accept, tfin⟩ ∧
    (∀ i < N, ∃ q, (steps M ⟨MachineState.running M.start, t⟩ i).state = MachineState.running q)

/-- Enlarging the bound preserves `RunBounded`. -/
theorem runBounded_mono {n : Nat} {M : TM n} {t tfin : Tape} {B B' : Nat}
    (hB : B ≤ B') : RunBounded M t tfin B → RunBounded M t tfin B' := by
  rintro ⟨N, hN, hcfg, hrun⟩
  exact ⟨N, Nat.le_trans hN hB, hcfg, hrun⟩

/-- The underlying (unbounded) run-form, forgetting the bound. -/
theorem runBounded_to_run {n : Nat} {M : TM n} {t tfin : Tape} {B : Nat}
    (h : RunBounded M t tfin B) :
    ∃ N, steps M ⟨MachineState.running M.start, t⟩ N
          = ⟨MachineState.halted HaltState.accept, tfin⟩
        ∧ (∀ i < N, ∃ q, (steps M ⟨MachineState.running M.start, t⟩ i).state
          = MachineState.running q) := by
  obtain ⟨N, _, hcfg, hrun⟩ := h
  exact ⟨N, hcfg, hrun⟩

/-- **Leaf packaging** (mirror of `run_of_parts`). Package the explicit-count
    `(acceptsAt, tape_at, running)` triple at a known step count `K` into a
    `RunBounded` with any bound `B ≥ K`. -/
theorem runBounded_of_parts {n : Nat} (M : TM n) (t : Tape) (K : Nat) (tfin : Tape) (B : Nat)
    (hs : (steps M ⟨MachineState.running M.start, t⟩ K).state = MachineState.halted HaltState.accept)
    (ht : (steps M ⟨MachineState.running M.start, t⟩ K).tape = tfin)
    (hr : ∀ i < K, ∃ q, (steps M ⟨MachineState.running M.start, t⟩ i).state = MachineState.running q)
    (hK : K ≤ B) :
    RunBounded M t tfin B :=
  ⟨K, hK, by rw [show steps M ⟨MachineState.running M.start, t⟩ K
        = ⟨(steps M ⟨MachineState.running M.start, t⟩ K).state,
            (steps M ⟨MachineState.running M.start, t⟩ K).tape⟩ from rfl, hs, ht], hr⟩

/-- **One-step packaging** (mirror of `run_of_step`). -/
theorem runBounded_of_step {n : Nat} (M : TM n) (t tout : Tape) (B : Nat)
    (hstep : step M ⟨MachineState.running M.start, t⟩ = ⟨MachineState.halted HaltState.accept, tout⟩)
    (hB : 1 ≤ B) :
    RunBounded M t tout B :=
  ⟨1, hB, hstep, fun i hi => ⟨M.start, by cases i with | zero => rfl | succ n => omega⟩⟩

/-- A halted configuration is fixed by any number of further steps. -/
theorem steps_halted_fixed {n : Nat} (M : TM n) (c : Config n) (h : c.IsHalted) :
    ∀ j, steps M c j = c := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [steps_succ, ih, halted_stays h]

/-- Acceptance persists: if `M` accepts at step `K`, it is accepting at every
    later step `B ≥ K`. -/
theorem steps_accept_mono {n : Nat} (M : TM n) (c : Config n) {K B : Nat} (hKB : K ≤ B)
    (h : (steps M c K).state = MachineState.halted HaltState.accept) :
    (steps M c B).state = MachineState.halted HaltState.accept := by
  obtain ⟨d, rfl⟩ : ∃ d, B = K + d := ⟨B - K, by omega⟩
  rw [steps_add, steps_halted_fixed M (steps M c K) ⟨HaltState.accept, h⟩ d, h]

/-- **Universal leaf converter.** Turn an existing run-form into a `RunBounded`
    given a separate proof that `M` is accepting at step `B`. The hidden halt
    time `N` of the run-form satisfies `N ≤ B` because it is running for all
    `i < N`, so it cannot exceed the (already-halted) step `B`. -/
theorem runBounded_of_run_halted {n : Nat} (M : TM n) (t tfin : Tape) (B : Nat)
    (hrun : ∃ N, steps M ⟨MachineState.running M.start, t⟩ N
              = ⟨MachineState.halted HaltState.accept, tfin⟩
            ∧ (∀ i < N, ∃ q, (steps M ⟨MachineState.running M.start, t⟩ i).state
              = MachineState.running q))
    (hhalt : (steps M ⟨MachineState.running M.start, t⟩ B).state
              = MachineState.halted HaltState.accept) :
    RunBounded M t tfin B := by
  obtain ⟨N, hcfg, hr⟩ := hrun
  refine ⟨N, ?_, hcfg, hr⟩
  rcases Nat.lt_or_ge B N with hlt | hge
  · obtain ⟨q, hq⟩ := hr B hlt
    rw [hq] at hhalt
    exact absurd hhalt (by simp)
  · exact hge

/-- **Run-count vs bound** (uniqueness corollary). If `M` from `t` halt-accepts
    at step `A` running throughout, and there is *any* `RunBounded M t tfin' B`,
    then `A ≤ B` — the actual halt time is unique, so it can't exceed the
    bounded one. Used to bound a loop body's exact halt time (from its `_run'`
    lemma) by its `RunBounded` bound. -/
theorem run_count_le_runBounded {n : Nat} (M : TM n) {t tfin' : Tape} {B A : Nat}
    (hRB : RunBounded M t tfin' B)
    (hA_acc : (steps M ⟨MachineState.running M.start, t⟩ A).state
      = MachineState.halted HaltState.accept)
    (hA_run : ∀ i < A, ∃ q, (steps M ⟨MachineState.running M.start, t⟩ i).state
      = MachineState.running q) :
    A ≤ B := by
  obtain ⟨N', hN', hcfg', _⟩ := hRB
  rcases Nat.lt_or_ge N' A with hlt | hge
  · obtain ⟨q, hq⟩ := hA_run N' hlt
    rw [show (steps M ⟨MachineState.running M.start, t⟩ N').state
          = MachineState.halted HaltState.accept from congrArg Config.state hcfg'] at hq
    exact absurd hq (by simp)
  · exact Nat.le_trans hge hN'

/-- `cb` is a prefix of `processedCb gaps fgap cb` (it only prepends), so its
    length never exceeds the processed counter's. -/
theorem processedCb_length_ge (gaps : List (List Symbol)) (fgap cb : List Symbol) :
    cb.length ≤ (processedCb gaps fgap cb).length := by
  rw [processedCb_eq, List.length_append]; omega

/-- **Sequential composition** (mirror of `seq_run_compose`, with the bound
    `B₁ + B₂`). The composite halt time is `N₁ + N₂ ≤ B₁ + B₂`. -/
theorem seq_runBounded_compose {n m : Nat} (M₁ : TM n) (M₂ : TM m) (t tmid tfin : Tape)
    (B₁ B₂ : Nat)
    (h1 : RunBounded M₁ t tmid B₁) (h2 : RunBounded M₂ tmid tfin B₂) :
    RunBounded (seq M₁ M₂) t tfin (B₁ + B₂) := by
  obtain ⟨N, hN, hcfg, hrun⟩ := h1
  obtain ⟨K, hK, hKcfg, hKrun⟩ := h2
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hcfg; simp at hcfg
    | succ j => exact ⟨j, rfl⟩
  have hchain := steps_seq_chain_full M₁ M₂ t tmid tfin j K
    (fun i hi => hrun i (by omega))
    (congrArg Config.state hcfg)
    (congrArg Config.tape hcfg)
    (congrArg Config.state hKcfg)
    (congrArg Config.tape hKcfg)
    hKrun
  exact ⟨j + 1 + K, by omega, hchain.1, fun i hi => hchain.2 i (by omega)⟩

-- ============================================================================
-- Loop step-count: the generic `loop_with_exit` halting framework
--
-- `loop_with_exit_continues`  — the macro-iteration core: after `K` accepting
--   body iterations the loop is back at `body.start` on the `K`-th tape.
-- `loop_with_exit_runBounded` — accept-only `RunBounded` (continues + one
--   exit-clause step). The brick for the `runtimePad` loop family (`tallyCertM`,
--   `padBothLoop`, `padCleanup`) in the forward-NP poly-time `B_pre` chain.
-- `loop_with_exit_rejectBounded` — the reject-termination mirror (continues +
--   a final body-reject iteration). Needed for the driver loop's `B_loop`
--   halting bound (poly-time covers accept OR reject).
-- ============================================================================

/-- A per-iteration "continue" descriptor: from `t`, the body halt-accepts within
    `B_body` steps leaving `t'`, running throughout and never triggering the exit
    clause (`running body.start` reading `exit_sym`). -/
def LoopContinue {n : Nat} (body : TM n) (exit_sym : Symbol) (B_body : Nat) (t t' : Tape) : Prop :=
  ∃ N, N ≤ B_body ∧
    steps body ⟨MachineState.running body.start, t⟩ N
      = ⟨MachineState.halted HaltState.accept, t'⟩ ∧
    (∀ i < N, ∃ q, (steps body ⟨MachineState.running body.start, t⟩ i).state
      = MachineState.running q) ∧
    (∀ i < N, ¬ ((steps body ⟨MachineState.running body.start, t⟩ i).state
        = MachineState.running body.start ∧
      (steps body ⟨MachineState.running body.start, t⟩ i).tape.read = exit_sym))

/-- **The macro-iteration core.** If every iteration `k < K` is a `LoopContinue`
    from `T k` to `T (k+1)`, then `loop_with_exit body exit_sym` runs from
    `T 0` back to `body.start` on tape `T K` within `K · B_body` steps, running
    throughout. (No exit/reject yet — this is the shared prefix of both the
    accept and reject terminations.) -/
theorem loop_with_exit_continues {n : Nat} (body : TM n) (exit_sym : Symbol)
    (K B_body : Nat) (T : Nat → Tape)
    (h_iter : ∀ k, k < K → LoopContinue body exit_sym B_body (T k) (T (k + 1))) :
    ∃ S, S ≤ K * B_body ∧
      steps (loop_with_exit body exit_sym) ⟨MachineState.running body.start, T 0⟩ S
        = ⟨MachineState.running body.start, T K⟩ ∧
      (∀ a < S, ∃ q, (steps (loop_with_exit body exit_sym)
          ⟨MachineState.running body.start, T 0⟩ a).state = MachineState.running q) := by
  induction K generalizing T with
  | zero => exact ⟨0, by omega, rfl, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ K' ih =>
      obtain ⟨N, hN, hcfg, hrun, hnoexit⟩ := h_iter 0 (Nat.succ_pos K')
      obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
        cases N with
        | zero => rw [steps_zero] at hcfg; simp at hcfg
        | succ j => exact ⟨j, rfl⟩
      -- The loop mirrors the body's accepting run, then redirects to `body.start`
      -- on tape `T 1`, ready for the next iteration.
      have hmacro : steps (loop_with_exit body exit_sym)
          ⟨MachineState.running body.start, T 0⟩ (j + 1)
          = ⟨MachineState.running body.start, T 1⟩ := by
        rw [loop_with_exit_runs_body_then_loops body exit_sym
            ⟨MachineState.running body.start, T 0⟩ j
            (fun i hi => hrun i (by omega))
            (fun i hi => hnoexit i (by omega))
            (by rw [hcfg])]
        congr 1
        exact congrArg Config.tape hcfg
      obtain ⟨S', hS', hScfg, hSrun⟩ := ih (fun k => T (k + 1))
        (fun k hk => h_iter (k + 1) (by omega))
      refine ⟨(j + 1) + S', ?_, ?_, ?_⟩
      · have h3 : (K' + 1) * B_body = K' * B_body + B_body := by rw [Nat.succ_mul]
        omega
      · show steps (loop_with_exit body exit_sym)
            ⟨MachineState.running body.start, T 0⟩ ((j + 1) + S')
            = ⟨MachineState.running body.start, T (K' + 1)⟩
        rw [steps_add, hmacro]
        exact hScfg
      · intro a ha
        rcases Nat.lt_or_ge a (j + 1) with hlt | hge
        · have hmatch := steps_loop_with_exit_match body exit_sym
            ⟨MachineState.running body.start, T 0⟩ a
            (fun i' hi' => hrun i' (by omega))
            (fun i' hi' => hnoexit i' (by omega))
          show ∃ q, (steps (loop_with_exit body exit_sym)
              ⟨MachineState.running body.start, T 0⟩ a).state = MachineState.running q
          rw [hmatch]
          exact hrun a hlt
        · obtain ⟨a', rfl⟩ : ∃ a', a = (j + 1) + a' := ⟨a - (j + 1), by omega⟩
          show ∃ q, (steps (loop_with_exit body exit_sym)
              ⟨MachineState.running body.start, T 0⟩ ((j + 1) + a')).state
              = MachineState.running q
          rw [steps_add, hmacro]
          exact hSrun a' (by omega)

/-- **`loop_with_exit` accept-only step-count.** Given a family of
    inter-iteration tapes `T : Nat → Tape` with `T 0` the loop entry and `T K`
    the exit tape, where every iteration `k < K` is a `LoopContinue` and the exit
    tape `T K` reads `exit_sym`, the loop halt-accepts from `T 0` leaving `T K`
    within `K · B_body + 1` steps. -/
theorem loop_with_exit_runBounded {n : Nat} (body : TM n) (exit_sym : Symbol)
    (K B_body : Nat) (T : Nat → Tape)
    (h_iter : ∀ k, k < K → LoopContinue body exit_sym B_body (T k) (T (k + 1)))
    (h_exit : (T K).read = exit_sym) :
    RunBounded (loop_with_exit body exit_sym) (T 0) (T K) (K * B_body + 1) := by
  obtain ⟨S, hS, hScfg, hSrun⟩ := loop_with_exit_continues body exit_sym K B_body T h_iter
  refine ⟨S + 1, by omega, ?_, ?_⟩
  · show steps (loop_with_exit body exit_sym)
        ⟨MachineState.running body.start, T 0⟩ (S + 1)
        = ⟨MachineState.halted HaltState.accept, T K⟩
    rw [steps_add, hScfg, steps_succ, steps_zero]
    exact step_loop_with_exit_exit body exit_sym (T K) h_exit
  · intro a ha
    rcases Nat.lt_or_ge a S with hlt | hge
    · exact hSrun a hlt
    · obtain rfl : a = S := by omega
      show ∃ q, (steps (loop_with_exit body exit_sym)
          ⟨MachineState.running body.start, T 0⟩ a).state = MachineState.running q
      rw [hScfg]
      exact ⟨body.start, rfl⟩

/-- **`loop_with_exit` reject step-count.** Given `k` accepting `LoopContinue`
    iterations from `T 0` to `T k`, followed by a final iteration from `T k`
    where the body halt-REJECTS within `M ≤ B_body` steps (running throughout,
    no premature exit), the loop halt-rejects from `T 0` leaving `tfin` within
    `k · B_body + B_body` steps, running throughout. The reject mirror of
    `loop_with_exit_runBounded`. -/
theorem loop_with_exit_rejectBounded {n : Nat} (body : TM n) (exit_sym : Symbol)
    (k B_body M : Nat) (T : Nat → Tape) (tfin : Tape)
    (h_iter : ∀ i, i < k → LoopContinue body exit_sym B_body (T i) (T (i + 1)))
    (hM : M ≤ B_body)
    (h_rej : steps body ⟨MachineState.running body.start, T k⟩ M
      = ⟨MachineState.halted HaltState.reject, tfin⟩)
    (h_rej_run : ∀ a < M, ∃ q, (steps body ⟨MachineState.running body.start, T k⟩ a).state
      = MachineState.running q)
    (h_rej_noexit : ∀ a < M, ¬ ((steps body ⟨MachineState.running body.start, T k⟩ a).state
        = MachineState.running body.start ∧
      (steps body ⟨MachineState.running body.start, T k⟩ a).tape.read = exit_sym)) :
    ∃ S, S ≤ k * B_body + B_body ∧
      steps (loop_with_exit body exit_sym) ⟨MachineState.running body.start, T 0⟩ S
        = ⟨MachineState.halted HaltState.reject, tfin⟩ ∧
      (∀ a < S, ∃ q, (steps (loop_with_exit body exit_sym)
          ⟨MachineState.running body.start, T 0⟩ a).state = MachineState.running q) := by
  obtain ⟨S, hS, hScfg, hSrun⟩ := loop_with_exit_continues body exit_sym k B_body T h_iter
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := by
    cases M with
    | zero => rw [steps_zero] at h_rej; simp at h_rej
    | succ m => exact ⟨m, rfl⟩
  obtain ⟨qm, hqm⟩ := h_rej_run m (by omega)
  -- The body's transition at step `m` rejects (so it is not halt-accept).
  have h_tr_reject :
      (body.transition qm (steps body ⟨MachineState.running body.start, T k⟩ m).tape.read).nextState
        = MachineState.halted HaltState.reject := by
    have h := congrArg Config.state h_rej
    rw [steps_succ] at h
    unfold step at h
    rw [hqm] at h
    exact h
  have h_nonacc :
      (body.transition qm (steps body ⟨MachineState.running body.start, T k⟩ m).tape.read).nextState
        ≠ MachineState.halted HaltState.accept := by
    rw [h_tr_reject]; intro hc; simp at hc
  -- The loop mirrors the body for the first `m` steps of the rejecting iteration.
  have hmatch_m := steps_loop_with_exit_match body exit_sym
    ⟨MachineState.running body.start, T k⟩ m
    (fun a ha => h_rej_run a (by omega)) (fun a ha => h_rej_noexit a (by omega))
  have h_noexit_cfg : ¬ (qm = body.start ∧
      (steps body ⟨MachineState.running body.start, T k⟩ m).tape.read = exit_sym) := by
    intro ⟨hq, hr⟩; exact h_rej_noexit m (by omega) ⟨by rw [hqm, hq], hr⟩
  have hstep_reject : steps (loop_with_exit body exit_sym)
      ⟨MachineState.running body.start, T k⟩ (m + 1)
      = ⟨MachineState.halted HaltState.reject, tfin⟩ := by
    rw [steps_succ, hmatch_m,
      step_loop_with_exit_match body exit_sym
        (steps body ⟨MachineState.running body.start, T k⟩ m) qm hqm h_noexit_cfg h_nonacc,
      ← steps_succ]
    exact h_rej
  refine ⟨S + (m + 1), by omega, ?_, ?_⟩
  · rw [steps_add, hScfg]; exact hstep_reject
  · intro a ha
    rcases Nat.lt_or_ge a S with hlt | hge
    · exact hSrun a hlt
    · obtain ⟨a', rfl⟩ : ∃ a', a = S + a' := ⟨a - S, by omega⟩
      show ∃ q, (steps (loop_with_exit body exit_sym)
          ⟨MachineState.running body.start, T 0⟩ (S + a')).state = MachineState.running q
      rw [steps_add, hScfg,
        steps_loop_with_exit_match body exit_sym ⟨MachineState.running body.start, T k⟩ a'
          (fun b hb => h_rej_run b (by omega)) (fun b hb => h_rej_noexit b (by omega))]
      exact h_rej_run a' (by omega)

-- ============================================================================
-- Leaf bounds (§3) — `runBounded_of_parts` wrappers over the existing `_run`
-- component lemmas (`*_acceptsAt` / `*_tape_at` / `*_running_at`).
-- ============================================================================

theorem walkLeftToMark_runBounded (pre right : List Symbol) (h : Symbol) (rest : List Symbol)
    (h_h : h ≠ Symbol.mark) (h_pre : ∀ s ∈ pre, s ≠ Symbol.mark) {B : Nat}
    (hB : pre.length + 2 ≤ B) :
    RunBounded walkLeftToMark
      ⟨pre ++ Symbol.mark :: rest, h, right⟩
      ⟨rest, Symbol.mark, pre.reverse ++ h :: right⟩ B :=
  runBounded_of_parts walkLeftToMark _ (pre.length + 2) _ B
    (walkLeftToMark_acceptsAt pre right h rest h_h h_pre)
    (walkLeftToMark_tape_at pre right h rest h_h h_pre)
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToMark_running_at i right pre h rest h_h h_pre (by omega)⟩)
    hB

theorem walkRightToMark_runBounded (left pre : List Symbol) (h : Symbol) (rest : List Symbol)
    (h_h : h ≠ Symbol.mark) (h_pre : ∀ s ∈ pre, s ≠ Symbol.mark) {B : Nat}
    (hB : pre.length + 2 ≤ B) :
    RunBounded walkRightToMark
      ⟨left, h, pre ++ Symbol.mark :: rest⟩
      ⟨pre.reverse ++ h :: left, Symbol.mark, rest⟩ B :=
  runBounded_of_parts walkRightToMark _ (pre.length + 2) _ B
    (walkRightToMark_acceptsAt pre left h rest h_h h_pre)
    (walkRightToMark_tape_at pre left h rest h_h h_pre)
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToMark_running_at i left pre h rest h_h h_pre (by omega)⟩)
    hB

theorem walkLeftToBlank_runBounded (left right : List Symbol) (h : Symbol)
    (h_h : h ≠ Symbol.blank) (h_left : ∀ s ∈ left, s ≠ Symbol.blank) {B : Nat}
    (hB : left.length + 2 ≤ B) :
    RunBounded walkLeftToBlank
      ⟨left, h, right⟩
      ⟨[], Symbol.blank, left.reverse ++ [h] ++ right⟩ B :=
  runBounded_of_parts walkLeftToBlank _ (left.length + 2) _ B
    (walkLeftToBlank_acceptsAt left h_h h_left)
    (walkLeftToBlank_tape_at left h_h h_left)
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToBlank_running_at i left right h h_h h_left (by omega)⟩)
    hB

theorem walkRightToOne_runBounded (pre left : List Symbol) (h stop : Symbol) (rest : List Symbol)
    (h_h : h = Symbol.blank ∨ h = Symbol.zero)
    (h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero)
    (h_stop : stop = Symbol.one ∨ stop = Symbol.mark) {B : Nat}
    (hB : pre.length + 2 ≤ B) :
    RunBounded walkRightToOne
      ⟨left, h, pre ++ stop :: rest⟩
      ⟨pre.reverse ++ h :: left, stop, rest⟩ B :=
  runBounded_of_parts walkRightToOne _ (pre.length + 2) _ B
    (walkRightToOne_acceptsAt pre left h stop rest h_h h_pre h_stop)
    (walkRightToOne_tape_at pre left h stop rest h_h h_pre h_stop)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkRightToOne_running_at i left pre h stop rest h_h h_pre h_stop (by omega)⟩)
    hB

theorem walkLeftToNonblank_runBounded (right : List Symbol) (K : Nat) (fnb : Symbol) (rest : List Symbol)
    (h_fnb : fnb ≠ Symbol.blank) {B : Nat} (hB : K + 2 ≤ B) :
    RunBounded walkLeftToNonblank
      ⟨List.replicate K Symbol.blank ++ [fnb] ++ rest, Symbol.blank, right⟩
      ⟨rest, fnb, List.replicate (K + 1) Symbol.blank ++ right⟩ B :=
  runBounded_of_parts walkLeftToNonblank _ (K + 2) _ B
    (walkLeftToNonblank_acceptsAt K fnb rest h_fnb)
    (walkLeftToNonblank_tape_at K fnb rest h_fnb)
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToNonblank_running_at i right K fnb rest h_fnb (by omega)⟩)
    hB

/-- `prependKZeros 1`: a 2-step machine (preserve head, move left, write a zero). -/
theorem prependKZeros_one_runBounded (L : List Symbol) (h : Symbol) (R : List Symbol)
    {B : Nat} (hB : 2 ≤ B) :
    RunBounded (prependKZeros 1) ⟨L, h, R⟩ ⟨L.tail, Symbol.zero, h :: R⟩ B := by
  have h2 : steps (prependKZeros 1) ⟨MachineState.running (prependKZeros 1).start, ⟨L, h, R⟩⟩ 2
      = ⟨MachineState.halted HaltState.accept, ⟨L.tail, Symbol.zero, h :: R⟩⟩ := by
    show step (prependKZeros 1)
        (step (prependKZeros 1) ⟨MachineState.running ⟨0, Nat.zero_lt_succ 1⟩, ⟨L, h, R⟩⟩) = _
    rw [step_prependKZeros_init 1 (by omega) ⟨L, h, R⟩,
        step_prependKZeros_halt 1 (by omega) ((⟨L, h, R⟩ : Tape).moveLeft)]
    congr 1
    cases L with | nil => rfl | cons l ls => rfl
  exact runBounded_of_parts (prependKZeros 1) _ 2 _ B
    (congrArg Config.state h2) (congrArg Config.tape h2)
    (fun i hi => by
      rcases i with _ | _ | i'
      · exact ⟨_, rfl⟩
      · exact ⟨⟨1, by omega⟩, by
          show (step (prependKZeros 1)
              ⟨MachineState.running ⟨0, Nat.zero_lt_succ 1⟩, ⟨L, h, R⟩⟩).state = _
          rw [step_prependKZeros_init 1 (by omega) ⟨L, h, R⟩]⟩
      · omega)
    hB

-- ============================================================================
-- Loop body bounds: rtPrepend (round-trip prepend), innerBody
-- ============================================================================

/-- **`rtPrepend` step bound** (mirror of `rtPrepend_run`). One far-left
    round-trip costs `≤ |cb| + 2·|xrev| + 2·z + 13` (linear in tape width). -/
theorem rtPrepend_runBounded (cb ca xrev : List Symbol) (z : Nat)
    (h_xrev_ne : xrev ≠ []) (h_xrev_mf : ∀ s ∈ xrev, s ≠ Symbol.mark)
    (h_cb_mf : ∀ s ∈ cb, s ≠ Symbol.mark) {B : Nat}
    (hB : cb.length + 2 * xrev.length + 2 * z + 13 ≤ B) :
    RunBounded rtPrepend
      ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.zero, ca⟩
      ⟨xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero, Symbol.mark,
        cb ++ Symbol.zero :: ca⟩
      B := by
  obtain ⟨xrh, xrt, hxr⟩ : ∃ a b, xrev = a :: b := by
    cases xrev with | nil => exact absurd rfl h_xrev_ne | cons a b => exact ⟨a, b, rfl⟩
  obtain ⟨xh, xt, hxf⟩ : ∃ a b, xrev.reverse = a :: b := by
    cases h : xrev.reverse with
    | nil => exact absurd (by rw [← List.reverse_reverse xrev, h]; rfl) h_xrev_ne
    | cons a b => exact ⟨a, b, rfl⟩
  have bridge_C : xrev.reverse = xrt.reverse ++ [xrh] := by rw [hxr, List.reverse_cons]
  have bridge_I : xrev = xt.reverse ++ [xh] := by
    rw [← List.reverse_reverse xrev, hxf, List.reverse_cons]
  have hxrh_nm : xrh ≠ Symbol.mark := h_xrev_mf xrh (by rw [hxr]; simp)
  have hxrt_mf : ∀ s ∈ xrt, s ≠ Symbol.mark :=
    fun s hs => h_xrev_mf s (by rw [hxr]; exact List.mem_cons_of_mem xrh hs)
  have hxh_nm : xh ≠ Symbol.mark :=
    h_xrev_mf xh ((List.mem_reverse).mp (by rw [hxf]; simp))
  have hxt_mf : ∀ s ∈ xt, s ≠ Symbol.mark :=
    fun s hs => h_xrev_mf s ((List.mem_reverse).mp (by rw [hxf]; exact List.mem_cons_of_mem xh hs))
  have hcbr_mf : ∀ s ∈ cb.reverse, s ≠ Symbol.mark :=
    fun s hs => h_cb_mf s ((List.mem_reverse).mp hs)
  have hZ_mf : ∀ s ∈ List.replicate z Symbol.zero, s ≠ Symbol.mark :=
    fun s hs => by rw [List.eq_of_mem_replicate hs]; decide
  have hZ_nb : ∀ s ∈ List.replicate z Symbol.zero, s ≠ Symbol.blank :=
    fun s hs => by rw [List.eq_of_mem_replicate hs]; decide
  obtain ⟨w, ws, hW⟩ : ∃ w ws, List.replicate z Symbol.zero ++ Symbol.mark ::
      (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)) = w :: ws := by
    cases z with
    | zero => exact ⟨_, _, rfl⟩
    | succ k => exact ⟨_, _, rfl⟩
  -- length facts for the final omega
  have hlen_xrt : xrev.length = xrt.length + 1 := by rw [hxr]; simp
  have hlen_xt : xrev.length = xt.length + 1 := by
    rw [bridge_I]; simp
  -- A: walkLeftToMark over cb.reverse → M_d
  have hA : RunBounded walkLeftToMark
      ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.zero, ca⟩
      ⟨xrev ++ Symbol.mark :: List.replicate z Symbol.zero, Symbol.mark, cb ++ Symbol.zero :: ca⟩
      (cb.length + 2) := by
    have h := walkLeftToMark_runBounded cb.reverse ca Symbol.zero
      (xrev ++ Symbol.mark :: List.replicate z Symbol.zero) (by decide) hcbr_mf
      (B := cb.length + 2) (by simp)
    rw [List.reverse_reverse] at h
    exact h
  -- B: moveLeftOnce off M_d onto rightmost x
  have hB' : RunBounded moveLeftOnce
      ⟨xrev ++ Symbol.mark :: List.replicate z Symbol.zero, Symbol.mark, cb ++ Symbol.zero :: ca⟩
      ⟨xrt ++ Symbol.mark :: List.replicate z Symbol.zero, xrh,
        Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩ 1 :=
    runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hxr]; simp [Tape.moveLeft]))) (Nat.le_refl 1)
  -- C: walkLeftToMark over xrt → M_s
  have hC : RunBounded walkLeftToMark
      ⟨xrt ++ Symbol.mark :: List.replicate z Symbol.zero, xrh,
        Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩
      ⟨List.replicate z Symbol.zero, Symbol.mark,
        xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩
      (xrt.length + 2) := by
    have h := walkLeftToMark_runBounded xrt (Symbol.mark :: (cb ++ Symbol.zero :: ca)) xrh
      (List.replicate z Symbol.zero) hxrh_nm hxrt_mf (Nat.le_refl _)
    rw [show xrt.reverse ++ xrh :: (Symbol.mark :: (cb ++ Symbol.zero :: ca))
          = xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca) from by
        rw [bridge_C]; simp [List.append_assoc]] at h
    exact h
  -- D: walkLeftToBlank over the zeros → implicit blank
  have hD : RunBounded walkLeftToBlank
      ⟨List.replicate z Symbol.zero, Symbol.mark,
        xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩
      ⟨[], Symbol.blank, List.replicate z Symbol.zero ++ Symbol.mark ::
        (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))⟩
      (z + 2) := by
    have h := walkLeftToBlank_runBounded (List.replicate z Symbol.zero)
      (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)) Symbol.mark (by decide) hZ_nb
      (B := z + 2) (by simp)
    rw [show (List.replicate z Symbol.zero).reverse ++ [Symbol.mark] ++
          (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))
          = List.replicate z Symbol.zero ++ Symbol.mark ::
            (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)) from by
        rw [List.reverse_replicate]; simp [List.append_assoc]] at h
    exact h
  -- E: moveRightOnce
  have hE : RunBounded moveRightOnce
      ⟨[], Symbol.blank, List.replicate z Symbol.zero ++ Symbol.mark ::
        (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))⟩
      ⟨[Symbol.blank], w, ws⟩ 1 :=
    runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hW]; simp [Tape.moveRight]))) (Nat.le_refl 1)
  -- F: prependKZeros 1
  have hF : RunBounded (prependKZeros 1) ⟨[Symbol.blank], w, ws⟩
      ⟨[], Symbol.zero, List.replicate z Symbol.zero ++ Symbol.mark ::
        (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))⟩ 2 := by
    have h := prependKZeros_one_runBounded [Symbol.blank] w ws (Nat.le_refl 2)
    rw [show ([Symbol.blank] : List Symbol).tail = [] from rfl, ← hW] at h
    exact h
  -- G: walkRightToMark over the zeros → M_s
  have hG : RunBounded walkRightToMark
      ⟨[], Symbol.zero, List.replicate z Symbol.zero ++ Symbol.mark ::
        (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))⟩
      ⟨List.replicate (z + 1) Symbol.zero, Symbol.mark,
        xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩
      (z + 2) := by
    have h := walkRightToMark_runBounded [] (List.replicate z Symbol.zero) Symbol.zero
      (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)) (by decide) hZ_mf (B := z + 2) (by simp)
    rw [show (List.replicate z Symbol.zero).reverse ++ Symbol.zero :: ([] : List Symbol)
          = List.replicate (z + 1) Symbol.zero from by
        rw [List.reverse_replicate]; simp [List.replicate_succ']] at h
    exact h
  -- H: moveRightOnce
  have hH : RunBounded moveRightOnce
      ⟨List.replicate (z + 1) Symbol.zero, Symbol.mark,
        xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩
      ⟨Symbol.mark :: List.replicate (z + 1) Symbol.zero, xh,
        xt ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩ 1 :=
    runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hxf]; simp [Tape.moveRight]))) (Nat.le_refl 1)
  -- I: walkRightToMark over xt → M_d
  have hI : RunBounded walkRightToMark
      ⟨Symbol.mark :: List.replicate (z + 1) Symbol.zero, xh,
        xt ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩
      ⟨xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero, Symbol.mark, cb ++ Symbol.zero :: ca⟩
      (xt.length + 2) := by
    have h := walkRightToMark_runBounded (Symbol.mark :: List.replicate (z + 1) Symbol.zero) xt xh
      (cb ++ Symbol.zero :: ca) hxh_nm hxt_mf (Nat.le_refl _)
    rw [show xt.reverse ++ xh :: (Symbol.mark :: List.replicate (z + 1) Symbol.zero)
          = xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero from by
        rw [bridge_I]; simp [List.append_assoc]] at h
    exact h
  -- Fold (innermost HI → ABCDEFGHI)
  have rHI := seq_runBounded_compose moveRightOnce walkRightToMark _ _ _ 1 (xt.length + 2) hH hI
  have rGHI := seq_runBounded_compose walkRightToMark (seq moveRightOnce walkRightToMark)
    _ _ _ (z + 2) _ hG rHI
  have rFGHI := seq_runBounded_compose (prependKZeros 1)
    (seq walkRightToMark (seq moveRightOnce walkRightToMark)) _ _ _ 2 _ hF rGHI
  have rEFGHI := seq_runBounded_compose moveRightOnce
    (seq (prependKZeros 1) (seq walkRightToMark (seq moveRightOnce walkRightToMark)))
    _ _ _ 1 _ hE rFGHI
  have rDEFGHI := seq_runBounded_compose walkLeftToBlank
    (seq moveRightOnce (seq (prependKZeros 1) (seq walkRightToMark (seq moveRightOnce walkRightToMark))))
    _ _ _ (z + 2) _ hD rEFGHI
  have rCDEFGHI := seq_runBounded_compose walkLeftToMark
    (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 1)
      (seq walkRightToMark (seq moveRightOnce walkRightToMark))))) _ _ _ (xrt.length + 2) _ hC rDEFGHI
  have rBCDEFGHI := seq_runBounded_compose moveLeftOnce
    (seq walkLeftToMark (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 1)
      (seq walkRightToMark (seq moveRightOnce walkRightToMark)))))) _ _ _ 1 _ hB' rCDEFGHI
  have rABCDEFGHI := seq_runBounded_compose walkLeftToMark
    (seq moveLeftOnce (seq walkLeftToMark (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 1)
      (seq walkRightToMark (seq moveRightOnce walkRightToMark))))))) _ _ _ (cb.length + 2) _ hA rBCDEFGHI
  exact runBounded_mono (by omega) rABCDEFGHI

/-- **`scanFromMark` step bound** (mirror of `scanFromMark_run`):
    `moveRightOnce ; walkRightToOne` over `pre`, bound `|pre| + 3`. -/
theorem scanFromMark_runBounded (L pre rest : List Symbol) (stop : Symbol)
    (h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero)
    (h_stop : stop = Symbol.one ∨ stop = Symbol.mark) {B : Nat}
    (hB : pre.length + 3 ≤ B) :
    RunBounded (seq moveRightOnce walkRightToOne)
      ⟨L, Symbol.mark, pre ++ stop :: rest⟩
      ⟨pre.reverse ++ Symbol.mark :: L, stop, rest⟩ B := by
  cases pre with
  | nil =>
      have hMR : RunBounded moveRightOnce ⟨L, Symbol.mark, [] ++ stop :: rest⟩
          ⟨Symbol.mark :: L, stop, rest⟩ 1 :=
        runBounded_of_step moveRightOnce _ _ 1
          ((step_moveRightOnce _).trans (congrArg
            (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
            (by simp [Tape.moveRight]))) (Nat.le_refl 1)
      have hW : RunBounded walkRightToOne ⟨Symbol.mark :: L, stop, rest⟩
          ⟨([] : List Symbol).reverse ++ Symbol.mark :: L, stop, rest⟩ 1 :=
        runBounded_of_step walkRightToOne _ _ 1
          (step_walkRightToOne_stop ⟨Symbol.mark :: L, stop, rest⟩ h_stop) (Nat.le_refl 1)
      exact runBounded_mono (Nat.le_trans (by decide) hB)
        (seq_runBounded_compose moveRightOnce walkRightToOne _ _ _ 1 1 hMR hW)
  | cons p ps =>
      have hp : p = Symbol.blank ∨ p = Symbol.zero := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => h_pre s (by simp [hs])
      have hMR : RunBounded moveRightOnce ⟨L, Symbol.mark, (p :: ps) ++ stop :: rest⟩
          ⟨Symbol.mark :: L, p, ps ++ stop :: rest⟩ 1 :=
        runBounded_of_step moveRightOnce _ _ 1
          ((step_moveRightOnce _).trans (congrArg
            (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
            (by simp [Tape.moveRight]))) (Nat.le_refl 1)
      have hW := walkRightToOne_runBounded ps (Symbol.mark :: L) p stop rest hp hps h_stop
        (Nat.le_refl (ps.length + 2))
      have hcomp := seq_runBounded_compose moveRightOnce walkRightToOne _ _ _ 1 (ps.length + 2) hMR hW
      rw [show ps.reverse ++ p :: (Symbol.mark :: L) = (p :: ps).reverse ++ Symbol.mark :: L from by
        rw [List.reverse_cons]; simp [List.append_assoc]] at hcomp
      refine runBounded_mono ?_ hcomp
      simp only [List.length_cons] at hB ⊢
      omega

/-- **`innerBody` step bound** (mirror of `innerBody_run`): writeAndHalt +
    rtPrepend + scanFromMark, bound `2|cb| + |gap| + 2|xrev| + 2z + 18`. -/
theorem innerBody_runBounded (cb gap rest : List Symbol) (stop hd : Symbol) (xrev : List Symbol) (z : Nat)
    (h_cb : ∀ s ∈ cb, s = Symbol.blank ∨ s = Symbol.zero)
    (h_gap : ∀ s ∈ gap, s = Symbol.blank ∨ s = Symbol.zero)
    (h_stop : stop = Symbol.one ∨ stop = Symbol.mark)
    (h_xrev_ne : xrev ≠ []) (h_xrev_mf : ∀ s ∈ xrev, s ≠ Symbol.mark) {B : Nat}
    (hB : 2 * cb.length + gap.length + 2 * xrev.length + 2 * z + 18 ≤ B) :
    RunBounded innerBody
      ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero), hd,
        gap ++ stop :: rest⟩
      ⟨(cb ++ Symbol.zero :: gap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), stop, rest⟩
      B := by
  have h_cb_mf : ∀ s ∈ cb, s ≠ Symbol.mark :=
    fun s hs => by rcases h_cb s hs with h | h <;> rw [h] <;> decide
  have h_pre_zb : ∀ s ∈ cb ++ Symbol.zero :: gap, s = Symbol.blank ∨ s = Symbol.zero := by
    intro s hs; simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with h | rfl | h
    · exact h_cb s h
    · exact Or.inr rfl
    · exact h_gap s h
  -- writeAndHalt (head → zero)
  have hWrite : RunBounded (writeAndHalt Symbol.zero Direction.stay)
      ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero), hd,
        gap ++ stop :: rest⟩
      ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero), Symbol.zero,
        gap ++ stop :: rest⟩ 1 :=
    runBounded_of_step (writeAndHalt Symbol.zero Direction.stay) _ _ 1
      ((step_writeAndHalt Symbol.zero Direction.stay _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by simp [Tape.write, applyMove]))) (Nat.le_refl 1)
  -- rtPrepend
  have hRt := rtPrepend_runBounded cb (gap ++ stop :: rest) xrev z h_xrev_ne h_xrev_mf h_cb_mf
    (B := cb.length + 2 * xrev.length + 2 * z + 13) (Nat.le_refl _)
  -- scanFromMark over cb ++ zero :: gap
  have hScan := scanFromMark_runBounded (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero)
    (cb ++ Symbol.zero :: gap) rest stop h_pre_zb h_stop
    (B := (cb ++ Symbol.zero :: gap).length + 3) (Nat.le_refl _)
  rw [show (cb ++ Symbol.zero :: gap) ++ stop :: rest
        = cb ++ Symbol.zero :: (gap ++ stop :: rest) from by simp [List.append_assoc]] at hScan
  -- fold
  have rRest := seq_runBounded_compose rtPrepend (seq moveRightOnce walkRightToOne) _ _ _
    (cb.length + 2 * xrev.length + 2 * z + 13) ((cb ++ Symbol.zero :: gap).length + 3) hRt hScan
  have rBody := seq_runBounded_compose (writeAndHalt Symbol.zero Direction.stay)
    (seq rtPrepend (seq moveRightOnce walkRightToOne)) _ _ _ 1 _ hWrite rRest
  refine runBounded_mono ?_ rBody
  simp only [List.length_append, List.length_cons] at hB ⊢
  omega

-- ============================================================================
-- innerLoop bound (loop induction, mirror of innerLoop_run)
-- ============================================================================

/-- **`innerLoop` step bound.** With a uniform per-iteration body bound `Bbody`
    (dominating every iteration's `innerBody` cost via the final processed
    counter width), the loop's `gaps.length + 1` iterations + exit total
    `≤ (gaps.length + 1)·(Bbody + 1) + 1`. The `Bbody` hypothesis is stated from
    the FINAL processed widths so it propagates unchanged into the induction. -/
theorem innerLoop_runBounded : ∀ (gaps : List (List Symbol)) (fgap cb xrev : List Symbol) (z : Nat)
    (Rtail : List Symbol),
    (∀ g ∈ gaps, ∀ s ∈ g, s = Symbol.blank ∨ s = Symbol.zero) →
    (∀ s ∈ fgap, s = Symbol.blank ∨ s = Symbol.zero) →
    (∀ s ∈ cb, s = Symbol.blank ∨ s = Symbol.zero) →
    xrev ≠ [] → (∀ s ∈ xrev, s ≠ Symbol.mark) →
    ∀ {Bbody : Nat},
    2 * (processedCb gaps fgap cb).length + (counterTail gaps fgap).length
      + 2 * xrev.length + 2 * (z + gaps.length) + 18 ≤ Bbody →
    RunBounded innerLoop
      ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail gaps fgap ++ Symbol.mark :: Rtail⟩
      ⟨(processedCb gaps fgap cb).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + gaps.length + 1) Symbol.zero), Symbol.mark, Rtail⟩
      ((gaps.length + 1) * (Bbody + 1) + 1) := by
  intro gaps
  induction gaps with
  | nil =>
      intro fgap cb xrev z Rtail _ h_fgap h_cb h_xrev_ne h_xrev_mf Bbody hbody
      obtain ⟨N, hcfg, hrun, hnoexit⟩ :=
        innerBody_run' cb fgap Rtail Symbol.mark xrev z h_cb h_fgap (Or.inr rfl) h_xrev_ne h_xrev_mf
      have hNle : N + 1 ≤ Bbody := by
        have h1 : N + 1 ≤ 2 * cb.length + fgap.length + 2 * xrev.length + 2 * z + 18 :=
          run_count_le_runBounded innerBody
            (innerBody_runBounded cb fgap Rtail Symbol.mark Symbol.one xrev z h_cb h_fgap (Or.inr rfl)
              h_xrev_ne h_xrev_mf (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
        simp only [processedCb, counterTail, List.length_append, List.length_cons,
          List.length_nil] at hbody
        omega
      have hsingle := loop_with_exit_running_single innerBody Symbol.mark
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩
        N hrun hnoexit (congrArg Config.state hcfg)
      have hhalt : steps innerLoop
          ⟨MachineState.running innerBody.start,
            ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ ((N + 1) + 1)
          = ⟨MachineState.halted HaltState.accept,
              ⟨(processedCb [] fgap cb).reverse ++ Symbol.mark ::
                (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩⟩ := by
        unfold innerLoop
        rw [steps_add, loop_with_exit_runs_body_then_loops innerBody Symbol.mark
          ⟨MachineState.running innerBody.start,
            ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩
          N hrun hnoexit (congrArg Config.state hcfg),
          show (steps innerBody
              ⟨MachineState.running innerBody.start,
                ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
                  Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ (N + 1)).tape
              = ⟨(processedCb [] fgap cb).reverse ++ Symbol.mark ::
                  (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩
            from congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit innerBody Symbol.mark _ rfl
      exact ⟨(N + 1) + 1, by simp only [List.length_nil]; omega, hhalt,
        fun i hi => hsingle i (by omega)⟩
  | cons g gs ih =>
      intro fgap cb xrev z Rtail h_gaps h_fgap h_cb h_xrev_ne h_xrev_mf Bbody hbody
      have h_g : ∀ s ∈ g, s = Symbol.blank ∨ s = Symbol.zero := h_gaps g (by simp)
      have h_gs : ∀ g' ∈ gs, ∀ s ∈ g', s = Symbol.blank ∨ s = Symbol.zero :=
        fun g' hg' => h_gaps g' (List.mem_cons_of_mem g hg')
      have h_cb' : ∀ s ∈ cb ++ Symbol.zero :: g, s = Symbol.blank ∨ s = Symbol.zero := by
        intro s hs; simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with h | rfl | h
        · exact h_cb s h
        · exact Or.inr rfl
        · exact h_g s h
      rw [show counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail
            = g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail) from by
          simp [counterTail, List.append_assoc]]
      obtain ⟨N, hcfg, hrun, hnoexit⟩ :=
        innerBody_run' cb g (counterTail gs fgap ++ Symbol.mark :: Rtail) Symbol.one xrev z
          h_cb h_g (Or.inl rfl) h_xrev_ne h_xrev_mf
      have hbody' : 2 * (processedCb gs fgap (cb ++ Symbol.zero :: g)).length
          + (counterTail gs fgap).length + 2 * xrev.length + 2 * ((z + 1) + gs.length) + 18 ≤ Bbody := by
        simp only [processedCb, counterTail, List.length_append, List.length_cons] at hbody ⊢
        omega
      obtain ⟨M', hM'le, hM'halt, hM'run⟩ :=
        ih fgap (cb ++ Symbol.zero :: g) xrev (z + 1) Rtail h_gs h_fgap h_cb' h_xrev_ne h_xrev_mf hbody'
      have hNle : N + 1 ≤ Bbody := by
        have h1 : N + 1 ≤ 2 * cb.length + g.length + 2 * xrev.length + 2 * z + 18 :=
          run_count_le_runBounded innerBody
            (innerBody_runBounded cb g (counterTail gs fgap ++ Symbol.mark :: Rtail) Symbol.one Symbol.one
              xrev z h_cb h_g (Or.inl rfl) h_xrev_ne h_xrev_mf (Nat.le_refl _))
            (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
        have hpre : cb.length ≤ (processedCb (g :: gs) fgap cb).length :=
          processedCb_length_ge (g :: gs) fgap cb
        simp only [counterTail, List.length_append, List.length_cons] at hbody
        omega
      have hsingle := loop_with_exit_running_single innerBody Symbol.mark
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)⟩⟩
        N hrun hnoexit (congrArg Config.state hcfg)
      have h_iter : steps innerLoop
          ⟨MachineState.running innerBody.start,
            ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)⟩⟩ (N + 1)
          = ⟨MachineState.running innerBody.start,
              ⟨(cb ++ Symbol.zero :: g).reverse ++ Symbol.mark ::
                (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero),
                Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩⟩ := by
        unfold innerLoop
        rw [loop_with_exit_runs_body_then_loops innerBody Symbol.mark
          ⟨MachineState.running innerBody.start,
            ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)⟩⟩
          N hrun hnoexit (congrArg Config.state hcfg)]
        congr 1
        exact congrArg Config.tape hcfg
      have hhalt : steps innerLoop
          ⟨MachineState.running innerBody.start,
            ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)⟩⟩
            ((N + 1) + M')
          = ⟨MachineState.halted HaltState.accept,
              ⟨(processedCb (g :: gs) fgap cb).reverse ++ Symbol.mark ::
                (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
                Symbol.mark, Rtail⟩⟩ := by
        rw [steps_add, h_iter]
        refine hM'halt.trans ?_
        simp only [processedCb]
        rw [show z + (g :: gs).length + 1 = (z + 1) + gs.length + 1 from by
          simp only [List.length_cons]; omega]
      have hrunning : ∀ i < (N + 1) + M', ∃ q, (steps innerLoop
          ⟨MachineState.running innerBody.start,
            ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)⟩⟩ i).state
          = MachineState.running q := by
        intro i hi
        rcases Nat.lt_or_ge i (N + 1) with hlt | hge
        · exact hsingle i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
          rw [steps_add, h_iter]
          exact hM'run i' (by omega)
      refine ⟨(N + 1) + M', ?_, hhalt, hrunning⟩
      simp only [List.length_cons]
      have hkey : (gs.length + 1 + 1) * (Bbody + 1)
          = (gs.length + 1) * (Bbody + 1) + (Bbody + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

-- ============================================================================
-- outerBody / outerLoop bounds
-- ============================================================================

/-- **`resetDecrement` (lead) step bound** (mirror of `resetDecrement_run_lead`):
    `|lead| + |pre| + 3`. -/
theorem resetDecrement_lead_runBounded (lead pre L rest : List Symbol)
    (h_lead : ∀ s ∈ lead, s = Symbol.blank) (h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero)
    {B : Nat} (hB : lead.length + pre.length + 3 ≤ B) :
    RunBounded resetDecrement
      ⟨L, Symbol.blank, lead ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩
      ⟨(pre.map flipZO).reverse ++ Symbol.blank :: Symbol.blank :: (lead.reverse ++ L), Symbol.mark, rest⟩
      B :=
  runBounded_of_parts resetDecrement _ (lead.length + (pre.length + 3)) _ B
    (congrArg Config.state (resetDecrement_tape_lead lead pre L rest h_lead h_pre))
    (congrArg Config.tape (resetDecrement_tape_lead lead pre L rest h_lead h_pre))
    (resetDecrement_running_lead lead pre L rest h_lead h_pre)
    (by omega)

/-- **Nav-prefix step bound** (mirror of `nav_prefix_run`):
    `moveLeftOnce ; walkLeftToMark ; moveRightOnce ; REST`, bound
    `|ctail| + 4 + Brest`. -/
theorem nav_prefix_runBounded {k : Nat} (REST : TM k)
    (chead : Symbol) (ctail Lrest Rtail : List Symbol) (tfin : Tape) {Brest B : Nat}
    (h_mf : ∀ s ∈ chead :: ctail, s ≠ Symbol.mark)
    (hREST : RunBounded REST
      ⟨Symbol.mark :: Lrest, chead, ctail ++ Symbol.mark :: Rtail⟩ tfin Brest)
    (hB : ctail.length + 4 + Brest ≤ B) :
    RunBounded (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce REST)))
      ⟨(chead :: ctail).reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩ tfin B := by
  obtain ⟨cInit, cLast, hC⟩ : ∃ a b, chead :: ctail = a ++ [b] := by
    obtain ⟨l, b, h⟩ := (List.eq_nil_or_concat (chead :: ctail)).resolve_left (by simp)
    exact ⟨l, b, by rw [h, List.concat_eq_append]⟩
  have hcLast_nm : cLast ≠ Symbol.mark := h_mf cLast (by rw [hC]; simp)
  have hcInit_mf : ∀ s ∈ cInit, s ≠ Symbol.mark := fun s hs => h_mf s (by rw [hC]; simp [hs])
  have hCrev : (chead :: ctail).reverse = cLast :: cInit.reverse := by rw [hC, List.reverse_append]; simp
  have hcInit_len : cInit.length = ctail.length := by
    have := congrArg List.length hC; simp at this; omega
  have hA : RunBounded moveLeftOnce
      ⟨(chead :: ctail).reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩
      ⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩ 1 :=
    runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hCrev]; simp [Tape.moveLeft]))) (Nat.le_refl 1)
  have hBwlm : RunBounded walkLeftToMark
      ⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩
      ⟨Lrest, Symbol.mark, (chead :: ctail) ++ Symbol.mark :: Rtail⟩ (cInit.length + 2) := by
    have h := walkLeftToMark_runBounded cInit.reverse (Symbol.mark :: Rtail) cLast Lrest hcLast_nm
      (fun s hs => hcInit_mf s ((List.mem_reverse).mp hs)) (B := cInit.length + 2) (by simp)
    rw [show (cInit.reverse).reverse ++ cLast :: Symbol.mark :: Rtail
          = (chead :: ctail) ++ Symbol.mark :: Rtail from by rw [List.reverse_reverse, hC]; simp] at h
    exact h
  have hMR : RunBounded moveRightOnce
      ⟨Lrest, Symbol.mark, (chead :: ctail) ++ Symbol.mark :: Rtail⟩
      ⟨Symbol.mark :: Lrest, chead, ctail ++ Symbol.mark :: Rtail⟩ 1 :=
    runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by simp [Tape.moveRight]))) (Nat.le_refl 1)
  have hMR_REST := seq_runBounded_compose moveRightOnce REST _ _ _ 1 Brest hMR hREST
  have hB_rest := seq_runBounded_compose walkLeftToMark (seq moveRightOnce REST) _ _ _
    (cInit.length + 2) (1 + Brest) hBwlm hMR_REST
  have hAll := seq_runBounded_compose moveLeftOnce (seq walkLeftToMark (seq moveRightOnce REST))
    _ _ _ 1 ((cInit.length + 2) + (1 + Brest)) hA hB_rest
  exact runBounded_mono (by omega) hAll

/-- `processedTail` is one longer than `counterTail` (it prepends a `zero` per
    gap and the final `zero::fgap` vs `fgap`). Needed for `outerLoop`'s width
    invariant `Wtot := |cbt| + |counterTail gaps fgap|`. -/
theorem processedTail_length (gs : List (List Symbol)) (fgap : List Symbol) :
    (processedTail gs fgap).length = (counterTail gs fgap).length + 1 := by
  induction gs generalizing fgap with
  | nil => simp [processedTail, counterTail]
  | cons g gs ih =>
      show (Symbol.zero :: g ++ processedTail gs fgap).length
        = (g ++ Symbol.one :: counterTail gs fgap).length + 1
      simp only [List.length_cons, List.length_append, ih]; omega

/-- `n ≤ triNat (n+1)` (the round count is dominated by the total zeros). -/
theorem le_triNat_succ (n : Nat) : n ≤ triNat (n + 1) := by
  show n ≤ triNat n + (n + 1); omega

/-- **`outerBody` step bound, nil round** (mirror of `outerBody_run_nil`).
    Bound `6|cbt| + 7|fgap| + 2|xrev| + 2z + 41`. -/
theorem outerBody_nil_runBounded (cbt xrev : List Symbol) (fgap : List Symbol) (z : Nat) (Rtail : List Symbol)
    (h_cbt : ∀ s ∈ cbt, s = Symbol.blank) (h_fgap : ∀ s ∈ fgap, s = Symbol.blank)
    (h_xrev_ne : xrev ≠ []) (h_xrev_mf : ∀ s ∈ xrev, s ≠ Symbol.mark) {B : Nat}
    (hB : 6 * cbt.length + 7 * fgap.length + 2 * xrev.length + 2 * z + 41 ≤ B) :
    RunBounded outerBody
      ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩
      ⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩
      B := by
  have h_cb' : ∀ s ∈ (Symbol.blank :: cbt), s = Symbol.blank ∨ s = Symbol.zero := by
    intro s hs; rcases List.mem_cons.mp hs with h | h
    · exact Or.inl h
    · exact Or.inl (h_cbt s h)
  have h_gaps : ∀ g' ∈ ([] : List (List Symbol)), ∀ s ∈ g', s = Symbol.blank ∨ s = Symbol.zero := by
    intro g' hg'; exact absurd hg' (by simp)
  have h_fgapBZ : ∀ s ∈ fgap, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => Or.inl (h_fgap s hs)
  have hC2eq : processedCb [] fgap (Symbol.blank :: cbt)
      = Symbol.blank :: (cbt ++ Symbol.zero :: fgap) := by rw [processedCb_eq]; rfl
  have h_C2_mf : ∀ s ∈ (Symbol.blank :: (cbt ++ Symbol.zero :: fgap)), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]; decide
    · simp only [List.mem_append, List.mem_cons] at h
      rcases h with hc | rfl | hf
      · rw [h_cbt s hc]; decide
      · decide
      · rw [h_fgap s hf]; decide
  -- innerLoop (bounded)
  have hInner := innerLoop_runBounded [] fgap (Symbol.blank :: cbt) xrev z Rtail
    h_gaps h_fgapBZ h_cb' h_xrev_ne h_xrev_mf
    (Bbody := 2 * (Symbol.blank :: cbt ++ Symbol.zero :: fgap).length + (counterTail [] fgap).length
      + 2 * xrev.length + 2 * (z + ([] : List (List Symbol)).length) + 18) (Nat.le_refl _)
  rw [show processedCb [] fgap (Symbol.blank :: cbt) = Symbol.blank :: (cbt ++ Symbol.zero :: fgap)
      from hC2eq] at hInner
  -- reset
  have hReset := resetDecrement_lead_runBounded cbt fgap
    (Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero)) Rtail h_cbt h_fgapBZ
    (B := cbt.length + fgap.length + 3) (Nat.le_refl _)
  rw [map_flipZO_blank fgap h_fgap] at hReset
  obtain ⟨bbTail, hbb_eq, hbb_blank⟩ :
      ∃ t, (cbt ++ Symbol.blank :: Symbol.blank :: fgap = Symbol.blank :: t) ∧ (∀ s ∈ t, s = Symbol.blank) := by
    cases cbt with
    | nil => exact ⟨Symbol.blank :: fgap, rfl, by
        intro s hs; rcases List.mem_cons.mp hs with h | h
        · exact h
        · exact h_fgap s h⟩
    | cons c cs =>
        have hc : c = Symbol.blank := h_cbt c (by simp)
        refine ⟨cs ++ Symbol.blank :: Symbol.blank :: fgap, by rw [hc]; rfl, ?_⟩
        intro s hs; simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hcs | rfl | rfl | hf
        · exact h_cbt s (by simp [hcs])
        · rfl
        · rfl
        · exact h_fgap s hf
  have hbb_len : bbTail.length = cbt.length + fgap.length + 1 := by
    have := congrArg List.length hbb_eq
    simp only [List.length_append, List.length_cons] at this; omega
  have hKEY : bbTail.reverse ++ [Symbol.blank]
      = fgap.reverse ++ Symbol.blank :: Symbol.blank :: cbt.reverse := by
    have h := congrArg List.reverse hbb_eq
    rw [List.reverse_cons] at h
    rw [← h]; simp [List.reverse_append, List.append_assoc]
  have hbridge : fgap.reverse
        ++ Symbol.blank :: Symbol.blank :: (cbt.reverse
        ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero))
      = (Symbol.blank :: bbTail).reverse
        ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero) := by
    rw [List.reverse_cons, hKEY]; simp [List.append_assoc]
  rw [hbridge] at hReset
  have h_bbTail_bz : ∀ s ∈ bbTail, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => Or.inl (hbb_blank s hs)
  -- final walkRightToOne (bound |bbTail|+2)
  have hFinalWRTO : RunBounded walkRightToOne
      ⟨Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.blank,
        bbTail ++ Symbol.mark :: Rtail⟩
      ⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩
      (bbTail.length + 2) := by
    have h := walkRightToOne_runBounded bbTail
      (Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero))
      Symbol.blank Symbol.mark Rtail (Or.inl rfl) h_bbTail_bz (Or.inr rfl) (Nat.le_refl _)
    rw [show bbTail.reverse ++ Symbol.blank :: Symbol.mark
            :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero)
          = (cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark
            :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero) from by
        rw [hbb_eq]; simp [List.reverse_cons, List.append_assoc]] at h
    exact h
  have h_C3_mf : ∀ s ∈ (Symbol.blank :: bbTail), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]; decide
    · rw [hbb_blank s h]; decide
  -- nav2: moveLeftOnce;walkLeftToMark;moveRightOnce;walkRightToOne
  have hZ := nav_prefix_runBounded walkRightToOne Symbol.blank bbTail
    (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero) Rtail
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    h_C3_mf hFinalWRTO (B := bbTail.length + 4 + (bbTail.length + 2)) (Nat.le_refl _)
  -- reset ; nav2
  have hY := seq_runBounded_compose resetDecrement
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))) _ _ _
    (cbt.length + fgap.length + 3) (bbTail.length + 4 + (bbTail.length + 2)) hReset hZ
  -- nav1: moveLeftOnce;walkLeftToMark;moveRightOnce;(reset;nav2)
  have hX := nav_prefix_runBounded
    (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))
    Symbol.blank (cbt ++ Symbol.zero :: fgap)
    (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero) Rtail
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    h_C2_mf hY
    (B := (cbt ++ Symbol.zero :: fgap).length + 4 +
      ((cbt.length + fgap.length + 3) + (bbTail.length + 4 + (bbTail.length + 2)))) (Nat.le_refl _)
  -- innerLoop ; nav1
  have hInnerX := seq_runBounded_compose innerLoop
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne)))))))
    _ _ _ _ _ hInner hX
  -- leading walkRightToOne (1 step, head already on one)
  have hWRTO0 : RunBounded walkRightToOne
      ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩
      ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩ 1 :=
    runBounded_of_step walkRightToOne _ _ 1
      (step_walkRightToOne_stop _ (Or.inl rfl)) (Nat.le_refl 1)
  have hAll := seq_runBounded_compose walkRightToOne
    (seq innerLoop (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))))))
    _ _ _ _ _ hWRTO0 hInnerX
  refine runBounded_mono ?_ hAll
  simp only [counterTail, processedCb_eq, List.length_append, List.length_cons, List.length_nil] at *
  omega

/-- **`outerBody` step bound, cons round** (mirror of `outerBody_run_cons`). -/
theorem outerBody_cons_runBounded (cbt g xrev : List Symbol) (gs : List (List Symbol))
    (fgap : List Symbol) (z : Nat) (Rtail : List Symbol)
    (h_cbt : ∀ s ∈ cbt, s = Symbol.blank) (h_g : ∀ s ∈ g, s = Symbol.blank)
    (h_gs : ∀ g' ∈ gs, ∀ s ∈ g', s = Symbol.blank) (h_fgap : ∀ s ∈ fgap, s = Symbol.blank)
    (h_xrev_ne : xrev ≠ []) (h_xrev_mf : ∀ s ∈ xrev, s ≠ Symbol.mark) {B : Nat}
    (hB : ((g :: gs).length + 1) *
        (2 * (processedCb (g :: gs) fgap (Symbol.blank :: cbt)).length
          + (counterTail (g :: gs) fgap).length + 2 * xrev.length + 2 * (z + (g :: gs).length) + 18 + 1)
      + 4 * cbt.length + 4 * g.length + 2 * (processedTail gs fgap).length
      + (counterTail gs fgap).length + 19 ≤ B) :
    RunBounded outerBody
      ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩
      ⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩
      B := by
  have h_cb' : ∀ s ∈ (Symbol.blank :: cbt), s = Symbol.blank ∨ s = Symbol.zero := by
    intro s hs; rcases List.mem_cons.mp hs with h | h
    · exact Or.inl h
    · exact Or.inl (h_cbt s h)
  have h_gaps : ∀ g' ∈ (g :: gs), ∀ s ∈ g', s = Symbol.blank ∨ s = Symbol.zero := by
    intro g' hg' s hs; rcases List.mem_cons.mp hg' with h | h
    · subst h; exact Or.inl (h_g s hs)
    · exact Or.inl (h_gs g' h s hs)
  have h_fgapBZ : ∀ s ∈ fgap, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => Or.inl (h_fgap s hs)
  have hpt_bz := processedTail_bz gs fgap h_gs h_fgap
  have hC2eq : processedCb (g :: gs) fgap (Symbol.blank :: cbt)
      = Symbol.blank :: (cbt ++ Symbol.zero :: (g ++ processedTail gs fgap)) := by
    rw [processedCb_eq]; rfl
  have h_C2_mf : ∀ s ∈ (Symbol.blank :: (cbt ++ Symbol.zero :: (g ++ processedTail gs fgap))), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]; decide
    · simp only [List.mem_append, List.mem_cons] at h
      rcases h with hc | rfl | hg2 | hpt
      · rw [h_cbt s hc]; decide
      · decide
      · rw [h_g s hg2]; decide
      · rcases hpt_bz s hpt with h' | h' <;> rw [h'] <;> decide
  -- innerLoop (bounded)
  have hInner := innerLoop_runBounded (g :: gs) fgap (Symbol.blank :: cbt) xrev z Rtail
    h_gaps h_fgapBZ h_cb' h_xrev_ne h_xrev_mf
    (Bbody := 2 * (processedCb (g :: gs) fgap (Symbol.blank :: cbt)).length
      + (counterTail (g :: gs) fgap).length + 2 * xrev.length + 2 * (z + (g :: gs).length) + 18)
    (Nat.le_refl _)
  rw [hC2eq] at hInner
  have h_pre : ∀ s ∈ (g ++ processedTail gs fgap), s = Symbol.blank ∨ s = Symbol.zero := by
    intro s hs; simp only [List.mem_append] at hs
    rcases hs with hg2 | hpt
    · exact Or.inl (h_g s hg2)
    · exact hpt_bz s hpt
  have hmapeq : (g ++ processedTail gs fgap).map flipZO = g ++ Symbol.one :: counterTail gs fgap := by
    rw [List.map_append, map_flipZO_blank g h_g, processedTail_map_flipZO gs fgap h_gs h_fgap]
  obtain ⟨bbTail, hbb_eq, hbb_blank⟩ :
      ∃ t, (cbt ++ Symbol.blank :: Symbol.blank :: g = Symbol.blank :: t) ∧ (∀ s ∈ t, s = Symbol.blank) := by
    cases cbt with
    | nil => exact ⟨Symbol.blank :: g, rfl, by
        intro s hs; rcases List.mem_cons.mp hs with h | h
        · exact h
        · exact h_g s h⟩
    | cons c cs =>
        have hc : c = Symbol.blank := h_cbt c (by simp)
        refine ⟨cs ++ Symbol.blank :: Symbol.blank :: g, by rw [hc]; rfl, ?_⟩
        intro s hs; simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hcs | rfl | rfl | hg2
        · exact h_cbt s (by simp [hcs])
        · rfl
        · rfl
        · exact h_g s hg2
  have hbb_len : bbTail.length = cbt.length + g.length + 1 := by
    have := congrArg List.length hbb_eq
    simp only [List.length_append, List.length_cons] at this; omega
  have hReset := resetDecrement_lead_runBounded cbt (g ++ processedTail gs fgap)
    (Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero))
    Rtail h_cbt h_pre (B := cbt.length + (g ++ processedTail gs fgap).length + 3) (Nat.le_refl _)
  rw [hmapeq] at hReset
  have hKEY : bbTail.reverse ++ [Symbol.blank]
      = g.reverse ++ Symbol.blank :: Symbol.blank :: cbt.reverse := by
    have h := congrArg List.reverse hbb_eq
    rw [List.reverse_cons] at h
    rw [← h]; simp [List.reverse_append, List.append_assoc]
  have hbridge : (g ++ Symbol.one :: counterTail gs fgap).reverse
        ++ Symbol.blank :: Symbol.blank :: (cbt.reverse
        ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero))
      = (Symbol.blank :: (bbTail ++ Symbol.one :: counterTail gs fgap)).reverse
        ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero) := by
    have e : (Symbol.blank :: (bbTail ++ Symbol.one :: counterTail gs fgap)).reverse
        = (Symbol.one :: counterTail gs fgap).reverse ++ (bbTail.reverse ++ [Symbol.blank]) := by
      simp [List.reverse_cons, List.reverse_append, List.append_assoc]
    rw [e, hKEY]; simp [List.reverse_append, List.append_assoc]
  rw [hbridge] at hReset
  have h_bbTail_bz : ∀ s ∈ bbTail, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => Or.inl (hbb_blank s hs)
  have hFinalWRTO : RunBounded walkRightToOne
      ⟨Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.blank, (bbTail ++ Symbol.one :: counterTail gs fgap) ++ Symbol.mark :: Rtail⟩
      ⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩
      (bbTail.length + 2) := by
    have h := walkRightToOne_runBounded bbTail
      (Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero))
      Symbol.blank Symbol.one (counterTail gs fgap ++ Symbol.mark :: Rtail)
      (Or.inl rfl) h_bbTail_bz (Or.inl rfl) (Nat.le_refl _)
    rw [show bbTail.reverse ++ Symbol.blank :: Symbol.mark
            :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero)
          = (cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark
            :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero) from by
        rw [hbb_eq]; simp [List.reverse_cons, List.append_assoc]] at h
    rw [show bbTail ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)
          = (bbTail ++ Symbol.one :: counterTail gs fgap) ++ Symbol.mark :: Rtail from by
        simp [List.append_assoc]] at h
    exact h
  have h_C3_mf : ∀ s ∈ (Symbol.blank :: (bbTail ++ Symbol.one :: counterTail gs fgap)), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]; decide
    · simp only [List.mem_append, List.mem_cons] at h
      rcases h with hb | rfl | hct
      · rw [hbb_blank s hb]; decide
      · decide
      · rcases counterTail_bo gs fgap h_gs h_fgap s hct with h' | h' <;> rw [h'] <;> decide
  have hZ := nav_prefix_runBounded walkRightToOne Symbol.blank
    (bbTail ++ Symbol.one :: counterTail gs fgap)
    (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero) Rtail
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    h_C3_mf hFinalWRTO
    (B := (bbTail ++ Symbol.one :: counterTail gs fgap).length + 4 + (bbTail.length + 2)) (Nat.le_refl _)
  have hY := seq_runBounded_compose resetDecrement
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))) _ _ _
    (cbt.length + (g ++ processedTail gs fgap).length + 3)
    ((bbTail ++ Symbol.one :: counterTail gs fgap).length + 4 + (bbTail.length + 2)) hReset hZ
  have hX := nav_prefix_runBounded
    (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))
    Symbol.blank (cbt ++ Symbol.zero :: (g ++ processedTail gs fgap))
    (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero) Rtail
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    h_C2_mf hY
    (B := (cbt ++ Symbol.zero :: (g ++ processedTail gs fgap)).length + 4 +
      ((cbt.length + (g ++ processedTail gs fgap).length + 3) +
        ((bbTail ++ Symbol.one :: counterTail gs fgap).length + 4 + (bbTail.length + 2)))) (Nat.le_refl _)
  have hInnerX := seq_runBounded_compose innerLoop
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne)))))))
    _ _ _ _ _ hInner hX
  have hWRTO0 : RunBounded walkRightToOne
      ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩
      ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩ 1 :=
    runBounded_of_step walkRightToOne _ _ 1
      (step_walkRightToOne_stop _ (Or.inl rfl)) (Nat.le_refl 1)
  have hAll := seq_runBounded_compose walkRightToOne
    (seq innerLoop (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))))))
    _ _ _ _ _ hWRTO0 hInnerX
  refine runBounded_mono ?_ hAll
  rw [hC2eq] at hB
  rw [hbb_len]
  simp only [List.length_append, List.length_cons, List.length_nil] at hB ⊢
  omega

/-- **`outerLoop` step bound** (mirror of `outerLoop_run` + the `N ≤ bound`
    clause). The `gaps.length + 1` rounds each cost `≤ Bround`, giving the
    `O(m⁴)` total `(gaps.length+1)·(Bround+1)+1`. The two width invariants
    `Wtot := |cbt| + |counterTail gaps fgap|` and `Zf := z + triNat(gaps.length+1)`
    propagate unchanged through the cons recursion, so the same `Bround` bounds
    every round. -/
theorem outerLoop_runBounded : ∀ (gaps : List (List Symbol)) (cbt xrev fgap : List Symbol) (z : Nat)
    (Rtail : List Symbol),
    (∀ s ∈ cbt, s = Symbol.blank) → (∀ g ∈ gaps, ∀ s ∈ g, s = Symbol.blank) → (∀ s ∈ fgap, s = Symbol.blank) →
    xrev ≠ [] → (∀ s ∈ xrev, s ≠ Symbol.mark) →
    ∀ {Wtot Zf G Bround : Nat},
    cbt.length + (counterTail gaps fgap).length ≤ Wtot →
    z + triNat (gaps.length + 1) ≤ Zf →
    gaps.length ≤ G →
    (G + 1) * (3 * Wtot + 2 * xrev.length + 2 * Zf + 23) + 11 * Wtot + 21 ≤ Bround →
    ∃ (N : Nat) (cfin : List Symbol), (∀ s ∈ cfin, s = Symbol.blank) ∧ cfin ≠ [] ∧
      cfin.length ≤ cbt.length + (counterTail gaps fgap).length + 2 * (gaps.length + 1) ∧
      N ≤ (gaps.length + 1) * (Bround + 1) + 1 ∧
      steps outerLoop
        ⟨MachineState.running outerBody.start,
          ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail gaps fgap ++ Symbol.mark :: Rtail⟩⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨cfin.reverse ++ Symbol.mark ::
              (xrev ++ Symbol.mark :: List.replicate (z + triNat (gaps.length + 1)) Symbol.zero),
              Symbol.mark, Rtail⟩⟩
      ∧ (∀ i < N, ∃ q, (steps outerLoop
          ⟨MachineState.running outerBody.start,
            ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail gaps fgap ++ Symbol.mark :: Rtail⟩⟩ i).state = MachineState.running q) := by
  intro gaps
  induction gaps with
  | nil =>
      intro cbt xrev fgap z Rtail h_cbt h_gaps h_fgap h_xrev_ne h_xrev_mf Wtot Zf G Bround hWtot hZf hG hBround
      obtain ⟨M, hMcfg, hMrun⟩ := outerBody_run_nil cbt xrev fgap z Rtail h_cbt h_fgap h_xrev_ne h_xrev_mf
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
        cases M with
        | zero => rw [steps_zero] at hMcfg; exact absurd (congrArg Config.state hMcfg) (by simp)
        | succ N => exact ⟨N, rfl⟩
      have hrun' : ∀ i ≤ N, ∃ q, (steps outerBody
          ⟨MachineState.running outerBody.start,
            ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ i).state = MachineState.running q :=
        fun i hi => hMrun i (by omega)
      have hnoexit := outerBody_noexit
        ((Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero))
        (counterTail [] fgap ++ Symbol.mark :: Rtail)
      have hNB : N + 1 ≤ Bround := by
        refine run_count_le_runBounded outerBody
          (outerBody_nil_runBounded cbt xrev fgap z Rtail h_cbt h_fgap h_xrev_ne h_xrev_mf
            (B := Bround) ?_)
          (congrArg Config.state hMcfg) (fun i hi => hMrun i hi)
        have hct : (counterTail [] fgap).length = fgap.length := rfl
        have hpos : 3 * Wtot + 2 * xrev.length + 2 * Zf + 23
            ≤ (G + 1) * (3 * Wtot + 2 * xrev.length + 2 * Zf + 23) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos G)
        rw [hct] at hWtot
        simp only [List.length_nil, triNat] at hZf
        omega
      refine ⟨(N + 1) + 1, cbt ++ Symbol.blank :: Symbol.blank :: fgap, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs
        simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hc | rfl | rfl | hf
        · exact h_cbt s hc
        · rfl
        · rfl
        · exact h_fgap s hf
      · exact fun h => by simpa using congrArg List.length h
      · simp only [List.length_append, List.length_cons, List.length_nil,
          show (counterTail [] fgap).length = fgap.length from rfl]; omega
      · simp only [List.length_nil]; omega
      · unfold outerLoop
        rw [steps_add, loop_with_exit_runs_body_then_loops outerBody Symbol.mark _ N hrun'
            (fun i hi => hnoexit i) (congrArg Config.state hMcfg),
          show (steps outerBody
              ⟨MachineState.running outerBody.start,
                ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
                  Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ (N + 1)).tape
              = ⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
                  (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩
            from congrArg Config.tape hMcfg]
        rw [show z + triNat (([] : List (List Symbol)).length + 1) = z + 1 from by simp [triNat]]
        exact step_loop_with_exit_exit outerBody Symbol.mark _ rfl
      · intro i hi
        exact loop_with_exit_running_single outerBody Symbol.mark _ N hrun'
          (fun i hi => hnoexit i) (congrArg Config.state hMcfg) i (by omega)
  | cons g gs ih =>
      intro cbt xrev fgap z Rtail h_cbt h_gaps h_fgap h_xrev_ne h_xrev_mf Wtot Zf G Bround hWtot hZf hG hBround
      have h_g : ∀ s ∈ g, s = Symbol.blank := h_gaps g (by simp)
      have h_gs : ∀ g' ∈ gs, ∀ s ∈ g', s = Symbol.blank :=
        fun g' hg' => h_gaps g' (List.mem_cons_of_mem g hg')
      obtain ⟨M, hMcfg, hMrun⟩ := outerBody_run_cons cbt g xrev gs fgap z Rtail h_cbt h_g h_gs h_fgap h_xrev_ne h_xrev_mf
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
        cases M with
        | zero => rw [steps_zero] at hMcfg; exact absurd (congrArg Config.state hMcfg) (by simp)
        | succ N => exact ⟨N, rfl⟩
      obtain ⟨cbt'', hcb''_eq, hcb''_blank⟩ :
          ∃ t, (cbt ++ Symbol.blank :: Symbol.blank :: g = Symbol.blank :: t) ∧ (∀ s ∈ t, s = Symbol.blank) := by
        cases cbt with
        | nil => exact ⟨Symbol.blank :: g, rfl, by
            intro s hs; rcases List.mem_cons.mp hs with h | h
            · exact h
            · exact h_g s h⟩
        | cons c cs =>
            have hc : c = Symbol.blank := h_cbt c (by simp)
            refine ⟨cs ++ Symbol.blank :: Symbol.blank :: g, by rw [hc]; rfl, ?_⟩
            intro s hs; simp only [List.mem_append, List.mem_cons] at hs
            rcases hs with hcs | rfl | rfl | hg
            · exact h_cbt s (by simp [hcs])
            · rfl
            · rfl
            · exact h_g s hg
      have hcb''_len : cbt''.length = cbt.length + g.length + 1 := by
        have := congrArg List.length hcb''_eq
        simp only [List.length_append, List.length_cons] at this; omega
      have hct_cons : (counterTail (g :: gs) fgap).length
          = g.length + 1 + (counterTail gs fgap).length := by
        simp only [counterTail, List.length_append, List.length_cons]; omega
      -- propagated invariants for ih
      have hWtot' : cbt''.length + (counterTail gs fgap).length ≤ Wtot := by
        rw [hcb''_len]; rw [hct_cons] at hWtot; omega
      have hZf' : (z + (g :: gs).length + 1) + triNat (gs.length + 1) ≤ Zf := by
        simp only [List.length_cons, triNat] at hZf ⊢; omega
      have hG' : gs.length ≤ G := by simp only [List.length_cons] at hG; omega
      obtain ⟨M'', cfin, hcfin_blank, hcfin_ne, hcfin_len, hM''bound, hM''cfg, hM''run⟩ :=
        ih cbt'' xrev fgap (z + (g :: gs).length + 1) Rtail hcb''_blank h_gs h_fgap h_xrev_ne h_xrev_mf
          hWtot' hZf' hG' hBround
      have hrun' : ∀ i ≤ N, ∃ q, (steps outerBody
          ⟨MachineState.running outerBody.start,
            ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩⟩ i).state = MachineState.running q :=
        fun i hi => hMrun i (by omega)
      have hnoexit := outerBody_noexit
        ((Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero))
        (counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail)
      -- bound this round's body
      have hNB : N + 1 ≤ Bround := by
        refine run_count_le_runBounded outerBody
          (outerBody_cons_runBounded cbt g xrev gs fgap z Rtail h_cbt h_g h_gs h_fgap h_xrev_ne h_xrev_mf
            (B := Bround) ?_)
          (congrArg Config.state hMcfg) (fun i hi => hMrun i hi)
        have hpc : (processedCb (g :: gs) fgap (Symbol.blank :: cbt)).length
            = cbt.length + g.length + (counterTail gs fgap).length + 3 := by
          rw [processedCb_eq]
          simp only [List.length_append, List.length_cons, processedTail_length, hct_cons]
          omega
        have hzl : z + (g :: gs).length ≤ Zf :=
          Nat.le_trans (Nat.add_le_add_left (le_triNat_succ _) z) hZf
        have hWtot2 := hWtot
        rw [hct_cons] at hWtot2
        have hfac : 2 * (processedCb (g :: gs) fgap (Symbol.blank :: cbt)).length
            + (counterTail (g :: gs) fgap).length + 2 * xrev.length + 2 * (z + (g :: gs).length) + 18 + 1
            ≤ 3 * Wtot + 2 * xrev.length + 2 * Zf + 23 := by
          rw [hpc, hct_cons]; omega
        have hmul : ((g :: gs).length + 1) *
              (2 * (processedCb (g :: gs) fgap (Symbol.blank :: cbt)).length
                + (counterTail (g :: gs) fgap).length + 2 * xrev.length + 2 * (z + (g :: gs).length) + 18 + 1)
            ≤ (G + 1) * (3 * Wtot + 2 * xrev.length + 2 * Zf + 23) :=
          Nat.mul_le_mul (by simp only [List.length_cons] at hG ⊢; omega) hfac
        have hlin : 4 * cbt.length + 4 * g.length + 2 * (processedTail gs fgap).length
            + (counterTail gs fgap).length + 19 ≤ 11 * Wtot + 21 := by
          rw [processedTail_length]; omega
        omega
      refine ⟨(N + 1) + M'', cfin, hcfin_blank, hcfin_ne, ?_, ?_, ?_, ?_⟩
      · -- cfin.length bound: propagate ih via hcb''_len + hct_cons
        rw [hcb''_len] at hcfin_len
        rw [hct_cons]; simp only [List.length_cons]; omega
      · -- (N+1)+M'' ≤ ((g::gs).length+1)*(Bround+1)+1
        simp only [List.length_cons] at hM''bound ⊢
        have hkey : (gs.length + 1 + 1) * (Bround + 1)
            = (gs.length + 1) * (Bround + 1) + (Bround + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · have h_iter : steps outerLoop
            ⟨MachineState.running outerBody.start,
              ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
                Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩⟩ (N + 1)
            = ⟨MachineState.running outerBody.start,
                ⟨(Symbol.blank :: cbt'').reverse ++ Symbol.mark ::
                  (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
                  Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩⟩ := by
          unfold outerLoop
          rw [loop_with_exit_runs_body_then_loops outerBody Symbol.mark _ N hrun'
              (fun i hi => hnoexit i) (congrArg Config.state hMcfg)]
          congr 1
          rw [congrArg Config.tape hMcfg, hcb''_eq]
        rw [steps_add, h_iter]
        refine hM''cfg.trans ?_
        rw [show (z + (g :: gs).length + 1) + triNat (gs.length + 1)
              = z + triNat ((g :: gs).length + 1) from by
            simp only [List.length_cons, triNat]; omega]
      · intro i hi
        rcases Nat.lt_or_ge i (N + 1) with hlt | hge
        · exact loop_with_exit_running_single outerBody Symbol.mark _ N hrun'
            (fun i hi => hnoexit i) (congrArg Config.state hMcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
          have h_iter : steps outerLoop
              ⟨MachineState.running outerBody.start,
                ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
                  Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩⟩ (N + 1)
              = ⟨MachineState.running outerBody.start,
                  ⟨(Symbol.blank :: cbt'').reverse ++ Symbol.mark ::
                    (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
                    Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩⟩ := by
            unfold outerLoop
            rw [loop_with_exit_runs_body_then_loops outerBody Symbol.mark _ N hrun'
                (fun i hi => hnoexit i) (congrArg Config.state hMcfg)]
            congr 1
            rw [congrArg Config.tape hMcfg, hcb''_eq]
          rw [steps_add, h_iter]
          exact hM''run i' (by omega)

-- ============================================================================
-- staticAndCleanup, sweepGap, phase3b1 / phase3a / phase1 bounds
-- ============================================================================

/-- `prependKZeros K` (K ≥ 1) accepts at exactly `K + 1`. -/
theorem prependKZeros_acceptsAt (K : Nat) (h_K : 0 < K) (L : List Symbol) (h : Symbol) (R : List Symbol) :
    (steps (prependKZeros K)
        ⟨MachineState.running (prependKZeros K).start, ⟨L, h, R⟩⟩ (K + 1)).state
      = MachineState.halted HaltState.accept := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  show (step (prependKZeros (K' + 1))
      (steps (prependKZeros (K' + 1))
        ⟨MachineState.running ⟨0, Nat.zero_lt_succ (K' + 1)⟩, ⟨L, h, R⟩⟩ (K' + 1))).state = _
  rw [prependKZeros_advance_state (K' + 1) (by omega) K' (by omega) L h R,
      step_prependKZeros_halt (K' + 1) (by omega)
        ⟨L.drop (K' + 1), (L.drop K').headD Symbol.blank, List.replicate K' Symbol.zero ++ h :: R⟩]

/-- **`prependKZeros K` step bound** (`K+1`). -/
theorem prependKZeros_runBounded (K : Nat) (h_K : 0 < K) (L : List Symbol) (h : Symbol) (R : List Symbol)
    {B : Nat} (hB : K + 1 ≤ B) :
    RunBounded (prependKZeros K) ⟨L, h, R⟩
      ⟨L.drop K, Symbol.zero, List.replicate (K - 1) Symbol.zero ++ h :: R⟩ B :=
  runBounded_of_run_halted (prependKZeros K) _ _ B (prependKZeros_run K h_K L h R)
    (steps_accept_mono (prependKZeros K) _ hB (prependKZeros_acceptsAt K h_K L h R))

/-- **mlwtm-prefix step bound** (mirror of `mlwtm_prefix_run`):
    `moveLeftOnce ; walkLeftToMark ; REST`, bound `|C| + 2 + Brest`. -/
theorem mlwtm_prefix_runBounded {k : Nat} (REST : TM k)
    (C Lrest Rtail : List Symbol) (tfin : Tape) {Brest B : Nat} (h_ne : C ≠ [])
    (h_mf : ∀ s ∈ C, s ≠ Symbol.mark)
    (hREST : RunBounded REST ⟨Lrest, Symbol.mark, C ++ Symbol.mark :: Rtail⟩ tfin Brest)
    (hB : C.length + 2 + Brest ≤ B) :
    RunBounded (seq moveLeftOnce (seq walkLeftToMark REST))
      ⟨C.reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩ tfin B := by
  obtain ⟨cInit, cLast, hC⟩ : ∃ a b, C = a ++ [b] :=
    (List.eq_nil_or_concat C).resolve_left h_ne |>.imp fun l ⟨b, h⟩ => ⟨b, by rw [h, List.concat_eq_append]⟩
  have hcLast_nm : cLast ≠ Symbol.mark := h_mf cLast (by rw [hC]; simp)
  have hcInit_mf : ∀ s ∈ cInit, s ≠ Symbol.mark := fun s hs => h_mf s (by rw [hC]; simp [hs])
  have hCrev : C.reverse = cLast :: cInit.reverse := by rw [hC, List.reverse_append]; simp
  have hcInit_len : cInit.length = C.length - 1 := by
    have := congrArg List.length hC; simp at this; omega
  have hA : RunBounded moveLeftOnce ⟨C.reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩
      ⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩ 1 :=
    runBounded_of_step moveLeftOnce _ _ 1
      ((step_moveLeftOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hCrev]; simp [Tape.moveLeft]))) (Nat.le_refl 1)
  have hBwlm : RunBounded walkLeftToMark
      ⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩
      ⟨Lrest, Symbol.mark, C ++ Symbol.mark :: Rtail⟩ (cInit.length + 2) := by
    have h := walkLeftToMark_runBounded cInit.reverse (Symbol.mark :: Rtail) cLast Lrest hcLast_nm
      (fun s hs => hcInit_mf s ((List.mem_reverse).mp hs)) (B := cInit.length + 2) (by simp)
    rw [show (cInit.reverse).reverse ++ cLast :: Symbol.mark :: Rtail
          = C ++ Symbol.mark :: Rtail from by rw [List.reverse_reverse, hC]; simp] at h
    exact h
  have hB_REST := seq_runBounded_compose walkLeftToMark REST _ _ _ (cInit.length + 2) Brest hBwlm hREST
  have hAll := seq_runBounded_compose moveLeftOnce (seq walkLeftToMark REST) _ _ _ 1
    ((cInit.length + 2) + Brest) hA hB_REST
  refine runBounded_mono ?_ hAll
  have hCpos : 1 ≤ C.length := by cases C with | nil => exact absurd rfl h_ne | cons => simp
  omega

/-- `sweepGap` halts at exactly `2g+3` with the parity-swept gap (`gapPat (g+1)`).
    Explicit-count companion to `sweepGap_run`. -/
theorem sweepGap_tape_at (g : Nat) : ∀ (rest R : List Symbol),
    steps sweepGap
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank, R⟩⟩ (2 * g + 3)
      = ⟨MachineState.halted HaltState.accept, ⟨rest, Symbol.mark, gapPat (g + 1) ++ R⟩⟩ := by
  induction g with
  | zero =>
      intro rest R
      show step sweepGap (step sweepGap (step sweepGap
          ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩⟩)) = _
      rw [step_sweepGap_0_blank ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩ rfl]
      have hm1 : ((⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩ : Tape).write Symbol.one).moveLeft
               = ⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ := by simp [Tape.write, Tape.moveLeft]
      rw [hm1, step_sweepGap_1_blank ⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ rfl]
      have hm2 : (⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ : Tape).moveLeft
               = ⟨rest, Symbol.mark, Symbol.blank :: Symbol.one :: R⟩ := by simp [Tape.moveLeft]
      rw [hm2, step_sweepGap_0_mark ⟨rest, Symbol.mark, Symbol.blank :: Symbol.one :: R⟩ rfl]
      simp [gapPat]
  | succ g ih =>
      intro rest R
      have hrep : List.replicate (2 * (g + 1) + 1) Symbol.blank ++ Symbol.mark :: rest
                = Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest) := by
        rw [show 2 * (g + 1) + 1 = (2 * g + 1) + 1 + 1 from by omega,
            List.replicate_succ, List.replicate_succ]; rfl
      have hc0 : steps sweepGap
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
              Symbol.blank, R⟩⟩ 2
        = ⟨MachineState.running ⟨0, by omega⟩,
            ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank,
              Symbol.blank :: Symbol.one :: R⟩⟩ := by
        show step sweepGap (step sweepGap
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                Symbol.blank, R⟩⟩) = _
        rw [step_sweepGap_0_blank _ rfl]
        have hm1 : ((⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                      Symbol.blank, R⟩ : Tape).write Symbol.one).moveLeft
                 = ⟨Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                     Symbol.blank, Symbol.one :: R⟩ := by simp [Tape.write, Tape.moveLeft]
        rw [hm1, step_sweepGap_1_blank _ rfl]
        have hm2 : (⟨Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                     Symbol.blank, Symbol.one :: R⟩ : Tape).moveLeft
                 = ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank,
                     Symbol.blank :: Symbol.one :: R⟩ := by simp [Tape.moveLeft]
        rw [hm2]
      rw [hrep, show 2 * (g + 1) + 3 = 2 + (2 * g + 3) from by omega, steps_add, hc0, ih]
      simp [gapPat, List.append_assoc]

/-- **`sweepGap` step bound** (`2g+3`). -/
theorem sweepGap_runBounded (g : Nat) (rest R : List Symbol) {B : Nat} (hB : 2 * g + 3 ≤ B) :
    RunBounded sweepGap
      ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank, R⟩
      ⟨rest, Symbol.mark, gapPat (g + 1) ++ R⟩ B :=
  runBounded_of_run_halted sweepGap _ _ B (sweepGap_run g rest R)
    (steps_accept_mono sweepGap _ hB (congrArg Config.state (sweepGap_tape_at g rest R)))

-- ============================================================================
-- phase1 front-half leaves + sox chain
-- ============================================================================

/-- `walkRightToBlank` step bound (`|right|+2`). -/
theorem walkRightToBlank_runBounded (left right : List Symbol) (head : Symbol)
    (h_head : head ≠ Symbol.blank) (h_right : ∀ s ∈ right, s ≠ Symbol.blank) {B : Nat}
    (hB : right.length + 2 ≤ B) :
    RunBounded walkRightToBlank ⟨left, head, right⟩ ⟨right.reverse ++ [head] ++ left, Symbol.blank, []⟩ B :=
  runBounded_of_parts walkRightToBlank _ (right.length + 2) _ B
    (walkRightToBlank_acceptsAt right h_head h_right)
    (walkRightToBlank_tape_at right h_head h_right)
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToBlank_running_at i left right head h_head h_right (by omega)⟩)
    hB

/-- `walkLeftToBlank` (interior blank) step bound (`|pre|+2`). -/
theorem walkLeftToBlank_interior_runBounded (pre rest right : List Symbol) (head : Symbol)
    (h_head : head ≠ Symbol.blank) (h_pre : ∀ s ∈ pre, s ≠ Symbol.blank) {B : Nat}
    (hB : pre.length + 2 ≤ B) :
    RunBounded walkLeftToBlank ⟨pre ++ Symbol.blank :: rest, head, right⟩
      ⟨rest, Symbol.blank, pre.reverse ++ head :: right⟩ B :=
  runBounded_of_parts walkLeftToBlank _ (pre.length + 2) _ B
    (walkLeftToBlank_interior_acceptsAt pre rest h_head h_pre)
    (walkLeftToBlank_interior_tape_at pre rest h_head h_pre)
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToBlank_interior_running_at i right pre rest head h_head h_pre (by omega)⟩)
    hB

/-- `writePairAndHalt` step bound (`2`). -/
theorem writePairAndHalt_runBounded (s1 s2 : Symbol) (t : Tape) {B : Nat} (hB : 2 ≤ B) :
    RunBounded (writePairAndHalt s1 s2) t (((t.write s1).moveRight).write s2) B :=
  runBounded_of_parts (writePairAndHalt s1 s2) t 2 _ B
    (congrArg Config.state (writePairAndHalt_config2 s1 s2 t))
    (congrArg Config.tape (writePairAndHalt_config2 s1 s2 t))
    (fun i hi => writePairAndHalt_running_le_one s1 s2 t i (by omega))
    hB

/-- `walkRightToNonblank` step bound (`K+2`). -/
theorem walkRightToNonblank_runBounded (left rest : List Symbol) (K : Nat) (fnb : Symbol)
    (h_fnb : fnb ≠ Symbol.blank) {B : Nat} (hB : K + 2 ≤ B) :
    RunBounded walkRightToNonblank
      ⟨left, Symbol.blank, List.replicate K Symbol.blank ++ [fnb] ++ rest⟩
      ⟨List.replicate (K + 1) Symbol.blank ++ left, fnb, rest⟩ B :=
  runBounded_of_parts walkRightToNonblank _ (K + 2) _ B
    (walkRightToNonblank_acceptsAt K fnb rest h_fnb)
    (walkRightToNonblank_tape_at K fnb rest h_fnb)
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToNonblank_running_at i left K fnb rest h_fnb (by omega)⟩)
    hB

/-- `sox_S56` bound (`|pre|+c'+4`): `walkLeftToBlank ; walkLeftToNonblank`. -/
theorem sox_S56_runBounded (pre : List Symbol) (c' : Nat) (b : Symbol)
    (bs right0 : List Symbol) (head0 : Symbol)
    (h_head0 : head0 ≠ Symbol.blank) (h_pre : ∀ s ∈ pre, s ≠ Symbol.blank)
    (h_b : b ≠ Symbol.blank) {B : Nat} (hB : pre.length + c' + 4 ≤ B) :
    RunBounded (seq walkLeftToBlank walkLeftToNonblank)
      ⟨pre ++ Symbol.blank :: (List.replicate c' Symbol.blank ++ [b] ++ bs), head0, right0⟩
      ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (pre.reverse ++ head0 :: right0)⟩ B := by
  have h1 := walkLeftToBlank_interior_runBounded pre
    (List.replicate c' Symbol.blank ++ [b] ++ bs) right0 head0 h_head0 h_pre (B := pre.length + 2) (Nat.le_refl _)
  have h2 := walkLeftToNonblank_runBounded (pre.reverse ++ head0 :: right0) c' b bs h_b (B := c' + 2) (Nat.le_refl _)
  refine runBounded_mono ?_ (seq_runBounded_compose walkLeftToBlank walkLeftToNonblank _ _ _ _ _ h1 h2)
  omega

/-- `sox_S456` bound (`|S|+c'+8`). -/
theorem sox_S456_runBounded (v b : Symbol) (S bs : List Symbol) (c' : Nat)
    (h_v : v ≠ Symbol.blank) (h_b : b ≠ Symbol.blank) (h_S : ∀ s ∈ S, s ≠ Symbol.blank)
    {B : Nat} (hB : S.length + c' + 8 ≤ B) :
    RunBounded (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))
      ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs), Symbol.blank, []⟩
      ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩ B := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  have h_pre56 : ∀ s ∈ v :: (S.reverse ++ [Symbol.mark]), s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact h_v
    · rcases List.mem_append.mp hs' with hs'' | hs''
      · exact h_S s (List.mem_reverse.mp hs'')
      · rcases List.mem_singleton.mp hs'' with rfl; exact h_mark
  have h_rev : (v :: (S.reverse ++ [Symbol.mark])).reverse ++ [Symbol.mark]
      = Symbol.mark :: (S ++ [v, Symbol.mark]) := by simp [List.reverse_append, List.reverse_reverse]
  have hWP : RunBounded (writePairAndHalt v Symbol.mark)
      ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs), Symbol.blank, []⟩
      ⟨(v :: (S.reverse ++ [Symbol.mark])) ++ Symbol.blank :: (List.replicate c' Symbol.blank ++ [b] ++ bs), Symbol.mark, []⟩ 2 := by
    refine runBounded_of_parts (writePairAndHalt v Symbol.mark) _ 2 _ 2
      (congrArg Config.state (writePairAndHalt_config2 v Symbol.mark _)) ?_
      (fun i hi => writePairAndHalt_running_le_one v Symbol.mark _ i (by omega)) (Nat.le_refl 2)
    show (steps (writePairAndHalt v Symbol.mark)
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs), Symbol.blank, []⟩⟩ 2).tape = _
    rw [writePairAndHalt_config2]; rfl
  have hS56 := sox_S56_runBounded (v :: (S.reverse ++ [Symbol.mark])) c' b bs [] Symbol.mark
    h_mark h_pre56 h_b (B := (v :: (S.reverse ++ [Symbol.mark])).length + c' + 4) (Nat.le_refl _)
  rw [h_rev] at hS56
  refine runBounded_mono ?_ (seq_runBounded_compose (writePairAndHalt v Symbol.mark)
    (seq walkLeftToBlank walkLeftToNonblank) _ _ _ 2 _ hWP hS56)
  simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil] at *
  omega

/-- `sox_S3456` bound (`2|S|+c'+10`). -/
theorem sox_S3456_runBounded (v b : Symbol) (S bs : List Symbol) (c' : Nat)
    (h_v : v ≠ Symbol.blank) (h_b : b ≠ Symbol.blank) (h_S : ∀ s ∈ S, s ≠ Symbol.blank)
    {B : Nat} (hB : 2 * S.length + c' + 10 ≤ B) :
    RunBounded (seq walkRightToBlank
        (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)))
      ⟨List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs, Symbol.mark, S⟩
      ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩ B := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  have hWRB := walkRightToBlank_runBounded (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs) S
    Symbol.mark h_mark h_S (B := S.length + 2) (Nat.le_refl _)
  have hS456 := sox_S456_runBounded v b S bs c' h_v h_b h_S (B := S.length + c' + 8) (Nat.le_refl _)
  refine runBounded_mono ?_ (seq_runBounded_compose walkRightToBlank
    (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)) _ _ _
    (S.length + 2) _ hWRB hS456)
  omega

/-- **`saveOneXBit` step bound** (mirror of `saveOneXBit_run`): uniform
    `2c + 2|S| + 12` (both `c`-cases). -/
theorem saveOneXBit_runBounded (v b : Symbol) (bs S : List Symbol) (c : Nat)
    (h_v : v ≠ Symbol.blank) (h_b : b ≠ Symbol.blank) (h_S : ∀ s ∈ S, s ≠ Symbol.blank)
    {B : Nat} (hB : 2 * c + 2 * S.length + 12 ≤ B) :
    RunBounded (saveOneXBit v)
      ⟨b :: bs, v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩
      ⟨bs, b, List.replicate (c + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩ B := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  -- writeAndHalt blank right: consume the bit, step onto the first scratch cell
  cases c with
  | zero =>
      have hWAH : RunBounded (writeAndHalt Symbol.blank Direction.right)
          ⟨b :: bs, v, List.replicate 0 Symbol.blank ++ [Symbol.mark] ++ S⟩
          ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩ 1 :=
        runBounded_of_step (writeAndHalt Symbol.blank Direction.right) _ _ 1
          ((step_writeAndHalt Symbol.blank Direction.right _).trans (congrArg
            (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
            (by simp [Tape.write, applyMove, Tape.moveRight]))) (Nat.le_refl 1)
      have hWRNB : RunBounded walkRightToNonblank
          ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩ ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩ 1 :=
        runBounded_of_step walkRightToNonblank _ _ 1
          (step_walkRightToNonblank_nonblank ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩ h_mark) (Nat.le_refl 1)
      have hS3456 := sox_S3456_runBounded v b S bs 0 h_v h_b h_S (B := 2 * S.length + 0 + 10) (Nat.le_refl _)
      have hInner := seq_runBounded_compose walkRightToNonblank
        (seq walkRightToBlank (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)))
        _ _ _ 1 _ hWRNB hS3456
      refine runBounded_mono ?_ (seq_runBounded_compose (writeAndHalt Symbol.blank Direction.right) _
        _ _ _ 1 _ hWAH hInner)
      omega
  | succ c'' =>
      have hWAH : RunBounded (writeAndHalt Symbol.blank Direction.right)
          ⟨b :: bs, v, List.replicate (c'' + 1) Symbol.blank ++ [Symbol.mark] ++ S⟩
          ⟨Symbol.blank :: b :: bs, Symbol.blank, List.replicate c'' Symbol.blank ++ [Symbol.mark] ++ S⟩ 1 :=
        runBounded_of_step (writeAndHalt Symbol.blank Direction.right) _ _ 1
          ((step_writeAndHalt Symbol.blank Direction.right _).trans (congrArg
            (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
            (by simp [Tape.write, applyMove, Tape.moveRight, List.replicate_succ]))) (Nat.le_refl 1)
      have hWRNB := walkRightToNonblank_runBounded (Symbol.blank :: b :: bs) S c'' Symbol.mark h_mark
        (B := c'' + 2) (Nat.le_refl _)
      have hS3456 := sox_S3456_runBounded v b S bs (c'' + 1) h_v h_b h_S
        (B := 2 * S.length + (c'' + 1) + 10) (Nat.le_refl _)
      rw [show List.replicate (c'' + 1 + 1) Symbol.blank ++ [b] ++ bs
            = List.replicate (c'' + 1) Symbol.blank ++ Symbol.blank :: b :: bs from by
          simp [List.replicate_succ', List.append_assoc]] at hS3456
      have hInner := seq_runBounded_compose walkRightToNonblank
        (seq walkRightToBlank (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)))
        _ _ _ (c'' + 2) _ hWRNB hS3456
      refine runBounded_mono ?_ (seq_runBounded_compose (writeAndHalt Symbol.blank Direction.right) _
        _ _ _ 1 _ hWAH hInner)
      omega

/-- **`rest2` step bound** (mirror of `rest2_run`): the 11-leaf cleanup tail,
    bound `c + 2|xt| + 2|cfin| + K' + 18`. -/
theorem rest2_runBounded (c : Nat) (h_c : 0 < c) (cfin xt : List Symbol) (xh : Symbol)
    (K' : Nat) (Rtail : List Symbol)
    (h_cfin : ∀ s ∈ cfin, s = Symbol.blank)
    (h_xnb : ∀ s ∈ (xh :: xt), s ≠ Symbol.blank) (h_xmf : ∀ s ∈ (xh :: xt), s ≠ Symbol.mark)
    {B : Nat} (hB : c + 2 * xt.length + 2 * cfin.length + K' + 18 ≤ B) :
    RunBounded (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros c)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce))))))))))
      ⟨List.replicate K' Symbol.zero, Symbol.mark,
        (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩
      ⟨[Symbol.blank], Symbol.zero,
        List.replicate (c + K' - 1) Symbol.zero ++ (xh :: xt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      B := by
  have h_xh_nb : xh ≠ Symbol.blank := h_xnb xh (by simp)
  have h_xt_nb : ∀ s ∈ xt, s ≠ Symbol.blank := fun s hs => h_xnb s (by simp [hs])
  have h_xrev_mf : ∀ s ∈ (xh :: xt).reverse, s ≠ Symbol.mark :=
    fun s hs => h_xmf s ((List.mem_reverse).mp hs)
  have h_cfin_mf : ∀ s ∈ cfin, s ≠ Symbol.mark := fun s hs => by rw [h_cfin s hs]; decide
  have h5 : RunBounded (writeAndHalt Symbol.zero Direction.stay)
      ⟨List.replicate K' Symbol.zero, Symbol.mark, (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩
      ⟨List.replicate K' Symbol.zero, Symbol.zero, (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩ 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.zero Direction.stay _) (Nat.le_refl 1)
  have h6 : RunBounded walkRightToMark
      ⟨List.replicate K' Symbol.zero, Symbol.zero, (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩
      ⟨(xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero, Symbol.mark, cfin ++ Symbol.mark :: Rtail⟩
      (xt.length + 3) := by
    have h := walkRightToMark_runBounded (List.replicate K' Symbol.zero) (xh :: xt).reverse Symbol.zero
      (cfin ++ Symbol.mark :: Rtail) (by decide) h_xrev_mf (B := xt.length + 3) (by simp)
    rw [List.reverse_reverse] at h; exact h
  have h7 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      ⟨(xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero, Symbol.mark, cfin ++ Symbol.mark :: Rtail⟩
      ⟨(xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero, Symbol.blank, cfin ++ Symbol.mark :: Rtail⟩ 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have h8 : RunBounded walkRightToMark
      ⟨(xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero, Symbol.blank, cfin ++ Symbol.mark :: Rtail⟩
      ⟨cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero), Symbol.mark, Rtail⟩
      (cfin.length + 2) :=
    walkRightToMark_runBounded ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero) cfin
      Symbol.blank Rtail (by decide) h_cfin_mf (Nat.le_refl _)
  have h9 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      ⟨cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero), Symbol.mark, Rtail⟩
      ⟨cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero), Symbol.blank, Rtail⟩ 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have h10 : RunBounded walkLeftToNonblank
      ⟨cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero), Symbol.blank, Rtail⟩
      ⟨xt ++ Symbol.zero :: List.replicate K' Symbol.zero, xh,
        List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ (cfin.length + 3) := by
    have h := walkLeftToNonblank_runBounded Rtail (cfin.length + 1) xh
      (xt ++ Symbol.zero :: List.replicate K' Symbol.zero) h_xh_nb (Nat.le_refl _)
    rw [show List.replicate (cfin.length + 1) Symbol.blank ++ [xh]
          ++ (xt ++ Symbol.zero :: List.replicate K' Symbol.zero)
        = cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero) from by
        rw [← allblank_reverse_snoc cfin h_cfin]; simp [List.append_assoc]] at h
    exact h
  have h11 : RunBounded walkLeftToBlank
      ⟨xt ++ Symbol.zero :: List.replicate K' Symbol.zero, xh, List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      ⟨[], Symbol.blank, Symbol.zero :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)⟩ (xt.length + K' + 3) := by
    have h := walkLeftToBlank_runBounded (xt ++ Symbol.zero :: List.replicate K' Symbol.zero)
      (List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) xh h_xh_nb
      (by intro s hs; simp only [List.mem_append, List.mem_cons] at hs
          rcases hs with h | rfl | h
          · exact h_xt_nb s h
          · decide
          · rw [List.eq_of_mem_replicate h]; decide)
      (B := xt.length + K' + 3) (by simp only [List.length_append, List.length_cons, List.length_replicate]; omega)
    rw [show (xt ++ Symbol.zero :: List.replicate K' Symbol.zero).reverse ++ [xh]
          ++ (List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
        = Symbol.zero :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse
            ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) from by
        simp [List.reverse_append, List.reverse_replicate, List.append_assoc, replicate_append_cons]] at h
    exact h
  have h12 : RunBounded moveRightOnce
      ⟨[], Symbol.blank, Symbol.zero :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)⟩
      ⟨[Symbol.blank], Symbol.zero, List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ 1 :=
    runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) (by simp [Tape.moveRight])))
      (Nat.le_refl 1)
  have hmerge : List.replicate (c - 1) Symbol.zero ++ Symbol.zero :: List.replicate K' Symbol.zero
      = List.replicate (c + K') Symbol.zero := by
    rw [replicate_append_cons, List.replicate_append_replicate, ← List.replicate_succ]; congr 1; omega
  have h13 : RunBounded (prependKZeros c)
      ⟨[Symbol.blank], Symbol.zero, List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      ⟨[], Symbol.zero, List.replicate (c + K') Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ (c + 1) := by
    have h := prependKZeros_runBounded c h_c [Symbol.blank] Symbol.zero
      (List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) (Nat.le_refl _)
    rw [show ([Symbol.blank] : List Symbol).drop c = [] from List.drop_eq_nil_of_le (by simp; omega),
        show List.replicate (c - 1) Symbol.zero ++ Symbol.zero :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
          = List.replicate (c + K') Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail from by
        simp only [List.append_assoc]; rw [← List.cons_append, ← List.append_assoc, hmerge]] at h
    exact h
  have h14 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      ⟨[], Symbol.zero, List.replicate (c + K') Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      ⟨[], Symbol.blank, List.replicate (c + K') Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have hmerge15 : Symbol.zero :: List.replicate (c + K' - 1) Symbol.zero
      = List.replicate (c + K') Symbol.zero := by rw [← List.replicate_succ]; congr 1; omega
  have h15 : RunBounded moveRightOnce
      ⟨[], Symbol.blank, List.replicate (c + K') Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      ⟨[Symbol.blank], Symbol.zero, List.replicate (c + K' - 1) Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ 1 := by
    have h := runBounded_of_step moveRightOnce
      (⟨[], Symbol.blank, Symbol.zero :: (List.replicate (c + K' - 1) Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)⟩ : Tape)
      (⟨[Symbol.blank], Symbol.zero, List.replicate (c + K' - 1) Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ : Tape) 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) (by simp [Tape.moveRight])))
      (Nat.le_refl 1)
    rw [show Symbol.zero :: (List.replicate (c + K' - 1) Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
          = List.replicate (c + K') Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail from by
        simp only [List.append_assoc]; rw [← List.cons_append, hmerge15]] at h
    exact h
  have hC14 := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) moveRightOnce _ _ _ _ _ h14 h15
  have hC13 := seq_runBounded_compose (prependKZeros c) _ _ _ _ _ _ h13 hC14
  have hC12 := seq_runBounded_compose moveRightOnce _ _ _ _ _ _ h12 hC13
  have hC11 := seq_runBounded_compose walkLeftToBlank _ _ _ _ _ _ h11 hC12
  have hC10 := seq_runBounded_compose walkLeftToNonblank _ _ _ _ _ _ h10 hC11
  have hC9 := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ _ _ h9 hC10
  have hC8 := seq_runBounded_compose walkRightToMark _ _ _ _ _ _ h8 hC9
  have hC7 := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ _ _ h7 hC8
  have hC6 := seq_runBounded_compose walkRightToMark _ _ _ _ _ _ h6 hC7
  have hAll := seq_runBounded_compose (writeAndHalt Symbol.zero Direction.stay) _ _ _ _ _ _ h5 hC6
  exact runBounded_mono (by omega) hAll

-- ============================================================================
-- Straight-line phase bounds (pattern validation): seedC
-- ============================================================================

/-- **`staticAndCleanup` step bound** (mirror of `staticAndCleanup_run`):
    two `mlwtm_prefix` around `rest2`, bound `c + 3|xrev| + 3|cfin| + K' + 23`. -/
theorem staticAndCleanup_runBounded (c : Nat) (h_c : 0 < c) (cfin xrev : List Symbol)
    (K' : Nat) (Rtail : List Symbol)
    (h_cfin_ne : cfin ≠ []) (h_cfin : ∀ s ∈ cfin, s = Symbol.blank)
    (h_xrev_ne : xrev ≠ [])
    (h_xnb : ∀ s ∈ xrev, s ≠ Symbol.blank) (h_xmf : ∀ s ∈ xrev, s ≠ Symbol.mark)
    {B : Nat} (hB : c + 3 * xrev.length + 3 * cfin.length + K' + 23 ≤ B) :
    RunBounded (staticAndCleanup c)
      ⟨cfin.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate K' Symbol.zero), Symbol.mark, Rtail⟩
      ⟨[Symbol.blank], Symbol.zero,
        List.replicate (c + K' - 1) Symbol.zero ++ xrev.reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      B := by
  obtain ⟨xh, xt, rfl⟩ : ∃ a b, xrev = a :: b := by
    cases xrev with | nil => exact absurd rfl h_xrev_ne | cons a b => exact ⟨a, b, rfl⟩
  have h_xrev_mf : ∀ s ∈ (xh :: xt).reverse, s ≠ Symbol.mark :=
    fun s hs => h_xmf s ((List.mem_reverse).mp hs)
  have h_cfin_mf : ∀ s ∈ cfin, s ≠ Symbol.mark := fun s hs => by rw [h_cfin s hs]; decide
  have hREST2 := rest2_runBounded c h_c cfin xt xh K' Rtail h_cfin h_xnb h_xmf
    (B := c + 2 * xt.length + 2 * cfin.length + K' + 18) (Nat.le_refl _)
  have hREST1 := mlwtm_prefix_runBounded _ (xh :: xt).reverse (List.replicate K' Symbol.zero)
    (cfin ++ Symbol.mark :: Rtail) _ (by simp) h_xrev_mf hREST2
    (B := (xh :: xt).reverse.length + 2 + (c + 2 * xt.length + 2 * cfin.length + K' + 18)) (Nat.le_refl _)
  rw [List.reverse_reverse] at hREST1
  refine runBounded_mono ?_ (mlwtm_prefix_runBounded _ cfin
    ((xh :: xt) ++ Symbol.mark :: List.replicate K' Symbol.zero) Rtail _ h_cfin_ne h_cfin_mf hREST1
    (B := cfin.length + 2 + ((xh :: xt).reverse.length + 2
      + (c + 2 * xt.length + 2 * cfin.length + K' + 18))) (Nat.le_refl _))
  simp only [List.length_reverse, List.length_cons] at hB ⊢
  omega

/-- **`rest2_runBounded` for `c = 0`** (no-op `prependKZeros 0`, output left
    `[blank, blank]`). Bound `2|xt| + 2|cfin| + K' + 18`. Requires `0 < K'`. -/
theorem rest2_runBounded_zero (cfin xt : List Symbol) (xh : Symbol)
    (K' : Nat) (hK' : 0 < K') (Rtail : List Symbol)
    (h_cfin : ∀ s ∈ cfin, s = Symbol.blank)
    (h_xnb : ∀ s ∈ (xh :: xt), s ≠ Symbol.blank) (h_xmf : ∀ s ∈ (xh :: xt), s ≠ Symbol.mark)
    {B : Nat} (hB : 2 * xt.length + 2 * cfin.length + K' + 18 ≤ B) :
    RunBounded (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 0)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce))))))))))
      ⟨List.replicate K' Symbol.zero, Symbol.mark,
        (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩
      ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
        List.replicate (K' - 1) Symbol.zero ++ (xh :: xt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      B := by
  have h_xh_nb : xh ≠ Symbol.blank := h_xnb xh (by simp)
  have h_xt_nb : ∀ s ∈ xt, s ≠ Symbol.blank := fun s hs => h_xnb s (by simp [hs])
  have h_xrev_mf : ∀ s ∈ (xh :: xt).reverse, s ≠ Symbol.mark :=
    fun s hs => h_xmf s ((List.mem_reverse).mp hs)
  have h_cfin_mf : ∀ s ∈ cfin, s ≠ Symbol.mark := fun s hs => by rw [h_cfin s hs]; decide
  have h5 : RunBounded (writeAndHalt Symbol.zero Direction.stay)
      ⟨List.replicate K' Symbol.zero, Symbol.mark, (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩
      ⟨List.replicate K' Symbol.zero, Symbol.zero, (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩ 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.zero Direction.stay _) (Nat.le_refl 1)
  have h6 : RunBounded walkRightToMark
      ⟨List.replicate K' Symbol.zero, Symbol.zero, (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩
      ⟨(xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero, Symbol.mark, cfin ++ Symbol.mark :: Rtail⟩
      (xt.length + 3) := by
    have h := walkRightToMark_runBounded (List.replicate K' Symbol.zero) (xh :: xt).reverse Symbol.zero
      (cfin ++ Symbol.mark :: Rtail) (by decide) h_xrev_mf (B := xt.length + 3) (by simp)
    rw [List.reverse_reverse] at h; exact h
  have h7 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      ⟨(xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero, Symbol.mark, cfin ++ Symbol.mark :: Rtail⟩
      ⟨(xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero, Symbol.blank, cfin ++ Symbol.mark :: Rtail⟩ 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have h8 : RunBounded walkRightToMark
      ⟨(xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero, Symbol.blank, cfin ++ Symbol.mark :: Rtail⟩
      ⟨cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero), Symbol.mark, Rtail⟩
      (cfin.length + 2) :=
    walkRightToMark_runBounded ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero) cfin
      Symbol.blank Rtail (by decide) h_cfin_mf (Nat.le_refl _)
  have h9 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      ⟨cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero), Symbol.mark, Rtail⟩
      ⟨cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero), Symbol.blank, Rtail⟩ 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have h10 : RunBounded walkLeftToNonblank
      ⟨cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero), Symbol.blank, Rtail⟩
      ⟨xt ++ Symbol.zero :: List.replicate K' Symbol.zero, xh,
        List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ (cfin.length + 3) := by
    have h := walkLeftToNonblank_runBounded Rtail (cfin.length + 1) xh
      (xt ++ Symbol.zero :: List.replicate K' Symbol.zero) h_xh_nb (Nat.le_refl _)
    rw [show List.replicate (cfin.length + 1) Symbol.blank ++ [xh]
          ++ (xt ++ Symbol.zero :: List.replicate K' Symbol.zero)
        = cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero) from by
        rw [← allblank_reverse_snoc cfin h_cfin]; simp [List.append_assoc]] at h
    exact h
  have h11 : RunBounded walkLeftToBlank
      ⟨xt ++ Symbol.zero :: List.replicate K' Symbol.zero, xh, List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      ⟨[], Symbol.blank, Symbol.zero :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)⟩ (xt.length + K' + 3) := by
    have h := walkLeftToBlank_runBounded (xt ++ Symbol.zero :: List.replicate K' Symbol.zero)
      (List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) xh h_xh_nb
      (by intro s hs; simp only [List.mem_append, List.mem_cons] at hs
          rcases hs with h | rfl | h
          · exact h_xt_nb s h
          · decide
          · rw [List.eq_of_mem_replicate h]; decide)
      (B := xt.length + K' + 3) (by simp only [List.length_append, List.length_cons, List.length_replicate]; omega)
    rw [show (xt ++ Symbol.zero :: List.replicate K' Symbol.zero).reverse ++ [xh]
          ++ (List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
        = Symbol.zero :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse
            ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) from by
        simp [List.reverse_append, List.reverse_replicate, List.append_assoc, replicate_append_cons]] at h
    exact h
  have h12 : RunBounded moveRightOnce
      ⟨[], Symbol.blank, Symbol.zero :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)⟩
      ⟨[Symbol.blank], Symbol.zero, List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ 1 :=
    runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) (by simp [Tape.moveRight])))
      (Nat.le_refl 1)
  -- c = 0 tail: no-op prepend, then wah blank ; moveRight (extra left blank)
  have hR : List.replicate K' Symbol.zero ++ (xh :: xt).reverse
        ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail
      = Symbol.zero :: (List.replicate (K' - 1) Symbol.zero ++ (xh :: xt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) := by
    obtain ⟨m, rfl⟩ : ∃ m, K' = m + 1 := ⟨K' - 1, by omega⟩
    simp [List.replicate_succ]
  have h13 : RunBounded (prependKZeros 0)
      ⟨[Symbol.blank], Symbol.zero, List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      ⟨[Symbol.blank], Symbol.zero, List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ 1 :=
    runBounded_of_step (prependKZeros 0) _ _ 1
      (by show step (prependKZeros 0) ⟨MachineState.running (prependKZeros 0).start, _⟩ = _
          unfold step; simp [prependKZeros, applyMove, Tape.write_read])
      (Nat.le_refl 1)
  have h14 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      ⟨[Symbol.blank], Symbol.zero, List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      ⟨[Symbol.blank], Symbol.blank, List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ 1 :=
    runBounded_of_step _ _ _ 1 (step_writeAndHalt Symbol.blank Direction.stay _) (Nat.le_refl 1)
  have h15 : RunBounded moveRightOnce
      ⟨[Symbol.blank], Symbol.blank, List.replicate K' Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      ⟨[Symbol.blank, Symbol.blank], Symbol.zero, List.replicate (K' - 1) Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ 1 := by
    have h := runBounded_of_step moveRightOnce
      (⟨[Symbol.blank], Symbol.blank, Symbol.zero :: (List.replicate (K' - 1) Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)⟩ : Tape)
      (⟨[Symbol.blank, Symbol.blank], Symbol.zero, List.replicate (K' - 1) Symbol.zero ++ (xh :: xt).reverse ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩ : Tape) 1
      ((step_moveRightOnce _).trans (congrArg
        (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) (by simp [Tape.moveRight])))
      (Nat.le_refl 1)
    rw [← hR] at h
    exact h
  have hC14 := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) moveRightOnce _ _ _ _ _ h14 h15
  have hC13 := seq_runBounded_compose (prependKZeros 0) _ _ _ _ _ _ h13 hC14
  have hC12 := seq_runBounded_compose moveRightOnce _ _ _ _ _ _ h12 hC13
  have hC11 := seq_runBounded_compose walkLeftToBlank _ _ _ _ _ _ h11 hC12
  have hC10 := seq_runBounded_compose walkLeftToNonblank _ _ _ _ _ _ h10 hC11
  have hC9 := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ _ _ h9 hC10
  have hC8 := seq_runBounded_compose walkRightToMark _ _ _ _ _ _ h8 hC9
  have hC7 := seq_runBounded_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ _ _ h7 hC8
  have hC6 := seq_runBounded_compose walkRightToMark _ _ _ _ _ _ h6 hC7
  have hAll := seq_runBounded_compose (writeAndHalt Symbol.zero Direction.stay) _ _ _ _ _ _ h5 hC6
  exact runBounded_mono (by omega) hAll

/-- **`staticAndCleanup_runBounded` for `c = 0`** (output left `[blank, blank]`).
    Bound `3|xrev| + 3|cfin| + K' + 23`. Requires `0 < K'`. -/
theorem staticAndCleanup_runBounded_zero (cfin xrev : List Symbol)
    (K' : Nat) (hK' : 0 < K') (Rtail : List Symbol)
    (h_cfin_ne : cfin ≠ []) (h_cfin : ∀ s ∈ cfin, s = Symbol.blank)
    (h_xrev_ne : xrev ≠ [])
    (h_xnb : ∀ s ∈ xrev, s ≠ Symbol.blank) (h_xmf : ∀ s ∈ xrev, s ≠ Symbol.mark)
    {B : Nat} (hB : 3 * xrev.length + 3 * cfin.length + K' + 23 ≤ B) :
    RunBounded (staticAndCleanup 0)
      ⟨cfin.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate K' Symbol.zero), Symbol.mark, Rtail⟩
      ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
        List.replicate (K' - 1) Symbol.zero ++ xrev.reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
      B := by
  obtain ⟨xh, xt, rfl⟩ : ∃ a b, xrev = a :: b := by
    cases xrev with | nil => exact absurd rfl h_xrev_ne | cons a b => exact ⟨a, b, rfl⟩
  have h_xrev_mf : ∀ s ∈ (xh :: xt).reverse, s ≠ Symbol.mark :=
    fun s hs => h_xmf s ((List.mem_reverse).mp hs)
  have h_cfin_mf : ∀ s ∈ cfin, s ≠ Symbol.mark := fun s hs => by rw [h_cfin s hs]; decide
  have hREST2 := rest2_runBounded_zero cfin xt xh K' hK' Rtail h_cfin h_xnb h_xmf
    (B := 2 * xt.length + 2 * cfin.length + K' + 18) (Nat.le_refl _)
  have hREST1 := mlwtm_prefix_runBounded _ (xh :: xt).reverse (List.replicate K' Symbol.zero)
    (cfin ++ Symbol.mark :: Rtail) _ (by simp) h_xrev_mf hREST2
    (B := (xh :: xt).reverse.length + 2 + (2 * xt.length + 2 * cfin.length + K' + 18)) (Nat.le_refl _)
  rw [List.reverse_reverse] at hREST1
  refine runBounded_mono ?_ (mlwtm_prefix_runBounded _ cfin
    ((xh :: xt) ++ Symbol.mark :: List.replicate K' Symbol.zero) Rtail _ h_cfin_ne h_cfin_mf hREST1
    (B := cfin.length + 2 + ((xh :: xt).reverse.length + 2
      + (2 * xt.length + 2 * cfin.length + K' + 18))) (Nat.le_refl _))
  simp only [List.length_reverse, List.length_cons] at hB ⊢
  omega

/-- **`seedC` step bound** (mirror of `seedC_run`). Halt time `= |gapPat (m+1)|
    + c + 3` (moveRightOnce `1` + walkRightToMark `tl+2` + addCOnes `c+1`). -/
theorem seedC_runBounded (c : Nat) (L : List Symbol) (m : Nat) {B : Nat}
    (hB : (gapPat (m + 1)).length + c + 3 ≤ B) :
    RunBounded (seedC c)
      ⟨L ++ [Symbol.mark], Symbol.mark, gapPat (m + 1) ++ [Symbol.mark]⟩
      ⟨List.replicate c Symbol.one ++ (gapPat (m + 1)).reverse ++ Symbol.mark :: (L ++ [Symbol.mark]),
        Symbol.mark, []⟩
      B := by
  obtain ⟨tl, hgap, htlmf⟩ := gapPat_succ_blank_head m
  rw [hgap] at hB ⊢
  have hlen : (Symbol.blank :: tl).length = tl.length + 1 := rfl
  -- moveRightOnce (one step)
  have hMR : RunBounded moveRightOnce
      ⟨L ++ [Symbol.mark], Symbol.mark, (Symbol.blank :: tl) ++ [Symbol.mark]⟩
      ⟨Symbol.mark :: (L ++ [Symbol.mark]), Symbol.blank, tl ++ [Symbol.mark]⟩ 1 :=
    runBounded_of_step moveRightOnce _ _ 1
      ((step_moveRightOnce _).trans
        (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
          (by simp [Tape.moveRight]))) (Nat.le_refl 1)
  -- walkRightToMark over tl
  have hWRM : RunBounded walkRightToMark
      ⟨Symbol.mark :: (L ++ [Symbol.mark]), Symbol.blank, tl ++ [Symbol.mark]⟩
      ⟨tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark]), Symbol.mark, []⟩
      (tl.length + 2) :=
    runBounded_of_parts walkRightToMark _ (tl.length + 2) _ _
      (walkRightToMark_acceptsAt tl (Symbol.mark :: (L ++ [Symbol.mark])) Symbol.blank [] (by decide) htlmf)
      (walkRightToMark_tape_at tl (Symbol.mark :: (L ++ [Symbol.mark])) Symbol.blank [] (by decide) htlmf)
      (fun i hi => ⟨⟨0, by omega⟩, walkRightToMark_running_at i (Symbol.mark :: (L ++ [Symbol.mark]))
        tl Symbol.blank [] (by decide) htlmf (by omega)⟩)
      (Nat.le_refl _)
  -- addCOnes c
  have hAdd : RunBounded (addCOnes c)
      ⟨tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark]), Symbol.mark, []⟩
      ⟨List.replicate c Symbol.one ++ (tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark])),
        Symbol.mark, []⟩
      (c + 1) :=
    runBounded_of_parts (addCOnes c) _ (c + 1) _ _
      (addCOnes_acceptsAt c _ _) (addCOnes_tape c _ _) (addCOnes_running c _ _) (Nat.le_refl _)
  -- compose: seedC = seq (seq moveRightOnce walkRightToMark) (addCOnes c)
  have hNav := seq_runBounded_compose moveRightOnce walkRightToMark _ _ _ 1 (tl.length + 2) hMR hWRM
  have hSeed := seq_runBounded_compose (seq moveRightOnce walkRightToMark) (addCOnes c)
    _ _ _ (1 + (tl.length + 2)) (c + 1) hNav hAdd
  -- bridge the output tape (reverse_cons) and lift the bound
  have hbridge : (List.replicate c Symbol.one ++
        (tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark])))
      = List.replicate c Symbol.one ++ (Symbol.blank :: tl).reverse ++ Symbol.mark :: (L ++ [Symbol.mark]) := by
    simp [List.reverse_cons, List.append_assoc]
  rw [hbridge] at hSeed
  exact runBounded_mono (by omega) hSeed

-- ============================================================================
-- Polynomial end-game: the flat polynomial `flat 4 B` dominates `P + k`.
--
-- The s-m-n witness uses `q_smn := flat 4 ((e+c+1)²+1)`. Clause (2) needs
-- `eval q_smn (k+e+c+|x|) ≥ N_prep + k`. Since a TM never accepts at step 0,
-- the relevant `k ≥ 1`, so the eval argument `s = k+e+c+|x| ≥ (c+|x|)+1`.
-- ============================================================================

/-- Closed form of `eval (flat 4 B) s` (Horner expanded; products grouped
    right to avoid needing `ring`, which is unavailable in this core-only tree). -/
theorem eval_flat4 (B s : Nat) :
    Polynomial.eval (Polynomial.flat 4 B) s
      = B + B * s + B * (s*s) + B * (s*(s*s)) + B * (s*(s*(s*s))) := by
  show B + s * (B + s * (B + s * (B + s * (B + s * 0)))) = _
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_comm,
    Nat.mul_left_comm, Nat.add_assoc]

/-- **Flat-polynomial domination.** If `k ≤ B*s` and `P` is bounded by the
    `{1, s², s³, s⁴}` terms of `eval (flat 4 B) s`, then
    `P + k ≤ eval (flat 4 B) s` (the `B*s` term absorbs `k`).

    Used with `B = (e+c+1)²+1`, `s = k+e+c+|x|`, `P = N_prep` bound. -/
theorem flat4_dominates {B s P k : Nat}
    (hk : k ≤ B * s)
    (hP : P ≤ B + B * (s*s) + B * (s*(s*s)) + B * (s*(s*(s*s)))) :
    P + k ≤ Polynomial.eval (Polynomial.flat 4 B) s := by
  rw [eval_flat4]
  have : P + k ≤ (B + B * (s*s) + B * (s*(s*s)) + B * (s*(s*(s*s)))) + B * s :=
    Nat.add_le_add hP hk
  omega

-- ============================================================================
-- phase1Body / phase1Loop / phase1Setup / phase1 bounds (item 10b, layer up)
-- ============================================================================

/-- **Phase-1 loop body, bounded** (mirror of `phase1Body_run`, RunBounded
    form). One dispatch step + `saveOneXBit`'s `2c+2|S|+12` ⇒ bound `2c+2|S|+13`. -/
theorem phase1Body_runBounded (v b : Symbol) (bs S : List Symbol) (c : Nat)
    (h_v : v = Symbol.zero ∨ v = Symbol.one) (h_b : b ≠ Symbol.blank)
    (h_S : ∀ s ∈ S, s ≠ Symbol.blank) {B : Nat}
    (hB : 2 * c + 2 * S.length + 13 ≤ B) :
    RunBounded phase1OuterLoopBody
      ⟨b :: bs, v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩
      ⟨bs, b, List.replicate (c + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩
      B := by
  rcases h_v with rfl | rfl
  · -- v = zero
    obtain ⟨Nsox, hsoxle, hsoxcfg, hsoxrun⟩ :=
      saveOneXBit_runBounded Symbol.zero b bs S c (by decide) h_b h_S
        (B := 2 * c + 2 * S.length + 12) (Nat.le_refl _)
    have hstep1 : steps phase1OuterLoopBody
        ⟨MachineState.running phase1OuterLoopBody.start,
          ⟨b :: bs, Symbol.zero, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ 1
        = ⟨MachineState.running ⟨1 + (saveOneXBit Symbol.zero).start.val,
            by have := (saveOneXBit Symbol.zero).start.isLt; omega⟩,
           ⟨b :: bs, Symbol.zero, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ :=
      step_dispatch_by_bit_zero (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one) _ rfl
    refine ⟨1 + Nsox, by omega, ?_, ?_⟩
    · rw [steps_add, hstep1]
      exact (steps_dispatch_mzero (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
              ⟨MachineState.running (saveOneXBit Symbol.zero).start,
                ⟨b :: bs, Symbol.zero, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ Nsox).trans
        (by rw [hsoxcfg]; rfl)
    · intro i hi
      rcases i with _ | i'
      · exact ⟨_, rfl⟩
      · rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1]
        obtain ⟨q', hq'⟩ := hsoxrun i' (by omega)
        exact ⟨_, (congrArg Config.state
          (steps_dispatch_mzero (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
            ⟨MachineState.running (saveOneXBit Symbol.zero).start,
              ⟨b :: bs, Symbol.zero, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i')).trans
          (by rw [hq']; rfl)⟩
  · -- v = one
    obtain ⟨Nsox, hsoxle, hsoxcfg, hsoxrun⟩ :=
      saveOneXBit_runBounded Symbol.one b bs S c (by decide) h_b h_S
        (B := 2 * c + 2 * S.length + 12) (Nat.le_refl _)
    have hstep1 : steps phase1OuterLoopBody
        ⟨MachineState.running phase1OuterLoopBody.start,
          ⟨b :: bs, Symbol.one, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ 1
        = ⟨MachineState.running ⟨1 + (1 + (1 + (1 + (2 + (1 + 1))))) + (saveOneXBit Symbol.one).start.val,
            by have := (saveOneXBit Symbol.one).start.isLt; omega⟩,
           ⟨b :: bs, Symbol.one, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ :=
      step_dispatch_by_bit_one (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one) _ rfl
    refine ⟨1 + Nsox, by omega, ?_, ?_⟩
    · rw [steps_add, hstep1]
      exact (steps_dispatch_mone (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
              ⟨MachineState.running (saveOneXBit Symbol.one).start,
                ⟨b :: bs, Symbol.one, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ Nsox).trans
        (by rw [hsoxcfg]; rfl)
    · intro i hi
      rcases i with _ | i'
      · exact ⟨_, rfl⟩
      · rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1]
        obtain ⟨q', hq'⟩ := hsoxrun i' (by omega)
        exact ⟨_, (congrArg Config.state
          (steps_dispatch_mone (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
            ⟨MachineState.running (saveOneXBit Symbol.one).start,
              ⟨b :: bs, Symbol.one, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i')).trans
          (by rw [hq']; rfl)⟩

/-- **Phase-1 outer loop, bounded** (mirror of `phase1Loop_run` for halt/tape
    and built-in running, threading a uniform per-iteration body bound `Bbody`).
    Width invariants `Wc := c + |bits|`, `Ws := |S| + 2|bits|` are preserved by
    the cons recursion, so each iteration's body bound `2(c+i)+2|S_i|+13 ≤ Bbody`.
    Total bound `|bits| * Bbody + 1`. -/
theorem phase1Loop_runBounded : ∀ (bits : List Symbol) (c : Nat) (S : List Symbol),
    (∀ v ∈ bits, v = Symbol.zero ∨ v = Symbol.one) → (∀ s ∈ S, s ≠ Symbol.blank) →
    ∀ {Wc Ws Bbody : Nat},
    c + bits.length ≤ Wc → S.length + 2 * bits.length ≤ Ws → 2 * Wc + 2 * Ws + 13 ≤ Bbody →
    ∃ M, M ≤ bits.length * Bbody + 1 ∧
      steps phase1Loop ⟨MachineState.running phase1OuterLoopBody.start,
        (match bits with
         | [] => ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩
         | v :: rest => ⟨rest ++ [Symbol.mark], v,
             List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩)⟩ M
        = ⟨MachineState.halted HaltState.accept,
            ⟨[], Symbol.mark, List.replicate (c + bits.length) Symbol.blank ++ [Symbol.mark]
              ++ (S ++ pairsOf bits)⟩⟩
      ∧ (∀ i < M, ∃ q, (steps phase1Loop ⟨MachineState.running phase1OuterLoopBody.start,
          (match bits with
           | [] => ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩
           | v :: rest => ⟨rest ++ [Symbol.mark], v,
               List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩)⟩ i).state
          = MachineState.running q) := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  intro bits
  induction bits with
  | nil =>
      intro c S _ _ Wc Ws Bbody _ _ _
      refine ⟨1, by simp, ?_, ?_⟩
      · show step (loop_with_exit phase1OuterLoopBody Symbol.mark)
          ⟨MachineState.running phase1OuterLoopBody.start,
            ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ = _
        rw [step_loop_with_exit_exit phase1OuterLoopBody Symbol.mark
            ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩ rfl]
        simp [pairsOf]
      · intro i hi
        obtain rfl : i = 0 := by omega
        exact ⟨_, rfl⟩
  | cons v rest ih =>
      intro c S h_bits h_S Wc Ws Bbody hWc hWs hBbody
      have h_v : v = Symbol.zero ∨ v = Symbol.one := h_bits v (by simp)
      have h_rest : ∀ w ∈ rest, w = Symbol.zero ∨ w = Symbol.one :=
        fun w hw => h_bits w (List.mem_cons_of_mem v hw)
      have h_v_nb : v ≠ Symbol.blank := by rcases h_v with rfl | rfl <;> decide
      have h_S' : ∀ s ∈ S ++ [v, Symbol.mark], s ≠ Symbol.blank := by
        intro s hs
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with h | rfl | rfl
        · exact h_S s h
        · exact h_v_nb
        · exact h_mark
      have hWc' : (c + 1) + rest.length ≤ Wc := by
        simp only [List.length_cons] at hWc; omega
      have hWs' : (S ++ [v, Symbol.mark]).length + 2 * rest.length ≤ Ws := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hWs ⊢; omega
      cases rest with
      | nil =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ := phase1Body_run v Symbol.mark [] S c h_v h_mark h_S
          obtain ⟨M', hM'le, hM'halt, hM'run⟩ :=
            ih (c + 1) (S ++ [v, Symbol.mark]) h_rest h_S' hWc' hWs' hBbody
          have hNle : N + 1 ≤ Bbody := by
            have h1 : N + 1 ≤ 2 * c + 2 * S.length + 13 :=
              run_count_le_runBounded phase1OuterLoopBody
                (phase1Body_runBounded v Symbol.mark [] S c h_v h_mark h_S
                  (B := 2 * c + 2 * S.length + 13) (Nat.le_refl _))
                (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
            simp only [List.length_cons, List.length_nil] at hWc hWs
            omega
          have hsingle := loop_with_exit_running_single phase1OuterLoopBody Symbol.mark
            ⟨MachineState.running phase1OuterLoopBody.start,
              ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
            N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)
          have h_iter : steps phase1Loop
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ (N + 1)
              = ⟨MachineState.running phase1OuterLoopBody.start,
                  ⟨[], Symbol.mark, List.replicate (c + 1) Symbol.blank ++ [Symbol.mark]
                    ++ (S ++ [v, Symbol.mark])⟩⟩ := by
            unfold phase1Loop
            rw [loop_with_exit_runs_body_then_loops phase1OuterLoopBody Symbol.mark
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)]
            congr 1
            exact (congrArg Config.tape hcfg).trans (by simp [List.append_assoc])
          have hhalt : steps phase1Loop
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
                ((N + 1) + M')
              = ⟨MachineState.halted HaltState.accept,
                  ⟨[], Symbol.mark, List.replicate (c + (v :: []).length) Symbol.blank ++ [Symbol.mark]
                    ++ (S ++ pairsOf (v :: []))⟩⟩ := by
            rw [steps_add, h_iter]
            refine hM'halt.trans ?_
            simp [pairsOf, List.append_assoc] <;> omega
          have hrunning : ∀ i < (N + 1) + M', ∃ q, (steps phase1Loop
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i).state
              = MachineState.running q := by
            intro i hi
            rcases Nat.lt_or_ge i (N + 1) with hlt | hge
            · exact hsingle i (by omega)
            · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
              rw [steps_add, h_iter]
              exact hM'run i' (by omega)
          refine ⟨(N + 1) + M', ?_, hhalt, hrunning⟩
          simp only [List.length_cons, List.length_nil] at hM'le ⊢
          omega
      | cons r rest' =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ :=
            phase1Body_run v r (rest' ++ [Symbol.mark]) S c h_v
              (by rcases h_rest r (by simp) with rfl | rfl <;> decide) h_S
          obtain ⟨M', hM'le, hM'halt, hM'run⟩ :=
            ih (c + 1) (S ++ [v, Symbol.mark]) h_rest h_S' hWc' hWs' hBbody
          have hNle : N + 1 ≤ Bbody := by
            have h1 : N + 1 ≤ 2 * c + 2 * S.length + 13 :=
              run_count_le_runBounded phase1OuterLoopBody
                (phase1Body_runBounded v r (rest' ++ [Symbol.mark]) S c h_v
                  (by rcases h_rest r (by simp) with rfl | rfl <;> decide) h_S
                  (B := 2 * c + 2 * S.length + 13) (Nat.le_refl _))
                (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
            simp only [List.length_cons, List.length_nil] at hWc hWs
            omega
          have hsingle := loop_with_exit_running_single phase1OuterLoopBody Symbol.mark
            ⟨MachineState.running phase1OuterLoopBody.start,
              ⟨(r :: rest') ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
            N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)
          have h_iter : steps phase1Loop
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨(r :: rest') ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
                (N + 1)
              = ⟨MachineState.running phase1OuterLoopBody.start,
                  ⟨rest' ++ [Symbol.mark], r, List.replicate (c + 1) Symbol.blank ++ [Symbol.mark]
                    ++ (S ++ [v, Symbol.mark])⟩⟩ := by
            unfold phase1Loop
            rw [loop_with_exit_runs_body_then_loops phase1OuterLoopBody Symbol.mark
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨(r :: rest') ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)]
            congr 1
            exact (congrArg Config.tape hcfg).trans (by simp [List.append_assoc])
          have hhalt : steps phase1Loop
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨(r :: rest') ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
                ((N + 1) + M')
              = ⟨MachineState.halted HaltState.accept,
                  ⟨[], Symbol.mark, List.replicate (c + (v :: r :: rest').length) Symbol.blank
                    ++ [Symbol.mark] ++ (S ++ pairsOf (v :: r :: rest'))⟩⟩ := by
            rw [steps_add, h_iter]
            refine hM'halt.trans ?_
            simp [pairsOf, List.append_assoc]
            rw [show c + (rest'.length + 1 + 1) = (c + 1) + (rest'.length + 1) from by omega]
          have hrunning : ∀ i < (N + 1) + M', ∃ q, (steps phase1Loop
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨(r :: rest') ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
                i).state
              = MachineState.running q := by
            intro i hi
            rcases Nat.lt_or_ge i (N + 1) with hlt | hge
            · exact hsingle i (by omega)
            · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
              rw [steps_add, h_iter]
              exact hM'run i' (by omega)
          refine ⟨(N + 1) + M', ?_, hhalt, hrunning⟩
          simp only [List.length_cons] at hM'le ⊢
          have hkey : (rest'.length + 1 + 1) * Bbody
              = (rest'.length + 1) * Bbody + Bbody := by
            rw [Nat.add_mul, Nat.one_mul]
          omega

/-- **Phase-1 setup, bounded** (mirror of `phase1Setup_run`, RunBounded form).
    The 4-leaf straight-line setup runs for `rest.length + 5` steps. -/
theorem phase1Setup_runBounded (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) {B : Nat}
    (hB : rest.length + 5 ≤ B) :
    RunBounded phase1Setup (initTape (b :: rest))
      ((⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark, []⟩ : Tape).moveLeft) B := by
  obtain ⟨hrun, hacc, htape⟩ := phase1Setup_run b rest
  exact runBounded_of_parts phase1Setup (initTape (b :: rest)) (rest.length + 5) _ B
    hacc htape (fun i hi => hrun i (by omega)) hB

/-- **Phase 1, bounded** (mirror of `phase1_run`, RunBounded form). Composes
    `phase1Setup_runBounded` (`|x|+4` steps, `x = b :: rest`) with
    `phase1Loop_runBounded` (`|x| * (6|x|+13) + 1` steps) via
    `seq_runBounded_compose`. Total bound `6|x|² + 14|x| + 5`. -/
theorem phase1_runBounded (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) {B : Nat}
    (hB : (rest.length + 5)
        + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1) ≤ B) :
    RunBounded phase1 (initTape (b :: rest))
      ⟨[], Symbol.mark, List.replicate (rest.length + 1) Symbol.blank ++ [Symbol.mark]
        ++ pairsOf ((b :: rest).map bitToSymbol).reverse⟩ B := by
  obtain ⟨v, rest_b, hys⟩ : ∃ v rest_b, ((b :: rest).map bitToSymbol).reverse = v :: rest_b := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exfalso; have hl := congrArg List.length h
             simp [List.length_reverse, List.length_map] at hl
    | cons v rest_b => exact ⟨v, rest_b, rfl⟩
  have hbits : ∀ w ∈ v :: rest_b, w = Symbol.zero ∨ w = Symbol.one := by
    rw [← hys]; intro w hw
    rw [List.mem_reverse, List.mem_map] at hw
    obtain ⟨b', _, rfl⟩ := hw; cases b' <;> simp [bitToSymbol]
  -- length of the bit list = |x| = rest.length + 1
  have hL : (v :: rest_b).length = rest.length + 1 := by
    have := congrArg List.length hys
    simp only [List.length_reverse, List.length_map, List.length_cons] at this ⊢
    omega
  -- setup output tape = the loop's input config (cons-reduced)
  have htD : (⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark, []⟩ : Tape).moveLeft
           = ⟨rest_b ++ [Symbol.mark], v, [Symbol.mark]⟩ := by
    rw [hys]; simp [Tape.moveLeft]
  have hSetup : RunBounded phase1Setup (initTape (b :: rest))
      ⟨rest_b ++ [Symbol.mark], v, [Symbol.mark]⟩ (rest.length + 5) :=
    htD ▸ phase1Setup_runBounded b rest (Nat.le_refl _)
  -- loop run on bits = v :: rest_b, c = 0, S = []
  have hSnil : ∀ s ∈ ([] : List Symbol), s ≠ Symbol.blank := fun s hs => absurd hs (by simp)
  have hLoop : RunBounded phase1Loop ⟨rest_b ++ [Symbol.mark], v, [Symbol.mark]⟩
      ⟨[], Symbol.mark, List.replicate (0 + (v :: rest_b).length) Symbol.blank ++ [Symbol.mark]
        ++ ([] ++ pairsOf (v :: rest_b))⟩
      ((v :: rest_b).length * (6 * (v :: rest_b).length + 13) + 1) :=
    phase1Loop_runBounded (v :: rest_b) 0 [] hbits hSnil
      (Wc := (v :: rest_b).length) (Ws := 2 * (v :: rest_b).length)
      (Bbody := 6 * (v :: rest_b).length + 13)
      (by omega) (by simp only [List.length_nil]; omega) (by omega)
  have hcompose := seq_runBounded_compose phase1Setup phase1Loop
    (initTape (b :: rest)) ⟨rest_b ++ [Symbol.mark], v, [Symbol.mark]⟩ _
    (rest.length + 5) ((v :: rest_b).length * (6 * (v :: rest_b).length + 13) + 1)
    hSetup hLoop
  -- convert the composed tfin to the clean phase1 output
  have htfin : (⟨[], Symbol.mark, List.replicate (0 + (v :: rest_b).length) Symbol.blank
        ++ [Symbol.mark] ++ ([] ++ pairsOf (v :: rest_b))⟩ : Tape)
      = ⟨[], Symbol.mark, List.replicate (rest.length + 1) Symbol.blank ++ [Symbol.mark]
        ++ pairsOf ((b :: rest).map bitToSymbol).reverse⟩ := by
    rw [hys, hL, Nat.zero_add, List.nil_append]
  rw [htfin] at hcompose
  refine runBounded_mono ?_ hcompose
  rw [hL]; omega

-- ============================================================================
-- p3a chain bounds (phase3a reconstruct loop), mirroring the phase1 layer
-- ============================================================================

/-- `consumeScratchPair` (= `writePairAndHalt blank blank`) step bound (`2`):
    blanks the head + next cell, lands head on the next-next cell (blank). -/
theorem consumeScratchPair_runBounded (cs : Nat) (rest R : List Symbol) (h : Symbol) {B : Nat}
    (hB : 2 ≤ B) :
    RunBounded consumeScratchPair
      ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: rest, h, Symbol.mark :: R⟩
      ⟨List.replicate (cs + 1) Symbol.blank ++ [Symbol.mark] ++ rest, Symbol.blank, R⟩ B :=
  runBounded_of_parts consumeScratchPair _ 2 _ B
    (congrArg Config.state (writePairAndHalt_config2 Symbol.blank Symbol.blank _))
    ((congrArg Config.tape (writePairAndHalt_config2 Symbol.blank Symbol.blank _)).trans
      (by simp [Tape.write, Tape.moveRight, List.replicate_succ, List.append_assoc]))
    (fun i hi => writePairAndHalt_running_le_one Symbol.blank Symbol.blank _ i (by omega))
    hB

/-- `walkRightToBlank` (interior blank) step bound (`|pre|+2`). -/
theorem walkRightToBlank_interior_runBounded (pre left rest : List Symbol) (head : Symbol)
    (h_head : head ≠ Symbol.blank) (h_pre : ∀ s ∈ pre, s ≠ Symbol.blank) {B : Nat}
    (hB : pre.length + 2 ≤ B) :
    RunBounded walkRightToBlank ⟨left, head, pre ++ Symbol.blank :: rest⟩
      ⟨pre.reverse ++ head :: left, Symbol.blank, rest⟩ B :=
  runBounded_of_parts walkRightToBlank _ (pre.length + 2) _ B
    (walkRightToBlank_interior_acceptsAt pre left head rest h_head h_pre)
    (walkRightToBlank_interior_tape_at pre left head rest h_head h_pre)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkRightToBlank_interior_running_at i left pre head rest h_head h_pre (by omega)⟩)
    hB

/-- **`p3aBody v` step bound** (mirror of `p3aBody_seq_run`): the 6-leaf
    reconstruct body costs `≤ 2cs + 2|emitted| + 14` (the `m'` blanks are NOT
    traversed — the bit hops from scratch across the delim in O(cs+|emitted|)). -/
theorem p3aBodyV_runBounded (v b : Symbol) (cs m' : Nat) (emitted tail : List Symbol)
    (h_v : v ≠ Symbol.blank) (h_emitted : ∀ s ∈ emitted, s ≠ Symbol.blank)
    (h_b : b ≠ Symbol.blank) {B : Nat}
    (hB : 2 * cs + 2 * emitted.length + 14 ≤ B) :
    RunBounded (p3aBody v)
      ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
          (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
        v, Symbol.mark :: b :: tail⟩
      ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark ::
          (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
        b, tail⟩ B := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  have h_emrev_mark : ∀ s ∈ emitted.reverse ++ [Symbol.mark], s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_append] at hs
    rcases hs with h | h
    · rw [List.mem_reverse] at h; exact h_emitted s h
    · simp only [List.mem_singleton] at h; rw [h]; exact h_mark
  -- A: consumeScratchPair (2)
  have hA := consumeScratchPair_runBounded cs
    (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]) (b :: tail) v
    (B := 2) (Nat.le_refl 2)
  -- B: walkLeftToNonblank (cs+1+2), reshape left to expose the interior blank
  have hBst : RunBounded walkLeftToNonblank
      ⟨List.replicate (cs + 1) Symbol.blank ++ [Symbol.mark] ++
          (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), Symbol.blank, b :: tail⟩
      ⟨emitted ++ Symbol.blank :: (List.replicate m' Symbol.blank ++ [Symbol.mark]), Symbol.mark,
          List.replicate (cs + 1 + 1) Symbol.blank ++ (b :: tail)⟩
      (cs + 1 + 2) := by
    rw [show (⟨emitted ++ Symbol.blank :: (List.replicate m' Symbol.blank ++ [Symbol.mark]),
            Symbol.mark, List.replicate (cs + 1 + 1) Symbol.blank ++ (b :: tail)⟩ : Tape)
          = ⟨emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark,
            List.replicate (cs + 1 + 1) Symbol.blank ++ (b :: tail)⟩
        from by simp [List.replicate_succ, List.append_assoc]]
    exact walkLeftToNonblank_runBounded (b :: tail) (cs + 1) Symbol.mark
      (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]) h_mark (Nat.le_refl _)
  -- C: walkLeftToBlank interior (|emitted|+2)
  have hC := walkLeftToBlank_interior_runBounded emitted
    (List.replicate m' Symbol.blank ++ [Symbol.mark]) (List.replicate (cs + 1 + 1) Symbol.blank ++ (b :: tail))
    Symbol.mark h_mark h_emitted (B := emitted.length + 2) (Nat.le_refl _)
  -- D: writeAndHalt v stay (1), reshape right to expose the next interior blank
  have hD : RunBounded (writeAndHalt v Direction.stay)
      ⟨List.replicate m' Symbol.blank ++ [Symbol.mark], Symbol.blank,
          emitted.reverse ++ Symbol.mark :: (List.replicate (cs + 1 + 1) Symbol.blank ++ (b :: tail))⟩
      ⟨List.replicate m' Symbol.blank ++ [Symbol.mark], v,
          (emitted.reverse ++ [Symbol.mark]) ++ Symbol.blank ::
            (List.replicate (cs + 1) Symbol.blank ++ (b :: tail))⟩
      1 := by
    rw [show (⟨List.replicate m' Symbol.blank ++ [Symbol.mark], v,
            (emitted.reverse ++ [Symbol.mark]) ++ Symbol.blank ::
              (List.replicate (cs + 1) Symbol.blank ++ (b :: tail))⟩ : Tape)
          = ⟨List.replicate m' Symbol.blank ++ [Symbol.mark], v,
            emitted.reverse ++ Symbol.mark :: (List.replicate (cs + 1 + 1) Symbol.blank ++ (b :: tail))⟩
        from by simp [List.replicate_succ, List.append_assoc]]
    exact runBounded_of_step (writeAndHalt v Direction.stay) _ _ 1
      ((step_writeAndHalt v Direction.stay _).trans (by simp [applyMove, Tape.write])) (Nat.le_refl 1)
  -- E: walkRightToBlank interior (|emitted|+1+2), reshape output (reverse + assoc)
  have hE : RunBounded walkRightToBlank
      ⟨List.replicate m' Symbol.blank ++ [Symbol.mark], v,
          (emitted.reverse ++ [Symbol.mark]) ++ Symbol.blank ::
            (List.replicate (cs + 1) Symbol.blank ++ (b :: tail))⟩
      ⟨Symbol.mark :: (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
          Symbol.blank, List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail⟩
      ((emitted.reverse ++ [Symbol.mark]).length + 2) := by
    rw [show (⟨Symbol.mark :: (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
            Symbol.blank, List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail⟩ : Tape)
          = ⟨(emitted.reverse ++ [Symbol.mark]).reverse ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark]),
            Symbol.blank, List.replicate (cs + 1) Symbol.blank ++ (b :: tail)⟩
        from by simp [List.reverse_append, List.append_assoc]]
    exact walkRightToBlank_interior_runBounded (emitted.reverse ++ [Symbol.mark])
      (List.replicate m' Symbol.blank ++ [Symbol.mark]) (List.replicate (cs + 1) Symbol.blank ++ (b :: tail))
      v h_v h_emrev_mark (Nat.le_refl _)
  -- F: walkRightToNonblank (cs+1+2)
  have hF := walkRightToNonblank_runBounded
    (Symbol.mark :: (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark]))) tail (cs + 1) b
    h_b (B := cs + 1 + 2) (Nat.le_refl _)
  -- compose inside-out
  have hEF := seq_runBounded_compose walkRightToBlank walkRightToNonblank _ _ _
    _ _ hE hF
  have hDEF := seq_runBounded_compose (writeAndHalt v Direction.stay)
    (seq walkRightToBlank walkRightToNonblank) _ _ _ _ _ hD hEF
  have hCDEF := seq_runBounded_compose walkLeftToBlank
    (seq (writeAndHalt v Direction.stay) (seq walkRightToBlank walkRightToNonblank)) _ _ _ _ _ hC hDEF
  have hBCDEF := seq_runBounded_compose walkLeftToNonblank
    (seq walkLeftToBlank (seq (writeAndHalt v Direction.stay) (seq walkRightToBlank walkRightToNonblank)))
    _ _ _ _ _ hBst hCDEF
  have hABCDEF := seq_runBounded_compose consumeScratchPair
    (seq walkLeftToNonblank (seq walkLeftToBlank
      (seq (writeAndHalt v Direction.stay) (seq walkRightToBlank walkRightToNonblank))))
    _ _ _ _ _ hA hBCDEF
  refine runBounded_mono ?_ hABCDEF
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  omega

/-- **Dispatch-wrapped reconstruct body, bounded** (mirror of `p3aBody_run` /
    `phase1Body_runBounded`). One dispatch step + `p3aBodyV` ⇒ `2cs+2|emitted|+15`. -/
theorem p3aBody_runBounded (v b : Symbol) (cs m' : Nat) (emitted tail : List Symbol)
    (h_v : v = Symbol.zero ∨ v = Symbol.one) (h_emitted : ∀ s ∈ emitted, s ≠ Symbol.blank)
    (h_b : b ≠ Symbol.blank) {B : Nat}
    (hB : 2 * cs + 2 * emitted.length + 15 ≤ B) :
    RunBounded (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
      ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
          (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
        v, Symbol.mark :: b :: tail⟩
      ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark ::
          (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
        b, tail⟩ B := by
  rcases h_v with rfl | rfl
  · -- v = zero
    obtain ⟨Nb, hble, hbcfg, hbrun⟩ :=
      p3aBodyV_runBounded Symbol.zero b cs m' emitted tail (by decide) h_emitted h_b
        (B := 2 * cs + 2 * emitted.length + 14) (Nat.le_refl _)
    have hstep1 : steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
        ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            Symbol.zero, Symbol.mark :: b :: tail⟩⟩ 1
        = ⟨MachineState.running ⟨1 + (p3aBody Symbol.zero).start.val,
            by have := (p3aBody Symbol.zero).start.isLt; omega⟩,
           ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            Symbol.zero, Symbol.mark :: b :: tail⟩⟩ :=
      step_dispatch_by_bit_zero (p3aBody Symbol.zero) (p3aBody Symbol.one) _ rfl
    refine ⟨1 + Nb, by omega, ?_, ?_⟩
    · rw [steps_add, hstep1]
      exact (steps_dispatch_mzero (p3aBody Symbol.zero) (p3aBody Symbol.one)
              ⟨MachineState.running (p3aBody Symbol.zero).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
                  Symbol.zero, Symbol.mark :: b :: tail⟩⟩ Nb).trans
        (by rw [hbcfg]; rfl)
    · intro i hi
      rcases i with _ | i'
      · exact ⟨_, rfl⟩
      · rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1]
        obtain ⟨q', hq'⟩ := hbrun i' (by omega)
        exact ⟨_, (congrArg Config.state
          (steps_dispatch_mzero (p3aBody Symbol.zero) (p3aBody Symbol.one)
            ⟨MachineState.running (p3aBody Symbol.zero).start,
              ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                  (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
                Symbol.zero, Symbol.mark :: b :: tail⟩⟩ i')).trans
          (by rw [hq']; rfl)⟩
  · -- v = one
    obtain ⟨Nb, hble, hbcfg, hbrun⟩ :=
      p3aBodyV_runBounded Symbol.one b cs m' emitted tail (by decide) h_emitted h_b
        (B := 2 * cs + 2 * emitted.length + 14) (Nat.le_refl _)
    have hstep1 : steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
        ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            Symbol.one, Symbol.mark :: b :: tail⟩⟩ 1
        = ⟨MachineState.running ⟨1 + (2 + (1 + (1 + (1 + (1 + 1))))) + (p3aBody Symbol.one).start.val,
            by have := (p3aBody Symbol.one).start.isLt; omega⟩,
           ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            Symbol.one, Symbol.mark :: b :: tail⟩⟩ :=
      step_dispatch_by_bit_one (p3aBody Symbol.zero) (p3aBody Symbol.one) _ rfl
    refine ⟨1 + Nb, by omega, ?_, ?_⟩
    · rw [steps_add, hstep1]
      exact (steps_dispatch_mone (p3aBody Symbol.zero) (p3aBody Symbol.one)
              ⟨MachineState.running (p3aBody Symbol.one).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
                  Symbol.one, Symbol.mark :: b :: tail⟩⟩ Nb).trans
        (by rw [hbcfg]; rfl)
    · intro i hi
      rcases i with _ | i'
      · exact ⟨_, rfl⟩
      · rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1]
        obtain ⟨q', hq'⟩ := hbrun i' (by omega)
        exact ⟨_, (congrArg Config.state
          (steps_dispatch_mone (p3aBody Symbol.zero) (p3aBody Symbol.one)
            ⟨MachineState.running (p3aBody Symbol.one).start,
              ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                  (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
                Symbol.one, Symbol.mark :: b :: tail⟩⟩ i')).trans
          (by rw [hq']; rfl)⟩

/-- **Phase-3a reconstruct loop, bounded** (mirror of `phase1Loop_runBounded` /
    `p3aLoop_run`). Width invariants `Wc := cs + 2|bs|`, `We := |emitted| + |bs|`
    (cs grows by 2, emitted by 1, bs shrinks by 1 ⇒ both invariant). Total bound
    `|bs| * Bbody + 1`, `Bbody = 2Wc + 2We + 15`. -/
theorem p3aLoop_runBounded : ∀ (bs : List Symbol) (cs : Nat) (emitted : List Symbol),
    (∀ v ∈ bs, v = Symbol.zero ∨ v = Symbol.one) → (∀ s ∈ emitted, s ≠ Symbol.blank) →
    ∀ {Wc We Bbody : Nat},
    cs + 2 * bs.length ≤ Wc → emitted.length + bs.length ≤ We → 2 * Wc + 2 * We + 15 ≤ Bbody →
    ∃ M, M ≤ bs.length * Bbody + 1 ∧
      steps p3aLoop ⟨MachineState.running
          (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
        (match bs with
         | [] => ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]),
             Symbol.mark, []⟩
         | v :: rest => ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
             (emitted ++ List.replicate (v :: rest).length Symbol.blank ++ [Symbol.mark]),
             v, Symbol.mark :: (pairsOf rest ++ [Symbol.mark])⟩)⟩ M
        = ⟨MachineState.halted HaltState.accept,
            ⟨List.replicate (cs + 2 * bs.length) Symbol.blank ++
              Symbol.mark :: (emitted ++ bs ++ [Symbol.mark]), Symbol.mark, []⟩⟩
      ∧ (∀ i < M, ∃ q, (steps p3aLoop ⟨MachineState.running
          (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
          (match bs with
           | [] => ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]),
               Symbol.mark, []⟩
           | v :: rest => ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
               (emitted ++ List.replicate (v :: rest).length Symbol.blank ++ [Symbol.mark]),
               v, Symbol.mark :: (pairsOf rest ++ [Symbol.mark])⟩)⟩ i).state
          = MachineState.running q) := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  intro bs
  induction bs with
  | nil =>
      intro cs emitted _ _ Wc We Bbody _ _ _
      refine ⟨1, by simp, ?_, ?_⟩
      · show step (loop_with_exit (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark)
          ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
            ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]),
              Symbol.mark, []⟩⟩ = _
        rw [step_loop_with_exit_exit (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
            Symbol.mark ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]),
              Symbol.mark, []⟩ rfl]
        simp
      · intro i hi
        obtain rfl : i = 0 := by omega
        exact ⟨_, rfl⟩
  | cons v rest ih =>
      intro cs emitted h_bits h_emitted Wc We Bbody hWc hWe hBbody
      have h_v : v = Symbol.zero ∨ v = Symbol.one := h_bits v (by simp)
      have h_rest : ∀ w ∈ rest, w = Symbol.zero ∨ w = Symbol.one :=
        fun w hw => h_bits w (List.mem_cons_of_mem v hw)
      have h_v_nb : v ≠ Symbol.blank := by rcases h_v with rfl | rfl <;> decide
      have h_emitted' : ∀ s ∈ emitted ++ [v], s ≠ Symbol.blank := by
        intro s hs; rw [List.mem_append] at hs
        rcases hs with h | h
        · exact h_emitted s h
        · simp only [List.mem_singleton] at h; rw [h]; exact h_v_nb
      have hWc' : (cs + 2) + 2 * rest.length ≤ Wc := by
        simp only [List.length_cons] at hWc; omega
      have hWe' : (emitted ++ [v]).length + rest.length ≤ We := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hWe ⊢; omega
      cases rest with
      | nil =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ := p3aBody_run v Symbol.mark cs 0 emitted [] h_v h_emitted h_mark
          obtain ⟨M', hM'le, hM'halt, hM'run⟩ :=
            ih (cs + 2) (emitted ++ [v]) h_rest h_emitted' hWc' hWe' hBbody
          have hNle : N + 1 ≤ Bbody := by
            have h1 : N + 1 ≤ 2 * cs + 2 * emitted.length + 15 :=
              run_count_le_runBounded (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
                (p3aBody_runBounded v Symbol.mark cs 0 emitted [] h_v h_emitted h_mark
                  (B := 2 * cs + 2 * emitted.length + 15) (Nat.le_refl _))
                (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
            simp only [List.length_cons, List.length_nil] at hWc hWe
            omega
          have hsingle := loop_with_exit_running_single
            (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark
            ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
              ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                  (emitted ++ List.replicate (v :: ([] : List Symbol)).length Symbol.blank ++ [Symbol.mark]),
                v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩
            N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)
          have h_iter : steps p3aLoop
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: ([] : List Symbol)).length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩ (N + 1)
              = ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                  ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark ::
                      ((emitted ++ [v]) ++ [Symbol.mark]), Symbol.mark, []⟩⟩ := by
            unfold p3aLoop
            rw [loop_with_exit_runs_body_then_loops
              (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: ([] : List Symbol)).length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)]
            congr 1
            exact (congrArg Config.tape hcfg).trans (by simp [List.append_assoc])
          have hhalt : steps p3aLoop
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: ([] : List Symbol)).length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩ ((N + 1) + M')
              = ⟨MachineState.halted HaltState.accept,
                  ⟨List.replicate (cs + 2 * (v :: ([] : List Symbol)).length) Symbol.blank ++
                    Symbol.mark :: (emitted ++ (v :: []) ++ [Symbol.mark]), Symbol.mark, []⟩⟩ := by
            rw [steps_add, h_iter]
            refine hM'halt.trans ?_
            simp [List.append_assoc] <;> omega
          have hrunning : ∀ i < (N + 1) + M', ∃ q, (steps p3aLoop
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: ([] : List Symbol)).length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩ i).state
              = MachineState.running q := by
            intro i hi
            rcases Nat.lt_or_ge i (N + 1) with hlt | hge
            · exact hsingle i (by omega)
            · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
              rw [steps_add, h_iter]
              exact hM'run i' (by omega)
          refine ⟨(N + 1) + M', ?_, hhalt, hrunning⟩
          simp only [List.length_cons, List.length_nil] at hM'le ⊢
          omega
      | cons w rest' =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ := p3aBody_run v w cs (rest'.length + 1)
            emitted (Symbol.mark :: (pairsOf rest' ++ [Symbol.mark])) h_v h_emitted
            (by rcases h_rest w (by simp) with rfl | rfl <;> decide)
          obtain ⟨M', hM'le, hM'halt, hM'run⟩ :=
            ih (cs + 2) (emitted ++ [v]) h_rest h_emitted' hWc' hWe' hBbody
          have hNle : N + 1 ≤ Bbody := by
            have h1 : N + 1 ≤ 2 * cs + 2 * emitted.length + 15 :=
              run_count_le_runBounded (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
                (p3aBody_runBounded v w cs (rest'.length + 1) emitted
                  (Symbol.mark :: (pairsOf rest' ++ [Symbol.mark])) h_v h_emitted
                  (by rcases h_rest w (by simp) with rfl | rfl <;> decide)
                  (B := 2 * cs + 2 * emitted.length + 15) (Nat.le_refl _))
                (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
            simp only [List.length_cons, List.length_nil] at hWc hWe
            omega
          have hsingle := loop_with_exit_running_single
            (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark
            ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
              ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                  (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩
            N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)
          have h_iter : steps p3aLoop
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩ (N + 1)
              = ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                  ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark ::
                      ((emitted ++ [v]) ++ List.replicate (w :: rest').length Symbol.blank ++ [Symbol.mark]),
                    w, Symbol.mark :: (pairsOf rest' ++ [Symbol.mark])⟩⟩ := by
            unfold p3aLoop
            rw [loop_with_exit_runs_body_then_loops
              (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)]
            congr 1
            exact (congrArg Config.tape hcfg).trans (by simp [List.replicate_succ, List.append_assoc])
          have hhalt : steps p3aLoop
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩ ((N + 1) + M')
              = ⟨MachineState.halted HaltState.accept,
                  ⟨List.replicate (cs + 2 * (v :: w :: rest').length) Symbol.blank ++
                    Symbol.mark :: (emitted ++ (v :: w :: rest') ++ [Symbol.mark]), Symbol.mark, []⟩⟩ := by
            rw [steps_add, h_iter]
            refine hM'halt.trans ?_
            simp [List.append_assoc] <;> omega
          have hrunning : ∀ i < (N + 1) + M', ∃ q, (steps p3aLoop
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩ i).state
              = MachineState.running q := by
            intro i hi
            rcases Nat.lt_or_ge i (N + 1) with hlt | hge
            · exact hsingle i (by omega)
            · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
              rw [steps_add, h_iter]
              exact hM'run i' (by omega)
          refine ⟨(N + 1) + M', ?_, hhalt, hrunning⟩
          simp only [List.length_cons] at hM'le ⊢
          have hkey : (rest'.length + 1 + 1) * Bbody
              = (rest'.length + 1) * Bbody + Bbody := by
            rw [Nat.add_mul, Nat.one_mul]
          omega

/-- `pairsOf` doubles the length (each bit contributes `[v, mark]`). -/
theorem pairsOf_length (l : List Symbol) : (pairsOf l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [pairsOf, List.length_cons, ih]; omega

/-- `moveRightOnce` step bound (`1`). -/
theorem moveRightOnce_runBounded (t : Tape) {B : Nat} (hB : 1 ≤ B) :
    RunBounded moveRightOnce t t.moveRight B :=
  runBounded_of_step moveRightOnce t t.moveRight B (step_moveRightOnce t) hB

/-- **`moveRightFixedTimes n` as a composable `RunBounded` gadget:** from any
    tape `t` it halt-accepts within `B ≥ n + 1` steps with the head advanced `n`
    cells right (`tapeMoveRightN n t`). The reusable nav leaf for fixed-distance
    crossings in the shuttle (`13_remote_read_design.md §10i`). -/
theorem moveRightFixedTimes_runBounded (n : Nat) (t : Tape) {B : Nat} (hB : n + 1 ≤ B) :
    RunBounded (moveRightFixedTimes n) t (tapeMoveRightN n t) B :=
  runBounded_of_parts (moveRightFixedTimes n) t (n + 1) (tapeMoveRightN n t) B
    (moveRightFixedTimes_accepts_remaining n n 0 (by omega) t)
    (moveRightFixedTimes_tape n t)
    (fun i hi => ⟨⟨i, by omega⟩,
      congrArg Config.state (moveRightFixedTimes_config_at n i (by omega) t)⟩)
    hB

/-- **`moveLeftFixedTimes n` as a composable `RunBounded` gadget:** mirror of
    `moveRightFixedTimes_runBounded`; head moves `n` cells left (`tapeMoveLeftN n t`). -/
theorem moveLeftFixedTimes_runBounded (n : Nat) (t : Tape) {B : Nat} (hB : n + 1 ≤ B) :
    RunBounded (moveLeftFixedTimes n) t (tapeMoveLeftN n t) B :=
  runBounded_of_parts (moveLeftFixedTimes n) t (n + 1) (tapeMoveLeftN n t) B
    (moveLeftFixedTimes_accepts_remaining n n 0 (by omega) t)
    (moveLeftFixedTimes_tape n t)
    (fun i hi => ⟨⟨i, by omega⟩,
      congrArg Config.state (moveLeftFixedTimes_config_at n i (by omega) t)⟩)
    hB

/-- **`navAtoB` shuttle navigation (source → dest slot):** with the head on the
    leftmost cell of a nonblank run `head :: pre` (the post-`counterDecrement`
    source slot) followed by the two boundary blanks and the next nonblank run
    `s :: rest` (the dest slot), `seq walkRightToBlank (moveRightFixedTimes 2)`
    crosses the run and both blanks to land the head on `s`. The hand-off from
    `counterDecrement` to `counterIncrement` in the relocation shuttle
    (`13_remote_read_design.md §10i`). -/
theorem navAtoB_runBounded (pre left rest : List Symbol) (head s : Symbol)
    (h_head : head ≠ Symbol.blank) (h_pre : ∀ x ∈ pre, x ≠ Symbol.blank) {B : Nat}
    (hB : pre.length + 5 ≤ B) :
    RunBounded (seq walkRightToBlank (moveRightFixedTimes 2))
      ⟨left, head, pre ++ Symbol.blank :: Symbol.blank :: s :: rest⟩
      ⟨Symbol.blank :: Symbol.blank :: (pre.reverse ++ head :: left), s, rest⟩ B := by
  have s1 : RunBounded walkRightToBlank
      ⟨left, head, pre ++ Symbol.blank :: Symbol.blank :: s :: rest⟩
      ⟨pre.reverse ++ head :: left, Symbol.blank, Symbol.blank :: s :: rest⟩ (pre.length + 2) :=
    walkRightToBlank_interior_runBounded pre left (Symbol.blank :: s :: rest) head h_head h_pre
      (Nat.le_refl _)
  have s2 : RunBounded (moveRightFixedTimes 2)
      ⟨pre.reverse ++ head :: left, Symbol.blank, Symbol.blank :: s :: rest⟩
      ⟨Symbol.blank :: Symbol.blank :: (pre.reverse ++ head :: left), s, rest⟩ 3 := by
    have h := moveRightFixedTimes_runBounded 2
      (⟨pre.reverse ++ head :: left, Symbol.blank, Symbol.blank :: s :: rest⟩ : Tape) (B := 3) (by omega)
    have heq : tapeMoveRightN 2
        (⟨pre.reverse ++ head :: left, Symbol.blank, Symbol.blank :: s :: rest⟩ : Tape)
        = ⟨Symbol.blank :: Symbol.blank :: (pre.reverse ++ head :: left), s, rest⟩ := by
      simp [tapeMoveRightN, Tape.moveRight]
    rw [heq] at h; exact h
  exact runBounded_mono (by omega)
    (seq_runBounded_compose walkRightToBlank (moveRightFixedTimes 2) _ _ _ (pre.length + 2) 3 s1 s2)

/-- **Gap-tolerant `navAtoB` (`seq walkRightToBlank walkRightToNonblank`).** Like
    `navAtoB_runBounded` but crosses an *arbitrary* `g + 1`-wide blank gap between
    source slot A and dest slot B (right-mirror of `sox_S56_runBounded`). With the
    head on the leftmost of a nonblank run `head :: pre`, followed by `g + 1`
    boundary blanks and the dest cell `s`, it lands the head on `s`. This is the
    gap-growth fix the relocation-shuttle LOOP needs: the per-step `counterDecrement`
    widens the A↔B gap by one blank, and this tolerates any width. Step bound
    `pre.length + g + 4`. -/
theorem navAtoBGap_runBounded (pre left destRest : List Symbol) (g : Nat) (head s : Symbol)
    (h_head : head ≠ Symbol.blank) (h_pre : ∀ x ∈ pre, x ≠ Symbol.blank)
    (h_s : s ≠ Symbol.blank) {B : Nat} (hB : pre.length + g + 4 ≤ B) :
    RunBounded (seq walkRightToBlank walkRightToNonblank)
      ⟨left, head, pre ++ Symbol.blank :: (List.replicate g Symbol.blank ++ [s] ++ destRest)⟩
      ⟨List.replicate (g + 1) Symbol.blank ++ (pre.reverse ++ head :: left), s, destRest⟩ B := by
  have h1 := walkRightToBlank_interior_runBounded pre left
    (List.replicate g Symbol.blank ++ [s] ++ destRest) head h_head h_pre
    (B := pre.length + 2) (Nat.le_refl _)
  have h2 := walkRightToNonblank_runBounded (pre.reverse ++ head :: left) destRest g s h_s
    (B := g + 2) (Nat.le_refl _)
  refine runBounded_mono ?_ (seq_runBounded_compose walkRightToBlank walkRightToNonblank
    _ _ _ _ _ h1 h2)
  omega

/-- **Phase-3a prelude, bounded** (mirror of `p3aPrelude_run`): the 8-leaf
    straight-line setup costs `≤ 5|yt| + 15` (linear in the scratch width). -/
theorem p3aPrelude_runBounded (y : Symbol) (yt : List Symbol)
    (h_ys : ∀ s ∈ y :: yt, s = Symbol.zero ∨ s = Symbol.one) {B : Nat}
    (hB : 5 * yt.length + 15 ≤ B) :
    RunBounded p3aPrelude
      ⟨[], Symbol.mark, List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]
        ++ pairsOf (y :: yt)⟩
      ⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]),
        y, Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ B := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  have h_y : y ≠ Symbol.blank := by rcases h_ys y (by simp) with rfl | rfl <;> decide
  have h_yt_nb : ∀ s ∈ yt, s ≠ Symbol.blank :=
    fun s hs => by rcases h_ys s (List.mem_cons_of_mem y hs) with rfl | rfl <;> decide
  have h_pyt_nb : ∀ s ∈ pairsOf yt, s ≠ Symbol.blank := pairsOf_nonblank yt h_yt_nb
  have h_right_D : ∀ s ∈ Symbol.mark :: pairsOf yt, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h_mark
    · exact h_pyt_nb s hs
  have h_pre : ∀ s ∈ (pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark],
      s ≠ Symbol.blank := by
    intro s hs
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hs
    rcases hs with ((h | rfl) | rfl) | rfl
    · exact h_pyt_nb s h
    · exact h_mark
    · exact h_y
    · exact h_mark
  -- A: moveRightOnce (t0 → t1)
  have hA : RunBounded moveRightOnce
      ⟨[], Symbol.mark, List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]
        ++ pairsOf (y :: yt)⟩
      ⟨[Symbol.mark], Symbol.blank,
        List.replicate yt.length Symbol.blank ++ [Symbol.mark] ++ pairsOf (y :: yt)⟩ 1 := by
    rw [show (⟨[Symbol.mark], Symbol.blank,
            List.replicate yt.length Symbol.blank ++ [Symbol.mark] ++ pairsOf (y :: yt)⟩ : Tape)
          = (⟨[], Symbol.mark, List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]
            ++ pairsOf (y :: yt)⟩ : Tape).moveRight
        from by simp [Tape.moveRight, List.replicate_succ, List.cons_append, List.append_assoc]]
    exact moveRightOnce_runBounded _ (Nat.le_refl 1)
  -- B: walkRightToNonblank (t1 → t2)
  have hBst := walkRightToNonblank_runBounded [Symbol.mark] (pairsOf (y :: yt)) yt.length Symbol.mark
    h_mark (B := yt.length + 2) (Nat.le_refl _)
  -- C: moveRightOnce (t2 → t3)
  have hC : RunBounded moveRightOnce
      ⟨List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark, pairsOf (y :: yt)⟩
      ⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: pairsOf yt⟩ 1 := by
    rw [show (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
            Symbol.mark :: pairsOf yt⟩ : Tape)
          = (⟨List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark,
            pairsOf (y :: yt)⟩ : Tape).moveRight
        from by simp [Tape.moveRight, pairsOf]]
    exact moveRightOnce_runBounded _ (Nat.le_refl 1)
  -- D: walkRightToBlank full (t3 → t4)
  have hD : RunBounded walkRightToBlank
      ⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: pairsOf yt⟩
      ⟨((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]) ++
        Symbol.blank :: (List.replicate yt.length Symbol.blank ++ [Symbol.mark]), Symbol.blank, []⟩
      ((Symbol.mark :: pairsOf yt).length + 2) := by
    rw [show (⟨((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]) ++
            Symbol.blank :: (List.replicate yt.length Symbol.blank ++ [Symbol.mark]),
            Symbol.blank, []⟩ : Tape)
          = ⟨(Symbol.mark :: pairsOf yt).reverse ++ [y] ++
            (Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark])),
            Symbol.blank, []⟩
        from by simp [List.reverse_cons, List.replicate_succ, List.append_assoc]]
    exact walkRightToBlank_runBounded _ _ y h_y h_right_D (Nat.le_refl _)
  -- E: writeAndHalt mark stay (t4 → t5)
  have hE : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      ⟨((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]) ++
        Symbol.blank :: (List.replicate yt.length Symbol.blank ++ [Symbol.mark]), Symbol.blank, []⟩
      ⟨((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]) ++
        Symbol.blank :: (List.replicate yt.length Symbol.blank ++ [Symbol.mark]), Symbol.mark, []⟩
      1 :=
    runBounded_of_step (writeAndHalt Symbol.mark Direction.stay) _ _ 1
      ((step_writeAndHalt Symbol.mark Direction.stay _).trans (by simp [applyMove, Tape.write]))
      (Nat.le_refl 1)
  -- F: walkLeftToBlank interior (t5 → t6)
  have hF : RunBounded walkLeftToBlank
      ⟨((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]) ++
        Symbol.blank :: (List.replicate yt.length Symbol.blank ++ [Symbol.mark]), Symbol.mark, []⟩
      ⟨List.replicate yt.length Symbol.blank ++ [Symbol.mark], Symbol.blank,
        Symbol.mark :: y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩
      (((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]).length + 2) := by
    rw [show (⟨List.replicate yt.length Symbol.blank ++ [Symbol.mark], Symbol.blank,
            Symbol.mark :: y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
          = ⟨List.replicate yt.length Symbol.blank ++ [Symbol.mark], Symbol.blank,
            ((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]).reverse ++ Symbol.mark :: []⟩
        from by simp [List.reverse_append, List.reverse_cons, List.append_assoc]]
    exact walkLeftToBlank_interior_runBounded
      ((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark])
      (List.replicate yt.length Symbol.blank ++ [Symbol.mark]) [] Symbol.mark h_mark h_pre (Nat.le_refl _)
  -- G: moveRightOnce (t6 → t7)
  have hG : RunBounded moveRightOnce
      ⟨List.replicate yt.length Symbol.blank ++ [Symbol.mark], Symbol.blank,
        Symbol.mark :: y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩
      ⟨List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark,
        y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ 1 := by
    rw [show (⟨List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark,
            y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
          = (⟨List.replicate yt.length Symbol.blank ++ [Symbol.mark], Symbol.blank,
            Symbol.mark :: y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape).moveRight
        from by simp [Tape.moveRight, List.replicate_succ]]
    exact moveRightOnce_runBounded _ (Nat.le_refl 1)
  -- H: moveRightOnce (t7 → t8)
  have hH : RunBounded moveRightOnce
      ⟨List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark,
        y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩
      ⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ 1 := by
    rw [show (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
            Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
          = (⟨List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark,
            y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape).moveRight
        from by simp [Tape.moveRight]]
    exact moveRightOnce_runBounded _ (Nat.le_refl 1)
  -- compose inside-out (p3aPrelude = moveRightOnce ; walkRightToNonblank ; moveRightOnce ;
  --   walkRightToBlank ; writeAndHalt mark stay ; walkLeftToBlank ; moveRightOnce ; moveRightOnce)
  have hGH := seq_runBounded_compose moveRightOnce moveRightOnce _ _ _ _ _ hG hH
  have hFGH := seq_runBounded_compose walkLeftToBlank (seq moveRightOnce moveRightOnce)
    _ _ _ _ _ hF hGH
  have hEFGH := seq_runBounded_compose (writeAndHalt Symbol.mark Direction.stay)
    (seq walkLeftToBlank (seq moveRightOnce moveRightOnce)) _ _ _ _ _ hE hFGH
  have hDEFGH := seq_runBounded_compose walkRightToBlank
    (seq (writeAndHalt Symbol.mark Direction.stay)
      (seq walkLeftToBlank (seq moveRightOnce moveRightOnce))) _ _ _ _ _ hD hEFGH
  have hCDEFGH := seq_runBounded_compose moveRightOnce
    (seq walkRightToBlank (seq (writeAndHalt Symbol.mark Direction.stay)
      (seq walkLeftToBlank (seq moveRightOnce moveRightOnce)))) _ _ _ _ _ hC hDEFGH
  have hBCDEFGH := seq_runBounded_compose walkRightToNonblank
    (seq moveRightOnce (seq walkRightToBlank (seq (writeAndHalt Symbol.mark Direction.stay)
      (seq walkLeftToBlank (seq moveRightOnce moveRightOnce))))) _ _ _ _ _ hBst hCDEFGH
  have hABCDEFGH := seq_runBounded_compose moveRightOnce
    (seq walkRightToNonblank (seq moveRightOnce (seq walkRightToBlank
      (seq (writeAndHalt Symbol.mark Direction.stay)
        (seq walkLeftToBlank (seq moveRightOnce moveRightOnce)))))) _ _ _ _ _ hA hBCDEFGH
  refine runBounded_mono ?_ hABCDEFGH
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    pairsOf_length]
  omega

/-- **Phase 3a, bounded** (mirror of `phase3a_run`): `seq phase1 (seq p3aPrelude
    p3aLoop)`, composed via `seq_runBounded_compose` ×2. -/
theorem phase3a_runBounded (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) {B : Nat}
    (hB : ((rest.length + 5) + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1))
        + ((5 * rest.length + 15) + ((rest.length + 1) * (6 * rest.length + 21) + 1)) ≤ B) :
    RunBounded phase3a (initTape (b :: rest))
      ⟨List.replicate (2 * (((b :: rest).map bitToSymbol).reverse).length) Symbol.blank ++
        Symbol.mark :: (((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark]), Symbol.mark, []⟩ B := by
  obtain ⟨y, yt, hys⟩ : ∃ y yt, ((b :: rest).map bitToSymbol).reverse = y :: yt := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exfalso; have hl := congrArg List.length h
             simp [List.length_reverse, List.length_map] at hl
    | cons y yt => exact ⟨y, yt, rfl⟩
  have h_ys_bits : ∀ w ∈ y :: yt, w = Symbol.zero ∨ w = Symbol.one := by
    rw [← hys]; intro w hw
    rw [List.mem_reverse, List.mem_map] at hw
    obtain ⟨b', _, rfl⟩ := hw; cases b' <;> simp [bitToSymbol]
  have hlen : rest.length = yt.length := by
    have hl := congrArg List.length hys
    simp only [List.length_reverse, List.length_map, List.length_cons] at hl
    omega
  have hSnil : ∀ s ∈ ([] : List Symbol), s ≠ Symbol.blank := fun s hs => absurd hs (by simp)
  -- phase1, output tape bridged to the prelude input
  have hP1 := phase1_runBounded b rest
    (B := (rest.length + 5) + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1)) (Nat.le_refl _)
  have htmid1 : (⟨[], Symbol.mark, List.replicate (rest.length + 1) Symbol.blank ++ [Symbol.mark]
        ++ pairsOf ((b :: rest).map bitToSymbol).reverse⟩ : Tape)
      = ⟨[], Symbol.mark, List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]
        ++ pairsOf (y :: yt)⟩ := by rw [hys, hlen]
  have hPrelude := p3aPrelude_runBounded y yt h_ys_bits (B := 5 * yt.length + 15) (Nat.le_refl _)
  have hLoop : RunBounded p3aLoop
      ⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]),
        y, Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩
      ⟨List.replicate (0 + 2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ([] ++ (y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩
      ((y :: yt).length * (6 * yt.length + 21) + 1) :=
    p3aLoop_runBounded (y :: yt) 0 [] h_ys_bits hSnil
      (Wc := 2 * (yt.length + 1)) (We := yt.length + 1) (Bbody := 6 * yt.length + 21)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
      (by omega)
  have hInner := seq_runBounded_compose p3aPrelude p3aLoop _ _ _ _ _ hPrelude hLoop
  have hOuter := seq_runBounded_compose phase1 (seq p3aPrelude p3aLoop)
    (initTape (b :: rest)) _ _ _ _ (htmid1 ▸ hP1) hInner
  have htfin : (⟨List.replicate (0 + 2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ([] ++ (y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
      = ⟨List.replicate (2 * (((b :: rest).map bitToSymbol).reverse).length) Symbol.blank ++
        Symbol.mark :: (((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark]), Symbol.mark, []⟩ := by
    rw [hys]; simp [List.append_assoc]
  refine runBounded_mono ?_ (htfin ▸ hOuter)
  simp only [List.length_cons]; rw [← hlen]; omega

/-- `moveLeftOnce` step bound (`1`). -/
theorem moveLeftOnce_runBounded (t : Tape) {B : Nat} (hB : 1 ≤ B) :
    RunBounded moveLeftOnce t t.moveLeft B :=
  runBounded_of_step moveLeftOnce t t.moveLeft B (step_moveLeftOnce t) hB

/-- A run of `zero`s commutes a trailing `zero` to the front (all cells equal). -/
private theorem replicate_zero_append_cons (q : Nat) (Y : List Symbol) :
    List.replicate q Symbol.zero ++ Symbol.zero :: Y
      = Symbol.zero :: (List.replicate q Symbol.zero ++ Y) := by
  induction q with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, ih]

/-- **`navBtoA` shuttle navigation (dest slot → source slot):** after
    `counterIncrement` has grown the dest slot, return the head from the dest
    slot's leftmost cell `s` all the way back to the source slot's leftmost cell.
    The source slot is the `(q+1)`-`zero` run sitting two boundary blanks left of
    the dest slot. Implemented as
    `moveLeftFixedTimes 2 ; moveLeftOnce ; walkLeftToBlank ; moveRightOnce`
    (cross the two blanks, step onto the run, walk to its left boundary, step
    back onto the leftmost cell). The return half of one shuttle step
    (`13_remote_read_design.md §10i`). -/
theorem navBtoA_runBounded (q : Nat) (L midrest : List Symbol) (s : Symbol) {B : Nat}
    (hB : q + 7 ≤ B) :
    RunBounded
      (seq (moveLeftFixedTimes 2) (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce)))
      ⟨Symbol.blank :: Symbol.blank :: (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        s, midrest⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate q Symbol.zero ++ Symbol.blank :: Symbol.blank :: s :: midrest⟩ B := by
  have h_zero : Symbol.zero ≠ Symbol.blank := by decide
  have h_pre : ∀ x ∈ List.replicate q Symbol.zero, x ≠ Symbol.blank :=
    fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  -- Stage 1: cross the two boundary blanks.
  have h1 : RunBounded (moveLeftFixedTimes 2)
      ⟨Symbol.blank :: Symbol.blank :: (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        s, midrest⟩
      ⟨List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.blank,
        Symbol.blank :: s :: midrest⟩ 3 := by
    have h := moveLeftFixedTimes_runBounded 2
      (⟨Symbol.blank :: Symbol.blank :: (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        s, midrest⟩ : Tape) (B := 3) (by omega)
    have heq : tapeMoveLeftN 2
        (⟨Symbol.blank :: Symbol.blank :: (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
          s, midrest⟩ : Tape)
        = ⟨List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.blank,
            Symbol.blank :: s :: midrest⟩ := by
      simp [tapeMoveLeftN, Tape.moveLeft]
    rw [heq] at h; exact h
  -- Stage 2: step onto the source run's rightmost zero.
  have h2 : RunBounded moveLeftOnce
      ⟨List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.blank,
        Symbol.blank :: s :: midrest⟩
      ⟨List.replicate q Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
        Symbol.blank :: Symbol.blank :: s :: midrest⟩ 1 := by
    have h := moveLeftOnce_runBounded
      (⟨List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.blank,
        Symbol.blank :: s :: midrest⟩ : Tape) (B := 1) (by omega)
    have heq : (⟨List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.blank,
          Symbol.blank :: s :: midrest⟩ : Tape).moveLeft
        = ⟨List.replicate q Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
            Symbol.blank :: Symbol.blank :: s :: midrest⟩ := by
      rw [List.replicate_succ]; simp [Tape.moveLeft]
    rw [heq] at h; exact h
  -- Stage 3: walk left across the source run to its left boundary blank.
  have h3 : RunBounded walkLeftToBlank
      ⟨List.replicate q Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
        Symbol.blank :: Symbol.blank :: s :: midrest⟩
      ⟨L, Symbol.blank,
        List.replicate q Symbol.zero ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: s :: midrest⟩
      (q + 2) := by
    have h := walkLeftToBlank_interior_runBounded (List.replicate q Symbol.zero) L
      (Symbol.blank :: Symbol.blank :: s :: midrest) Symbol.zero h_zero h_pre
      (B := q + 2) (by simp [List.length_replicate])
    rwa [List.reverse_replicate] at h
  -- Stage 4: step back onto the source slot's leftmost zero.
  have h4 : RunBounded moveRightOnce
      ⟨L, Symbol.blank,
        List.replicate q Symbol.zero ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: s :: midrest⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate q Symbol.zero ++ Symbol.blank :: Symbol.blank :: s :: midrest⟩ 1 := by
    have h := moveRightOnce_runBounded
      (⟨L, Symbol.blank,
        List.replicate q Symbol.zero ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: s :: midrest⟩
        : Tape) (B := 1) (by omega)
    have heq : (⟨L, Symbol.blank,
          List.replicate q Symbol.zero ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: s :: midrest⟩
          : Tape).moveRight
        = ⟨Symbol.blank :: L, Symbol.zero,
            List.replicate q Symbol.zero ++ Symbol.blank :: Symbol.blank :: s :: midrest⟩ := by
      rw [replicate_zero_append_cons]; simp [Tape.moveRight]
    rw [heq] at h; exact h
  -- Compose the four stages.
  have h34 := seq_runBounded_compose walkLeftToBlank moveRightOnce _ _ _ (q + 2) 1 h3 h4
  have h234 := seq_runBounded_compose moveLeftOnce (seq walkLeftToBlank moveRightOnce)
    _ _ _ 1 (q + 2 + 1) h2 h34
  have h1234 := seq_runBounded_compose (moveLeftFixedTimes 2)
    (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce)) _ _ _ 3 (1 + (q + 2 + 1)) h1 h234
  exact runBounded_mono (by omega) h1234

/-- Moving the head left `n + 1` cells across `n + 1` leading blanks: lands on the
    cell just past the blanks (head `blank`), with the `n` interior blanks and the
    original head symbol `s` flushed into the right. The tape-level fact behind
    `navBtoAGap`'s gap-crossing stage. -/
private theorem tapeMoveLeftN_blanks (n : Nat) (X R : List Symbol) (s : Symbol) :
    tapeMoveLeftN (n + 1) ⟨List.replicate (n + 1) Symbol.blank ++ X, s, R⟩
      = ⟨X, Symbol.blank, List.replicate n Symbol.blank ++ s :: R⟩ := by
  induction n generalizing X R s with
  | zero => simp [tapeMoveLeftN, Tape.moveLeft]
  | succ n ih =>
      rw [tapeMoveLeftN_succ_left,
          show List.replicate (n + 1 + 1) Symbol.blank ++ X
              = List.replicate (n + 1) Symbol.blank ++ (Symbol.blank :: X)
            from by rw [List.replicate_succ']; simp [List.append_assoc],
          ih (Symbol.blank :: X) R s]
      simp [Tape.moveLeft, List.replicate_succ]

/-- **Gap-tolerant `navBtoA` (dest slot → source slot across a wide gap).** The
    symmetric RETURN nav of `navAtoBGap`: after `counterIncrement` has grown the
    dest slot, return the head from the dest slot's leftmost cell `s` back to the
    source slot's leftmost cell, crossing a `g + 1`-wide blank gap (the relocation
    shuttle widens the A↔B gap by one blank per step). Same shape as
    `navBtoA_runBounded` with `moveLeftFixedTimes 2` generalized to
    `moveLeftFixedTimes (g + 1)`. Step bound `q + g + 6` (recovers `navBtoA` at
    `g = 1`). The return half of one gap-tolerant shuttle step. -/
theorem navBtoAGap_runBounded (q g : Nat) (L midrest : List Symbol) (s : Symbol) {B : Nat}
    (hB : q + g + 6 ≤ B) :
    RunBounded
      (seq (moveLeftFixedTimes (g + 1)) (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce)))
      ⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        s, midrest⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate q Symbol.zero ++ List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ B := by
  have h_zero : Symbol.zero ≠ Symbol.blank := by decide
  have h_pre : ∀ x ∈ List.replicate q Symbol.zero, x ≠ Symbol.blank :=
    fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  -- Stage 1: cross the `g + 1` boundary blanks.
  have h1 : RunBounded (moveLeftFixedTimes (g + 1))
      ⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        s, midrest⟩
      ⟨List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.blank,
        List.replicate g Symbol.blank ++ s :: midrest⟩ (g + 2) := by
    have h := moveLeftFixedTimes_runBounded (g + 1)
      (⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        s, midrest⟩ : Tape) (B := g + 2) (by omega)
    rwa [tapeMoveLeftN_blanks g (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L) midrest s] at h
  -- Stage 2: step onto the source run's rightmost zero.
  have h2 : RunBounded moveLeftOnce
      ⟨List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.blank,
        List.replicate g Symbol.blank ++ s :: midrest⟩
      ⟨List.replicate q Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
        List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ 1 := by
    have h := moveLeftOnce_runBounded
      (⟨List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.blank,
        List.replicate g Symbol.blank ++ s :: midrest⟩ : Tape) (B := 1) (by omega)
    have heq : (⟨List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.blank,
          List.replicate g Symbol.blank ++ s :: midrest⟩ : Tape).moveLeft
        = ⟨List.replicate q Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
            List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ := by
      simp [Tape.moveLeft, List.replicate_succ]
    rw [heq] at h; exact h
  -- Stage 3: walk left across the source run to its left boundary blank.
  have h3 : RunBounded walkLeftToBlank
      ⟨List.replicate q Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
        List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩
      ⟨L, Symbol.blank,
        List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
      (q + 2) := by
    have h := walkLeftToBlank_interior_runBounded (List.replicate q Symbol.zero) L
      (List.replicate (g + 1) Symbol.blank ++ s :: midrest) Symbol.zero h_zero h_pre
      (B := q + 2) (by simp [List.length_replicate])
    rwa [List.reverse_replicate] at h
  -- Stage 4: step back onto the source slot's leftmost zero.
  have h4 : RunBounded moveRightOnce
      ⟨L, Symbol.blank,
        List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate q Symbol.zero ++ List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ 1 := by
    have h := moveRightOnce_runBounded
      (⟨L, Symbol.blank,
        List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
        : Tape) (B := 1) (by omega)
    have heq : (⟨L, Symbol.blank,
          List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
          : Tape).moveRight
        = ⟨Symbol.blank :: L, Symbol.zero,
            List.replicate q Symbol.zero ++ List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ := by
      rw [replicate_zero_append_cons]; simp [Tape.moveRight, List.append_assoc]
    rw [heq] at h; exact h
  -- Compose the four stages.
  have h34 := seq_runBounded_compose walkLeftToBlank moveRightOnce _ _ _ (q + 2) 1 h3 h4
  have h234 := seq_runBounded_compose moveLeftOnce (seq walkLeftToBlank moveRightOnce)
    _ _ _ 1 (q + 2 + 1) h2 h34
  have h1234 := seq_runBounded_compose (moveLeftFixedTimes (g + 1))
    (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce)) _ _ _ (g + 2) (1 + (q + 2 + 1)) h1 h234
  exact runBounded_mono (by omega) h1234


/-- **Gap-tolerant `navBtoA`, g-UNIFORM (walk-based).** Identical input/output to
    `navBtoAGap_runBounded`, but the gap-crossing stage uses `walkLeftToNonblank`
    (a walk that stops at the first nonblank) instead of `moveLeftFixedTimes (g+1)`.
    The point: the underlying MACHINE
    `seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToBlank moveRightOnce))`
    is **independent of the gap width `g`**, so the gap-tolerant relocation shuttle
    can be a single fixed `loop_with_exit` body (the fixed-move version is a
    *different* TM for each iteration's gap, which `loop_with_exit` cannot host).
    Step bound `q + g + 6` (same as the fixed-move version). -/
theorem navBtoAGapWalk_runBounded (q g : Nat) (L midrest : List Symbol) (s : Symbol) {B : Nat}
    (hB : q + g + 6 ≤ B) :
    RunBounded
      (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToBlank moveRightOnce)))
      ⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        s, midrest⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate q Symbol.zero ++ List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ B := by
  have h_zero : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  have h_pre : ∀ x ∈ List.replicate q Symbol.zero, x ≠ Symbol.blank :=
    fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  -- Stage 1: step left onto the rightmost gap blank.
  have h1 : RunBounded moveLeftOnce
      ⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        s, midrest⟩
      ⟨List.replicate g Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        Symbol.blank, s :: midrest⟩ 1 := by
    have h := moveLeftOnce_runBounded
      (⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        s, midrest⟩ : Tape) (B := 1) (by omega)
    have heq : (⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
          s, midrest⟩ : Tape).moveLeft
        = ⟨List.replicate g Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
            Symbol.blank, s :: midrest⟩ := by
      simp [Tape.moveLeft, List.replicate_succ]
    rw [heq] at h; exact h
  -- Stage 2: walk left across the remaining gap blanks onto the source run's rightmost zero.
  have h2 : RunBounded walkLeftToNonblank
      ⟨List.replicate g Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L),
        Symbol.blank, s :: midrest⟩
      ⟨List.replicate q Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
        List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ (g + 2) := by
    have h := walkLeftToNonblank_runBounded (s :: midrest) g Symbol.zero
      (List.replicate q Symbol.zero ++ Symbol.blank :: L) h_zero (B := g + 2) (by omega)
    rw [show List.replicate g Symbol.blank ++ [Symbol.zero] ++
            (List.replicate q Symbol.zero ++ Symbol.blank :: L)
          = List.replicate g Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.blank :: L)
        from by rw [List.replicate_succ]; simp [List.append_assoc]] at h
    exact h
  -- Stage 3: walk left across the source run to its left boundary blank.
  have h3 : RunBounded walkLeftToBlank
      ⟨List.replicate q Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
        List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩
      ⟨L, Symbol.blank,
        List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
      (q + 2) := by
    have h := walkLeftToBlank_interior_runBounded (List.replicate q Symbol.zero) L
      (List.replicate (g + 1) Symbol.blank ++ s :: midrest) Symbol.zero h_zero h_pre
      (B := q + 2) (by simp [List.length_replicate])
    rwa [List.reverse_replicate] at h
  -- Stage 4: step back onto the source slot's leftmost zero.
  have h4 : RunBounded moveRightOnce
      ⟨L, Symbol.blank,
        List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate q Symbol.zero ++ List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ 1 := by
    have h := moveRightOnce_runBounded
      (⟨L, Symbol.blank,
        List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
        : Tape) (B := 1) (by omega)
    have heq : (⟨L, Symbol.blank,
          List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
          : Tape).moveRight
        = ⟨Symbol.blank :: L, Symbol.zero,
            List.replicate q Symbol.zero ++ List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ := by
      rw [replicate_zero_append_cons]; simp [Tape.moveRight, List.append_assoc]
    rw [heq] at h; exact h
  -- Compose the four stages.
  have h34 := seq_runBounded_compose walkLeftToBlank moveRightOnce _ _ _ (q + 2) 1 h3 h4
  have h234 := seq_runBounded_compose walkLeftToNonblank (seq walkLeftToBlank moveRightOnce)
    _ _ _ (g + 2) (q + 2 + 1) h2 h34
  have h1234 := seq_runBounded_compose moveLeftOnce
    (seq walkLeftToNonblank (seq walkLeftToBlank moveRightOnce)) _ _ _ 1 ((g + 2) + (q + 2 + 1)) h1 h234
  exact runBounded_mono (by omega) h1234


/-- **Gap-tolerant `navBtoA`, g-UNIFORM, MARK-anchored (fix (B), `13_remote_read_design.md
    §10i-ter`).** Identical to `navBtoAGapWalk_runBounded` except source slot A is bounded on
    the LEFT by a permanent `Symbol.mark` (the drain-survivable sentinel) instead of a `blank`,
    so the re-home stage walks to that `mark` (`walkLeftToMark`) rather than to a blank boundary.
    The underlying MACHINE
    `seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce))`
    is **independent of the gap width `g`** (stages 1–2 carry `mark :: L` opaquely; only the
    re-home stage differs from the blank version). This is the return-nav leaf of the
    mark-anchored `loop_with_exit` body. Step bound `q + g + 6` (same as the blank version). -/
theorem navBtoAGapMark_runBounded (q g : Nat) (L midrest : List Symbol) (s : Symbol) {B : Nat}
    (hB : q + g + 6 ≤ B) :
    RunBounded
      (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))
      ⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.mark :: L),
        s, midrest⟩
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate q Symbol.zero ++ List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ B := by
  have h_zero : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  have h_zero_mark : (Symbol.zero : Symbol) ≠ Symbol.mark := by decide
  have h_pre_mark : ∀ x ∈ List.replicate q Symbol.zero, x ≠ Symbol.mark :=
    fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  -- Stage 1: step left onto the rightmost gap blank.
  have h1 : RunBounded moveLeftOnce
      ⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.mark :: L),
        s, midrest⟩
      ⟨List.replicate g Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.mark :: L),
        Symbol.blank, s :: midrest⟩ 1 := by
    have h := moveLeftOnce_runBounded
      (⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.mark :: L),
        s, midrest⟩ : Tape) (B := 1) (by omega)
    have heq : (⟨List.replicate (g + 1) Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.mark :: L),
          s, midrest⟩ : Tape).moveLeft
        = ⟨List.replicate g Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.mark :: L),
            Symbol.blank, s :: midrest⟩ := by
      simp [Tape.moveLeft, List.replicate_succ]
    rw [heq] at h; exact h
  -- Stage 2: walk left across the remaining gap blanks onto the source run's rightmost zero.
  have h2 : RunBounded walkLeftToNonblank
      ⟨List.replicate g Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.mark :: L),
        Symbol.blank, s :: midrest⟩
      ⟨List.replicate q Symbol.zero ++ Symbol.mark :: L, Symbol.zero,
        List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ (g + 2) := by
    have h := walkLeftToNonblank_runBounded (s :: midrest) g Symbol.zero
      (List.replicate q Symbol.zero ++ Symbol.mark :: L) h_zero (B := g + 2) (by omega)
    rw [show List.replicate g Symbol.blank ++ [Symbol.zero] ++
            (List.replicate q Symbol.zero ++ Symbol.mark :: L)
          = List.replicate g Symbol.blank ++ (List.replicate (q + 1) Symbol.zero ++ Symbol.mark :: L)
        from by rw [List.replicate_succ]; simp [List.append_assoc]] at h
    exact h
  -- Stage 3: walk left across the source run to its left MARK boundary.
  have h3 : RunBounded walkLeftToMark
      ⟨List.replicate q Symbol.zero ++ Symbol.mark :: L, Symbol.zero,
        List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩
      ⟨L, Symbol.mark,
        List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
      (q + 2) := by
    have h := walkLeftToMark_runBounded (List.replicate q Symbol.zero)
      (List.replicate (g + 1) Symbol.blank ++ s :: midrest) Symbol.zero L h_zero_mark h_pre_mark
      (B := q + 2) (by simp [List.length_replicate])
    rwa [List.reverse_replicate] at h
  -- Stage 4: step back onto the source slot's leftmost zero.
  have h4 : RunBounded moveRightOnce
      ⟨L, Symbol.mark,
        List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate q Symbol.zero ++ List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ 1 := by
    have h := moveRightOnce_runBounded
      (⟨L, Symbol.mark,
        List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
        : Tape) (B := 1) (by omega)
    have heq : (⟨L, Symbol.mark,
          List.replicate q Symbol.zero ++ Symbol.zero :: (List.replicate (g + 1) Symbol.blank ++ s :: midrest)⟩
          : Tape).moveRight
        = ⟨Symbol.mark :: L, Symbol.zero,
            List.replicate q Symbol.zero ++ List.replicate (g + 1) Symbol.blank ++ s :: midrest⟩ := by
      rw [replicate_zero_append_cons]; simp [Tape.moveRight, List.append_assoc]
    rw [heq] at h; exact h
  -- Compose the four stages.
  have h34 := seq_runBounded_compose walkLeftToMark moveRightOnce _ _ _ (q + 2) 1 h3 h4
  have h234 := seq_runBounded_compose walkLeftToNonblank (seq walkLeftToMark moveRightOnce)
    _ _ _ (g + 2) (q + 2 + 1) h2 h34
  have h1234 := seq_runBounded_compose moveLeftOnce
    (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)) _ _ _ 1 ((g + 2) + (q + 2 + 1)) h1 h234
  exact runBounded_mono (by omega) h1234


-- ============================================================================
-- counterIncrement / counterDecrement as composable `RunBounded` leaves.
-- The `_run` lemmas in `Combinators` only give the final `steps … = …`
-- equation; composing the counters inside a `RunBounded` chain (the relocation
-- shuttle, `13_remote_read_design.md §10i`) additionally needs the
-- *running-throughout* witness (`∀ i < bound, ∃ q, state = running q`). We
-- build that here (mirroring the `moveRightFixedTimes_config_at` recipe over the
-- walk phases), then package both counters with `runBounded_of_parts`.
-- ============================================================================

/-- **`counterIncrement` state-0 walk, per-step config** (for `i ≤ k`): the head
    stays on a `zero`, `i` counter cells pushed into `left`. -/
theorem counterIncrement_state0_walkAt (k : Nat) :
    ∀ i, i ≤ k → ∀ (L R : List Symbol),
      steps counterIncrement
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨L, Symbol.zero, List.replicate k Symbol.zero ++ Symbol.blank :: R⟩⟩ i
        = ⟨MachineState.running ⟨0, by omega⟩,
            ⟨List.replicate i Symbol.zero ++ L, Symbol.zero,
              List.replicate (k - i) Symbol.zero ++ Symbol.blank :: R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i
  induction i with
  | zero => intro _ L R; rfl
  | succ i ih =>
      intro hi L R
      have hrep : List.replicate (k - i) Symbol.zero ++ Symbol.blank :: R
          = Symbol.zero :: (List.replicate (k - i - 1) Symbol.zero ++ Symbol.blank :: R) := by
        obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
        rw [hm]; simp [List.replicate_succ]
      rw [steps_succ, ih (by omega) L R, hrep,
          step_counterIncrement_state0_nonblank
            ⟨List.replicate i Symbol.zero ++ L, Symbol.zero,
              Symbol.zero :: (List.replicate (k - i - 1) Symbol.zero ++ Symbol.blank :: R)⟩ hz]
      simp [Tape.moveRight, List.replicate_succ, Nat.sub_sub]

/-- **`counterIncrement` state-0 walk stays running** for the whole `k + 2`-step
    phase (ends in state 1, still running). -/
theorem counterIncrement_state0_walkRunning (k : Nat) (L R : List Symbol) :
    ∀ i, i ≤ k + 2 → ∃ q, (steps counterIncrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨L, Symbol.zero, List.replicate k Symbol.zero ++ Symbol.blank :: R⟩⟩ i).state
      = MachineState.running q := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i hi
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · exact ⟨_, by rw [counterIncrement_state0_walkAt k i (by omega) L R]⟩
  · rcases Nat.lt_or_ge i (k + 2) with h2 | h2
    · have hik : i = k + 1 := by omega
      subst hik
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [steps_succ, counterIncrement_state0_walkAt k k (Nat.le_refl k) L R,
          step_counterIncrement_state0_nonblank
            ⟨List.replicate k Symbol.zero ++ L, Symbol.zero,
              List.replicate (k - k) Symbol.zero ++ Symbol.blank :: R⟩ hz]
    · have hik : i = k + 2 := by omega
      subst hik
      exact ⟨_, by rw [counterIncrement_state0_walkToBlankRep k L R]⟩

/-- **`counterIncrement` state-3 walk, per-step config** (for `i ≤ k`): the head
    stays on a `zero`, `i` cells pulled in from `left`. -/
theorem counterIncrement_state3_walkAt (k : Nat) :
    ∀ i, i ≤ k → ∀ (L R : List Symbol),
      steps counterIncrement
          ⟨MachineState.running ⟨3, by omega⟩,
            ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩ i
        = ⟨MachineState.running ⟨3, by omega⟩,
            ⟨List.replicate (k - i) Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
              List.replicate i Symbol.zero ++ R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i
  induction i with
  | zero => intro _ L R; rfl
  | succ i ih =>
      intro hi L R
      have hrep : List.replicate (k - i) Symbol.zero ++ Symbol.blank :: L
          = Symbol.zero :: (List.replicate (k - i - 1) Symbol.zero ++ Symbol.blank :: L) := by
        obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
        rw [hm]; simp [List.replicate_succ]
      rw [steps_succ, ih (by omega) L R, hrep,
          step_counterIncrement_state3_nonblank
            ⟨Symbol.zero :: (List.replicate (k - i - 1) Symbol.zero ++ Symbol.blank :: L),
              Symbol.zero, List.replicate i Symbol.zero ++ R⟩ hz]
      simp [Tape.moveLeft, List.replicate_succ, Nat.sub_sub]

/-- **`counterIncrement` state-3 walk stays running** for `i ≤ k + 1` (it halts
    at step `k + 2`). -/
theorem counterIncrement_state3_walkRunning (k : Nat) (L R : List Symbol) :
    ∀ i, i ≤ k + 1 → ∃ q, (steps counterIncrement
        ⟨MachineState.running ⟨3, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩ i).state
      = MachineState.running q := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i hi
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · exact ⟨_, by rw [counterIncrement_state3_walkAt k i (by omega) L R]⟩
  · have hik : i = k + 1 := by omega
    subst hik
    refine ⟨⟨3, by omega⟩, ?_⟩
    rw [steps_succ, counterIncrement_state3_walkAt k k (Nat.le_refl k) L R,
        step_counterIncrement_state3_nonblank
          ⟨List.replicate (k - k) Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
            List.replicate k Symbol.zero ++ R⟩ hz]

/-- **`counterIncrement` runs throughout its full `2k+7`-step execution.** The
    running-throughout witness `runBounded_of_parts` needs. -/
theorem counterIncrement_running (k : Nat) (L R : List Symbol) (r : Symbol) :
    ∀ i, i < 2 * k + 7 → ∃ q, (steps counterIncrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨Symbol.blank :: L, Symbol.zero,
            List.replicate k Symbol.zero ++ Symbol.blank :: r :: R⟩⟩ i).state
      = MachineState.running q := by
  intro i hi
  rcases Nat.lt_or_ge i (k + 2) with hA | hA
  · exact counterIncrement_state0_walkRunning k (Symbol.blank :: L) (r :: R) i (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = (k + 2) + j := ⟨i - (k + 2), by omega⟩
    rw [steps_add, counterIncrement_state0_walkToBlankRep k (Symbol.blank :: L) (r :: R)]
    rcases Nat.lt_or_ge j 1 with hj0 | hj1
    · have hj : j = 0 := by omega
      subst hj; exact ⟨_, rfl⟩
    · rcases Nat.lt_or_ge j 2 with hj1' | hj2
      · have hj : j = 1 := by omega
        subst hj
        refine ⟨⟨2, by omega⟩, ?_⟩
        show (step counterIncrement
            ⟨MachineState.running ⟨1, by omega⟩,
              ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L,
                Symbol.blank, r :: R⟩⟩).state = _
        rw [step_counterIncrement_state1
              ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L,
                Symbol.blank, r :: R⟩]
      · obtain ⟨j', rfl⟩ : ∃ j', j = 2 + j' := ⟨j - 2, by omega⟩
        rw [steps_add]
        have hC3 : steps counterIncrement
              ⟨MachineState.running ⟨1, by omega⟩,
                ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L,
                  Symbol.blank, r :: R⟩⟩ 2
            = ⟨MachineState.running ⟨3, by omega⟩,
                ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero, r :: R⟩⟩ := by
          show step counterIncrement (step counterIncrement
              ⟨MachineState.running ⟨1, by omega⟩,
                ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L,
                  Symbol.blank, r :: R⟩⟩) = _
          rw [step_counterIncrement_state1
                ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L,
                  Symbol.blank, r :: R⟩]
          have hwr : (⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L,
                  Symbol.blank, r :: R⟩ : Tape).write Symbol.zero
                = ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L,
                    Symbol.zero, r :: R⟩ := by simp [Tape.write]
          rw [hwr]
          have hmr : (⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L,
                  Symbol.zero, r :: R⟩ : Tape).moveRight
                = ⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L),
                    r, R⟩ := by simp [Tape.moveRight]
          rw [hmr, step_counterIncrement_state2
                ⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L),
                  r, R⟩]
          have hml : (⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L),
                  r, R⟩ : Tape).moveLeft
                = ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L,
                    Symbol.zero, r :: R⟩ := by simp [Tape.moveLeft]
          rw [hml]
          have hleft : List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L
                     = List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L := by
            rw [List.replicate_succ']; simp [List.append_assoc]
          rw [hleft]
        rw [hC3]
        exact counterIncrement_state3_walkRunning (k + 1) L (r :: R) j' (by omega)

/-- **`counterIncrement` as a composable `RunBounded` leaf** (the "add one unit
    to the dest slot" half of the relocation shuttle, `§10i`). Step bound
    `2k+7`. -/
theorem counterIncrement_runBounded (k : Nat) (L R : List Symbol) (r : Symbol) {B : Nat}
    (hB : 2 * k + 7 ≤ B) :
    RunBounded counterIncrement
      ⟨Symbol.blank :: L, Symbol.zero, List.replicate k Symbol.zero ++ Symbol.blank :: r :: R⟩
      ⟨Symbol.blank :: L, Symbol.zero, List.replicate (k + 1) Symbol.zero ++ r :: R⟩ B :=
  runBounded_of_parts counterIncrement
    ⟨Symbol.blank :: L, Symbol.zero, List.replicate k Symbol.zero ++ Symbol.blank :: r :: R⟩
    (2 * k + 7)
    ⟨Symbol.blank :: L, Symbol.zero, List.replicate (k + 1) Symbol.zero ++ r :: R⟩ B
    (congrArg Config.state (counterIncrement_run k L R r))
    (congrArg Config.tape (counterIncrement_run k L R r))
    (counterIncrement_running k L R r)
    hB

-- ----------------------------------------------------------------------------
-- counterDecrement RunBounded leaf (mirror of the counterIncrement chain above).
-- ----------------------------------------------------------------------------

/-- **`counterDecrement` state-0 walk, per-step config** (for `i ≤ m`): the head
    stays on a `zero`, `i` cells pushed into `left`. -/
theorem counterDecrement_state0_walkAt (m : Nat) :
    ∀ i, i ≤ m → ∀ (L R : List Symbol),
      steps counterDecrement
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩ i
        = ⟨MachineState.running ⟨0, by omega⟩,
            ⟨List.replicate i Symbol.zero ++ L, Symbol.zero,
              List.replicate (m - i) Symbol.zero ++ Symbol.blank :: R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i
  induction i with
  | zero => intro _ L R; rfl
  | succ i ih =>
      intro hi L R
      have hrep : List.replicate (m - i) Symbol.zero ++ Symbol.blank :: R
          = Symbol.zero :: (List.replicate (m - i - 1) Symbol.zero ++ Symbol.blank :: R) := by
        obtain ⟨n, hn⟩ : ∃ n, m - i = n + 1 := ⟨m - i - 1, by omega⟩
        rw [hn]; simp [List.replicate_succ]
      rw [steps_succ, ih (by omega) L R, hrep,
          step_counterDecrement_state0_nonblank
            ⟨List.replicate i Symbol.zero ++ L, Symbol.zero,
              Symbol.zero :: (List.replicate (m - i - 1) Symbol.zero ++ Symbol.blank :: R)⟩ hz]
      simp [Tape.moveRight, List.replicate_succ, Nat.sub_sub]

/-- **`counterDecrement` state-0 walk stays running** for the whole `m + 2`-step
    phase (ends in state 1, still running). -/
theorem counterDecrement_state0_walkRunning (m : Nat) (L R : List Symbol) :
    ∀ i, i ≤ m + 2 → ∃ q, (steps counterDecrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩ i).state
      = MachineState.running q := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i hi
  rcases Nat.lt_or_ge i (m + 1) with h | h
  · exact ⟨_, by rw [counterDecrement_state0_walkAt m i (by omega) L R]⟩
  · rcases Nat.lt_or_ge i (m + 2) with h2 | h2
    · have hik : i = m + 1 := by omega
      subst hik
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [steps_succ, counterDecrement_state0_walkAt m m (Nat.le_refl m) L R,
          step_counterDecrement_state0_nonblank
            ⟨List.replicate m Symbol.zero ++ L, Symbol.zero,
              List.replicate (m - m) Symbol.zero ++ Symbol.blank :: R⟩ hz]
    · have hik : i = m + 2 := by omega
      subst hik
      exact ⟨_, by rw [counterDecrement_state0_walkRight m L R]⟩

/-- **`counterDecrement` state-2 walk, per-step config** (for `i ≤ k`): the head
    stays on a `zero`, `i` cells pulled in from `left`. -/
theorem counterDecrement_state2_walkAt (k : Nat) :
    ∀ i, i ≤ k → ∀ (L R : List Symbol),
      steps counterDecrement
          ⟨MachineState.running ⟨2, by omega⟩,
            ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩ i
        = ⟨MachineState.running ⟨2, by omega⟩,
            ⟨List.replicate (k - i) Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
              List.replicate i Symbol.zero ++ R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i
  induction i with
  | zero => intro _ L R; rfl
  | succ i ih =>
      intro hi L R
      have hrep : List.replicate (k - i) Symbol.zero ++ Symbol.blank :: L
          = Symbol.zero :: (List.replicate (k - i - 1) Symbol.zero ++ Symbol.blank :: L) := by
        obtain ⟨n, hn⟩ : ∃ n, k - i = n + 1 := ⟨k - i - 1, by omega⟩
        rw [hn]; simp [List.replicate_succ]
      rw [steps_succ, ih (by omega) L R, hrep,
          step_counterDecrement_state2_nonblank
            ⟨Symbol.zero :: (List.replicate (k - i - 1) Symbol.zero ++ Symbol.blank :: L),
              Symbol.zero, List.replicate i Symbol.zero ++ R⟩ hz]
      simp [Tape.moveLeft, List.replicate_succ, Nat.sub_sub]

/-- **`counterDecrement` state-2 walk stays running** for `i ≤ k + 1` (it halts
    at step `k + 2`). -/
theorem counterDecrement_state2_walkRunning (k : Nat) (L R : List Symbol) :
    ∀ i, i ≤ k + 1 → ∃ q, (steps counterDecrement
        ⟨MachineState.running ⟨2, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩ i).state
      = MachineState.running q := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i hi
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · exact ⟨_, by rw [counterDecrement_state2_walkAt k i (by omega) L R]⟩
  · have hik : i = k + 1 := by omega
    subst hik
    refine ⟨⟨2, by omega⟩, ?_⟩
    rw [steps_succ, counterDecrement_state2_walkAt k k (Nat.le_refl k) L R,
        step_counterDecrement_state2_nonblank
          ⟨List.replicate (k - k) Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
            List.replicate k Symbol.zero ++ R⟩ hz]

/-- **`counterDecrement` runs throughout its full `2k+6`-step execution.** -/
theorem counterDecrement_running (k : Nat) (L R : List Symbol) :
    ∀ i, i < 2 * k + 6 → ∃ q, (steps counterDecrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨Symbol.blank :: L, Symbol.zero,
            List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ i).state
      = MachineState.running q := by
  intro i hi
  rcases Nat.lt_or_ge i ((k + 1) + 2) with hA | hA
  · exact counterDecrement_state0_walkRunning (k + 1) (Symbol.blank :: L) R i (by omega)
  · obtain ⟨s, rfl⟩ : ∃ s, i = ((k + 1) + 2) + s := ⟨i - ((k + 1) + 2), by omega⟩
    rw [steps_add, counterDecrement_state0_walkRight (k + 1) (Symbol.blank :: L) R]
    rcases Nat.lt_or_ge s 1 with hs0 | hs1
    · have hs : s = 0 := by omega
      subst hs; exact ⟨_, rfl⟩
    · obtain ⟨s', rfl⟩ : ∃ s', s = 1 + s' := ⟨s - 1, by omega⟩
      rw [steps_add]
      have hC2 : steps counterDecrement
            ⟨MachineState.running ⟨1, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
                Symbol.blank :: R⟩⟩ 1
          = ⟨MachineState.running ⟨2, by omega⟩,
              ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
                Symbol.blank :: Symbol.blank :: R⟩⟩ := by
        show step counterDecrement
            ⟨MachineState.running ⟨1, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
                Symbol.blank :: R⟩⟩ = _
        rw [step_counterDecrement_state1
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
                Symbol.blank :: R⟩]
        have hrep : List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L
                  = Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.blank :: L) := by
          rw [List.replicate_succ]; rfl
        rw [hrep]; simp [Tape.write, Tape.moveLeft]
      rw [hC2]
      exact counterDecrement_state2_walkRunning k L (Symbol.blank :: Symbol.blank :: R) s' (by omega)

/-- **`counterDecrement` as a composable `RunBounded` leaf** (the "consume one
    unit from the source slot" half of the relocation shuttle, `§10i`). Step
    bound `2k+6`. -/
theorem counterDecrement_runBounded (k : Nat) (L R : List Symbol) {B : Nat}
    (hB : 2 * k + 6 ≤ B) :
    RunBounded counterDecrement
      ⟨Symbol.blank :: L, Symbol.zero, List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank :: R⟩ B :=
  runBounded_of_parts counterDecrement
    ⟨Symbol.blank :: L, Symbol.zero, List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩
    (2 * k + 6)
    ⟨Symbol.blank :: L, Symbol.zero,
      List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank :: R⟩ B
    (congrArg Config.state (counterDecrement_run k L R))
    (congrArg Config.tape (counterDecrement_run k L R))
    (counterDecrement_running k L R)
    hB

-- ============================================================================
-- counterDecrementMark — RunBounded packaging (mark-anchored decrement leaf,
-- `13_remote_read_design.md §10i-ter`). Mirror of the counterDecrement leaf.
-- ============================================================================

/-- **`counterDecrementMark` state-0 walk, per-step config** (identical to the
    `counterDecrement` version; states 0,1 are unchanged). -/
theorem counterDecrementMark_state0_walkAt (m : Nat) :
    ∀ i, i ≤ m → ∀ (L R : List Symbol),
      steps counterDecrementMark
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩ i
        = ⟨MachineState.running ⟨0, by omega⟩,
            ⟨List.replicate i Symbol.zero ++ L, Symbol.zero,
              List.replicate (m - i) Symbol.zero ++ Symbol.blank :: R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i
  induction i with
  | zero => intro _ L R; rfl
  | succ i ih =>
      intro hi L R
      have hrep : List.replicate (m - i) Symbol.zero ++ Symbol.blank :: R
          = Symbol.zero :: (List.replicate (m - i - 1) Symbol.zero ++ Symbol.blank :: R) := by
        obtain ⟨n, hn⟩ : ∃ n, m - i = n + 1 := ⟨m - i - 1, by omega⟩
        rw [hn]; simp [List.replicate_succ]
      rw [steps_succ, ih (by omega) L R, hrep,
          step_counterDecrementMark_state0_nonblank
            ⟨List.replicate i Symbol.zero ++ L, Symbol.zero,
              Symbol.zero :: (List.replicate (m - i - 1) Symbol.zero ++ Symbol.blank :: R)⟩ hz]
      simp [Tape.moveRight, List.replicate_succ, Nat.sub_sub]

/-- **`counterDecrementMark` state-0 walk stays running** for the whole `m + 2`-step phase. -/
theorem counterDecrementMark_state0_walkRunning (m : Nat) (L R : List Symbol) :
    ∀ i, i ≤ m + 2 → ∃ q, (steps counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩ i).state
      = MachineState.running q := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro i hi
  rcases Nat.lt_or_ge i (m + 1) with h | h
  · exact ⟨_, by rw [counterDecrementMark_state0_walkAt m i (by omega) L R]⟩
  · rcases Nat.lt_or_ge i (m + 2) with h2 | h2
    · have hik : i = m + 1 := by omega
      subst hik
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [steps_succ, counterDecrementMark_state0_walkAt m m (Nat.le_refl m) L R,
          step_counterDecrementMark_state0_nonblank
            ⟨List.replicate m Symbol.zero ++ L, Symbol.zero,
              List.replicate (m - m) Symbol.zero ++ Symbol.blank :: R⟩ hz]
    · have hik : i = m + 2 := by omega
      subst hik
      exact ⟨_, by rw [counterDecrementMark_state0_walkRight m L R]⟩

/-- **`counterDecrementMark` state-2 walk, per-step config** (mark boundary):
    the head stays on a `zero`, `i` cells pulled in from `left`. -/
theorem counterDecrementMark_state2_walkAt (k : Nat) :
    ∀ i, i ≤ k → ∀ (L R : List Symbol),
      steps counterDecrementMark
          ⟨MachineState.running ⟨2, by omega⟩,
            ⟨List.replicate k Symbol.zero ++ Symbol.mark :: L, Symbol.zero, R⟩⟩ i
        = ⟨MachineState.running ⟨2, by omega⟩,
            ⟨List.replicate (k - i) Symbol.zero ++ Symbol.mark :: L, Symbol.zero,
              List.replicate i Symbol.zero ++ R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.mark := by decide
  intro i
  induction i with
  | zero => intro _ L R; rfl
  | succ i ih =>
      intro hi L R
      have hrep : List.replicate (k - i) Symbol.zero ++ Symbol.mark :: L
          = Symbol.zero :: (List.replicate (k - i - 1) Symbol.zero ++ Symbol.mark :: L) := by
        obtain ⟨n, hn⟩ : ∃ n, k - i = n + 1 := ⟨k - i - 1, by omega⟩
        rw [hn]; simp [List.replicate_succ]
      rw [steps_succ, ih (by omega) L R, hrep,
          step_counterDecrementMark_state2_nonmark
            ⟨Symbol.zero :: (List.replicate (k - i - 1) Symbol.zero ++ Symbol.mark :: L),
              Symbol.zero, List.replicate i Symbol.zero ++ R⟩ hz]
      simp [Tape.moveLeft, List.replicate_succ, Nat.sub_sub]

/-- **`counterDecrementMark` state-2 walk stays running** for `i ≤ k + 1`. -/
theorem counterDecrementMark_state2_walkRunning (k : Nat) (L R : List Symbol) :
    ∀ i, i ≤ k + 1 → ∃ q, (steps counterDecrementMark
        ⟨MachineState.running ⟨2, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.mark :: L, Symbol.zero, R⟩⟩ i).state
      = MachineState.running q := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.mark := by decide
  intro i hi
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · exact ⟨_, by rw [counterDecrementMark_state2_walkAt k i (by omega) L R]⟩
  · have hik : i = k + 1 := by omega
    subst hik
    refine ⟨⟨2, by omega⟩, ?_⟩
    rw [steps_succ, counterDecrementMark_state2_walkAt k k (Nat.le_refl k) L R,
        step_counterDecrementMark_state2_nonmark
          ⟨List.replicate (k - k) Symbol.zero ++ Symbol.mark :: L, Symbol.zero,
            List.replicate k Symbol.zero ++ R⟩ hz]

/-- **`counterDecrementMark` runs throughout its full `2k+6`-step execution.** -/
theorem counterDecrementMark_running (k : Nat) (L R : List Symbol) :
    ∀ i, i < 2 * k + 6 → ∃ q, (steps counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨Symbol.mark :: L, Symbol.zero,
            List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ i).state
      = MachineState.running q := by
  intro i hi
  rcases Nat.lt_or_ge i ((k + 1) + 2) with hA | hA
  · exact counterDecrementMark_state0_walkRunning (k + 1) (Symbol.mark :: L) R i (by omega)
  · obtain ⟨s, rfl⟩ : ∃ s, i = ((k + 1) + 2) + s := ⟨i - ((k + 1) + 2), by omega⟩
    rw [steps_add, counterDecrementMark_state0_walkRight (k + 1) (Symbol.mark :: L) R]
    rcases Nat.lt_or_ge s 1 with hs0 | hs1
    · have hs : s = 0 := by omega
      subst hs; exact ⟨_, rfl⟩
    · obtain ⟨s', rfl⟩ : ∃ s', s = 1 + s' := ⟨s - 1, by omega⟩
      rw [steps_add]
      have hC2 : steps counterDecrementMark
            ⟨MachineState.running ⟨1, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L, Symbol.zero,
                Symbol.blank :: R⟩⟩ 1
          = ⟨MachineState.running ⟨2, by omega⟩,
              ⟨List.replicate k Symbol.zero ++ Symbol.mark :: L, Symbol.zero,
                Symbol.blank :: Symbol.blank :: R⟩⟩ := by
        show step counterDecrementMark
            ⟨MachineState.running ⟨1, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L, Symbol.zero,
                Symbol.blank :: R⟩⟩ = _
        rw [step_counterDecrementMark_state1
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L, Symbol.zero,
                Symbol.blank :: R⟩]
        have hrep : List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L
                  = Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.mark :: L) := by
          rw [List.replicate_succ]; rfl
        rw [hrep]; simp [Tape.write, Tape.moveLeft]
      rw [hC2]
      exact counterDecrementMark_state2_walkRunning k L (Symbol.blank :: Symbol.blank :: R) s' (by omega)

/-- **`counterDecrementMark` as a composable `RunBounded` leaf** (the mark-anchored
    "consume one unit from the source slot" half of the relocation shuttle,
    `§10i-ter` fix (B)). Step bound `2k+6`. -/
theorem counterDecrementMark_runBounded (k : Nat) (L R : List Symbol) {B : Nat}
    (hB : 2 * k + 6 ≤ B) :
    RunBounded counterDecrementMark
      ⟨Symbol.mark :: L, Symbol.zero, List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank :: R⟩ B :=
  runBounded_of_parts counterDecrementMark
    ⟨Symbol.mark :: L, Symbol.zero, List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩
    (2 * k + 6)
    ⟨Symbol.mark :: L, Symbol.zero,
      List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank :: R⟩ B
    (congrArg Config.state (counterDecrementMark_run k L R))
    (congrArg Config.tape (counterDecrementMark_run k L R))
    (counterDecrementMark_running k L R)
    hB

/-- **`counterDecrementMark` runs throughout its 4-step LONE execution.** The four
    intermediate states are `running 0, running 0, running 1, running 2` (the run
    halt-accepts at step 4) — all running, as `runBounded_of_parts` needs. -/
theorem counterDecrementMark_running_lone (L R : List Symbol) :
    ∀ i, i < 4 → ∃ q, (steps counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩ i).state
      = MachineState.running q := by
  have h0 : step counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩
      = ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.zero :: Symbol.mark :: L, Symbol.blank, R⟩⟩ := by
    rw [step_counterDecrementMark_state0_nonblank
      (⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩ : Tape)
      (show (Symbol.zero : Symbol) ≠ Symbol.blank by decide)]; rfl
  have h1 : step counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.zero :: Symbol.mark :: L, Symbol.blank, R⟩⟩
      = ⟨MachineState.running ⟨1, by omega⟩, ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩ := by
    rw [step_counterDecrementMark_state0_blank
      (⟨Symbol.zero :: Symbol.mark :: L, Symbol.blank, R⟩ : Tape)
      (rfl : (Symbol.blank : Symbol) = Symbol.blank)]; rfl
  have h2 : step counterDecrementMark
        ⟨MachineState.running ⟨1, by omega⟩, ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩
      = ⟨MachineState.running ⟨2, by omega⟩, ⟨L, Symbol.mark, Symbol.blank :: Symbol.blank :: R⟩⟩ := by
    rw [step_counterDecrementMark_state1]; rfl
  intro i hi
  rcases i with _ | _ | _ | _ | i
  · exact ⟨⟨0, by omega⟩, rfl⟩
  · exact ⟨⟨0, by omega⟩, by simp only [steps_succ, steps_zero]; rw [h0]⟩
  · exact ⟨⟨1, by omega⟩, by simp only [steps_succ, steps_zero]; rw [h0, h1]⟩
  · exact ⟨⟨2, by omega⟩, by simp only [steps_succ, steps_zero]; rw [h0, h1, h2]⟩
  · omega

/-- **`counterDecrementMark` LONE-unit `RunBounded` leaf** (`§10i-quater`). The
    final-iteration consume half of the relocation loop: a single unit in the
    source slot (head `zero` against the gap `blank`, permanent left `mark`) is
    erased and the head re-homes onto mark + 1 = the gap `blank`. This is what
    makes `loop_with_exit … Symbol.blank` exit after A fully drains. Step bound 4. -/
theorem counterDecrementMark_runBounded_lone (L R : List Symbol) {B : Nat}
    (hB : 4 ≤ B) :
    RunBounded counterDecrementMark
      ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩
      ⟨Symbol.mark :: L, Symbol.blank, Symbol.blank :: R⟩ B :=
  runBounded_of_parts counterDecrementMark
    ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩
    4
    ⟨Symbol.mark :: L, Symbol.blank, Symbol.blank :: R⟩ B
    (congrArg Config.state (counterDecrementMark_run_lone L R))
    (congrArg Config.tape (counterDecrementMark_run_lone L R))
    (counterDecrementMark_running_lone L R)
    hB

/-- **`relocateUnit` — one shuttle step of the `skipJPayloadCells` relocation
    (`13_remote_read_design.md §10i`).** Composes the four scratch-region leaves:
    `counterDecrement` (consume one unit from source slot A) → `navAtoB` (cross to
    dest slot B) → `counterIncrement` (deposit it in B) → `navBtoA` (return the
    head to A). Net effect: one `zero` unit relocated A→B, the head restored to
    A's leftmost cell; the payload is untouched. Source A starts with `k + 2`
    units (`k + 1` after the decrement) separated from dest B (`k' + 1` units,
    `k' + 2` after the increment) by a single `blank`; the decrement widens that
    gap to two `blank`s, which the navigation then consumes. Step bound
    `4k + 2k' + 25`. -/
theorem relocateUnit_runBounded (k k' : Nat) (L R' : List Symbol) (r : Symbol) {B : Nat}
    (hB : 4 * k + 2 * k' + 25 ≤ B) :
    RunBounded
      (seq counterDecrement
        (seq (seq walkRightToBlank (moveRightFixedTimes 2))
          (seq counterIncrement
            (seq (moveLeftFixedTimes 2)
              (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce))))))
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate (k + 1) Symbol.zero ++ Symbol.blank ::
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R')⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank ::
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ B := by
  have h_zero : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  have h_pre : ∀ x ∈ List.replicate k Symbol.zero, x ≠ Symbol.blank :=
    fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  -- Stage 1: counterDecrement (consume one unit from source slot A).
  have h1 := counterDecrement_runBounded k L
      (Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))
      (B := 2 * k + 6) (Nat.le_refl _)
  -- Stage 2: navAtoB (cross the (now two-blank) gap to dest slot B).
  have h2 : RunBounded (seq walkRightToBlank (moveRightFixedTimes 2))
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank ::
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R')⟩
      ⟨Symbol.blank :: Symbol.blank :: (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L),
        Symbol.zero, List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'⟩
      (k + 5) := by
    have h := navAtoB_runBounded (List.replicate k Symbol.zero) (Symbol.blank :: L)
      (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R') Symbol.zero Symbol.zero
      h_zero h_pre (B := k + 5) (by simp [List.length_replicate])
    rw [List.reverse_replicate] at h
    have hL : List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L
            = List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L := by
      rw [List.replicate_succ']; simp [List.append_assoc]
    rw [hL] at h
    exact h
  -- Stage 3: counterIncrement (deposit the unit in dest slot B).
  have h3 := counterIncrement_runBounded k'
      (Symbol.blank :: (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L)) R' r
      (B := 2 * k' + 7) (Nat.le_refl _)
  -- Stage 4: navBtoA (return the head to source slot A).
  have h4 := navBtoA_runBounded k L (List.replicate (k' + 1) Symbol.zero ++ r :: R') Symbol.zero
      (B := k + 7) (Nat.le_refl _)
  -- Compose the four stages.
  have h34 := seq_runBounded_compose counterIncrement
    (seq (moveLeftFixedTimes 2) (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce)))
    _ _ _ (2 * k' + 7) (k + 7) h3 h4
  have h234 := seq_runBounded_compose (seq walkRightToBlank (moveRightFixedTimes 2))
    (seq counterIncrement
      (seq (moveLeftFixedTimes 2) (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce))))
    _ _ _ (k + 5) ((2 * k' + 7) + (k + 7)) h2 h34
  have h1234 := seq_runBounded_compose counterDecrement
    (seq (seq walkRightToBlank (moveRightFixedTimes 2))
      (seq counterIncrement
        (seq (moveLeftFixedTimes 2) (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce)))))
    _ _ _ (2 * k + 6) ((k + 5) + ((2 * k' + 7) + (k + 7))) h1 h234
  exact runBounded_mono (by omega) h1234

/-- **`relocateUnitGap` — one gap-tolerant shuttle step.** Like `relocateUnit`
    but parameterized by the incoming A↔B gap width: the source slot A and dest
    slot B are separated by `g + 1` boundary blanks (not exactly one). Composes the
    four scratch-region leaves with the gap-tolerant navigation gadgets:
    `counterDecrement` (consume one unit from A, widening the gap to `g + 2`) →
    `navAtoBGap` (cross the `g + 2`-blank gap to B) → `counterIncrement` (deposit
    in B) → `navBtoAGap` (return the head to A across the wide gap). Net: one `zero`
    unit relocated A→B, head restored to A's leftmost, payload untouched, and the
    **output gap widened to `g + 2`** — so this is the `loop_with_exit` body over a
    gap-width-indexed tape family (`relocateUnit` is the `g = 0` reference). Step
    bound `4k + 2k' + 2g + 25`. -/
theorem relocateUnitGap_runBounded (k k' g : Nat) (L R' : List Symbol) (r : Symbol) {B : Nat}
    (hB : 4 * k + 2 * k' + 2 * g + 25 ≤ B) :
    RunBounded
      (seq counterDecrement
        (seq (seq walkRightToBlank walkRightToNonblank)
          (seq counterIncrement
            (seq (moveLeftFixedTimes (g + 2))
              (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce))))))
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: (List.replicate g Symbol.blank ++
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ List.replicate (g + 2) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ B := by
  have h_zero : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  have h_pre : ∀ x ∈ List.replicate k Symbol.zero, x ≠ Symbol.blank :=
    fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  -- canonical left fragment shared by stages 2-3.
  have hcanon : Symbol.blank :: (List.replicate (g + 1) Symbol.blank ++
        (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L))
      = List.replicate (g + 2) Symbol.blank ++
        (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L) := by
    simp [List.replicate_succ]
  -- Stage 1: counterDecrement (consume one unit from A, widening the gap to g+2).
  have h1 := counterDecrement_runBounded k L
      (List.replicate g Symbol.blank ++ Symbol.zero ::
        (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))
      (B := 2 * k + 6) (Nat.le_refl _)
  -- Stage 2: navAtoBGap (cross the (g+2)-blank gap to dest slot B).
  have h2 : RunBounded (seq walkRightToBlank walkRightToNonblank)
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank ::
          (List.replicate g Symbol.blank ++
            Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨List.replicate (g + 2) Symbol.blank ++ (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L),
        Symbol.zero, List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'⟩
      (k + (g + 1) + 4) := by
    have h := navAtoBGap_runBounded (List.replicate k Symbol.zero) (Symbol.blank :: L)
      (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R') (g + 1) Symbol.zero Symbol.zero
      h_zero h_pre h_zero (B := k + (g + 1) + 4) (by simp [List.length_replicate])
    rw [List.reverse_replicate,
        show List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L
            = List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L
          from by rw [List.replicate_succ']; simp [List.append_assoc],
        show List.replicate (g + 1) Symbol.blank ++ [Symbol.zero] ++
              (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R')
            = Symbol.blank :: (List.replicate g Symbol.blank ++
              Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))
          from by rw [List.replicate_succ]; simp [List.append_assoc]] at h
    exact h
  -- Stage 3: counterIncrement (deposit the unit in dest slot B).
  have h3 := counterIncrement_runBounded k'
      (List.replicate (g + 1) Symbol.blank ++ (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L))
      R' r (B := 2 * k' + 7) (Nat.le_refl _)
  rw [hcanon] at h3
  -- Stage 4: navBtoAGap (return the head to source slot A across the wide gap).
  have h4 := navBtoAGap_runBounded k (g + 1) L
      (List.replicate (k' + 1) Symbol.zero ++ r :: R') Symbol.zero
      (B := k + (g + 1) + 6) (Nat.le_refl _)
  -- Compose the four stages.
  have h34 := seq_runBounded_compose counterIncrement
    (seq (moveLeftFixedTimes (g + 2)) (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce)))
    _ _ _ (2 * k' + 7) (k + (g + 1) + 6) h3 h4
  have h234 := seq_runBounded_compose (seq walkRightToBlank walkRightToNonblank)
    (seq counterIncrement
      (seq (moveLeftFixedTimes (g + 2)) (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce))))
    _ _ _ (k + (g + 1) + 4) ((2 * k' + 7) + (k + (g + 1) + 6)) h2 h34
  have h1234 := seq_runBounded_compose counterDecrement
    (seq (seq walkRightToBlank walkRightToNonblank)
      (seq counterIncrement
        (seq (moveLeftFixedTimes (g + 2)) (seq moveLeftOnce (seq walkLeftToBlank moveRightOnce)))))
    _ _ _ (2 * k + 6) ((k + (g + 1) + 4) + ((2 * k' + 7) + (k + (g + 1) + 6))) h1 h234
  exact runBounded_mono (by omega) h1234

/-- **`relocateUnitGapU` — one gap-tolerant shuttle step, g-UNIFORM body.**
    Identical I/O to `relocateUnitGap_runBounded`, but the return-nav stage uses
    the g-uniform `navBtoAGapWalk` machine instead of `navBtoAGap`. Consequently the
    whole shuttle-step MACHINE
    `seq counterDecrement (seq (seq walkRightToBlank walkRightToNonblank)
       (seq counterIncrement (seq moveLeftOnce
         (seq walkLeftToNonblank (seq walkLeftToBlank moveRightOnce)))))`
    is **independent of the gap width `g`** — it relocates one unit A→B and widens
    the gap `g + 1 → g + 2` regardless of `g`. This is the single fixed
    `loop_with_exit` body for the relocation shuttle over the gap-width-indexed tape
    family. Step bound `4k + 2k' + 2g + 25`. -/
theorem relocateUnitGapU_runBounded (k k' g : Nat) (L R' : List Symbol) (r : Symbol) {B : Nat}
    (hB : 4 * k + 2 * k' + 2 * g + 25 ≤ B) :
    RunBounded
      (seq counterDecrement
        (seq (seq walkRightToBlank walkRightToNonblank)
          (seq counterIncrement
            (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToBlank moveRightOnce))))))
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: (List.replicate g Symbol.blank ++
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ List.replicate (g + 2) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ B := by
  have h_zero : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  have h_pre : ∀ x ∈ List.replicate k Symbol.zero, x ≠ Symbol.blank :=
    fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  -- canonical left fragment shared by stages 2-3.
  have hcanon : Symbol.blank :: (List.replicate (g + 1) Symbol.blank ++
        (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L))
      = List.replicate (g + 2) Symbol.blank ++
        (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L) := by
    simp [List.replicate_succ]
  -- Stage 1: counterDecrement (consume one unit from A, widening the gap to g+2).
  have h1 := counterDecrement_runBounded k L
      (List.replicate g Symbol.blank ++ Symbol.zero ::
        (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))
      (B := 2 * k + 6) (Nat.le_refl _)
  -- Stage 2: navAtoBGap (cross the (g+2)-blank gap to dest slot B).
  have h2 : RunBounded (seq walkRightToBlank walkRightToNonblank)
      ⟨Symbol.blank :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank ::
          (List.replicate g Symbol.blank ++
            Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨List.replicate (g + 2) Symbol.blank ++ (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L),
        Symbol.zero, List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'⟩
      (k + (g + 1) + 4) := by
    have h := navAtoBGap_runBounded (List.replicate k Symbol.zero) (Symbol.blank :: L)
      (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R') (g + 1) Symbol.zero Symbol.zero
      h_zero h_pre h_zero (B := k + (g + 1) + 4) (by simp [List.length_replicate])
    rw [List.reverse_replicate,
        show List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L
            = List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L
          from by rw [List.replicate_succ']; simp [List.append_assoc],
        show List.replicate (g + 1) Symbol.blank ++ [Symbol.zero] ++
              (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R')
            = Symbol.blank :: (List.replicate g Symbol.blank ++
              Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))
          from by rw [List.replicate_succ]; simp [List.append_assoc]] at h
    exact h
  -- Stage 3: counterIncrement (deposit the unit in dest slot B).
  have h3 := counterIncrement_runBounded k'
      (List.replicate (g + 1) Symbol.blank ++ (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L))
      R' r (B := 2 * k' + 7) (Nat.le_refl _)
  rw [hcanon] at h3
  -- Stage 4: navBtoAGapWalk (return the head to source slot A across the wide gap, g-uniform).
  have h4 := navBtoAGapWalk_runBounded k (g + 1) L
      (List.replicate (k' + 1) Symbol.zero ++ r :: R') Symbol.zero
      (B := k + (g + 1) + 6) (Nat.le_refl _)
  -- Compose the four stages.
  have h34 := seq_runBounded_compose counterIncrement
    (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToBlank moveRightOnce)))
    _ _ _ (2 * k' + 7) (k + (g + 1) + 6) h3 h4
  have h234 := seq_runBounded_compose (seq walkRightToBlank walkRightToNonblank)
    (seq counterIncrement
      (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToBlank moveRightOnce))))
    _ _ _ (k + (g + 1) + 4) ((2 * k' + 7) + (k + (g + 1) + 6)) h2 h34
  have h1234 := seq_runBounded_compose counterDecrement
    (seq (seq walkRightToBlank walkRightToNonblank)
      (seq counterIncrement
        (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToBlank moveRightOnce)))))
    _ _ _ (2 * k + 6) ((k + (g + 1) + 4) + ((2 * k' + 7) + (k + (g + 1) + 6))) h1 h234
  exact runBounded_mono (by omega) h1234


/-- **`relocateUnitGapMark` — one gap-tolerant shuttle step, g-UNIFORM body,
    MARK-anchored (fix (B), `13_remote_read_design.md §10i-ter`).** Identical to
    `relocateUnitGapU_runBounded` except source slot A is bounded on the LEFT by a
    permanent `Symbol.mark` (the drain-survivable sentinel) instead of a `blank`:
    the consume half uses `counterDecrementMark` (re-homes to the mark) and the
    return-nav uses `navBtoAGapMark` (anchors on the mark). The whole MACHINE
    `seq counterDecrementMark (seq (seq walkRightToBlank walkRightToNonblank)
       (seq counterIncrement (seq moveLeftOnce
         (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))))`
    is independent of the gap width `g` AND self-terminating: when A drains (`k+1 → 0`
    units), the head re-homes onto the mark's right neighbour — the gap `blank` — so a
    `loop_with_exit … Symbol.blank` exits cleanly. Step bound `4k + 2k' + 2g + 25`. -/
theorem relocateUnitGapMark_runBounded (k k' g : Nat) (L R' : List Symbol) (r : Symbol) {B : Nat}
    (hB : 4 * k + 2 * k' + 2 * g + 25 ≤ B) :
    RunBounded
      (seq counterDecrementMark
        (seq (seq walkRightToBlank walkRightToNonblank)
          (seq counterIncrement
            (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce))))))
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: (List.replicate g Symbol.blank ++
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ List.replicate (g + 2) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ B := by
  have h_zero : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  have h_pre : ∀ x ∈ List.replicate k Symbol.zero, x ≠ Symbol.blank :=
    fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  -- canonical left fragment shared by stages 2-3.
  have hcanon : Symbol.blank :: (List.replicate (g + 1) Symbol.blank ++
        (List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L))
      = List.replicate (g + 2) Symbol.blank ++
        (List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L) := by
    simp [List.replicate_succ]
  -- Stage 1: counterDecrementMark (consume one unit from A, widening the gap to g+2).
  have h1 := counterDecrementMark_runBounded k L
      (List.replicate g Symbol.blank ++ Symbol.zero ::
        (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))
      (B := 2 * k + 6) (Nat.le_refl _)
  -- Stage 2: navAtoBGap (cross the (g+2)-blank gap to dest slot B).
  have h2 : RunBounded (seq walkRightToBlank walkRightToNonblank)
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank ::
          (List.replicate g Symbol.blank ++
            Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨List.replicate (g + 2) Symbol.blank ++ (List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L),
        Symbol.zero, List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'⟩
      (k + (g + 1) + 4) := by
    have h := navAtoBGap_runBounded (List.replicate k Symbol.zero) (Symbol.mark :: L)
      (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R') (g + 1) Symbol.zero Symbol.zero
      h_zero h_pre h_zero (B := k + (g + 1) + 4) (by simp [List.length_replicate])
    rw [List.reverse_replicate,
        show List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.mark :: L
            = List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L
          from by rw [List.replicate_succ']; simp [List.append_assoc],
        show List.replicate (g + 1) Symbol.blank ++ [Symbol.zero] ++
              (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R')
            = Symbol.blank :: (List.replicate g Symbol.blank ++
              Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))
          from by rw [List.replicate_succ]; simp [List.append_assoc]] at h
    exact h
  -- Stage 3: counterIncrement (deposit the unit in dest slot B).
  have h3 := counterIncrement_runBounded k'
      (List.replicate (g + 1) Symbol.blank ++ (List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L))
      R' r (B := 2 * k' + 7) (Nat.le_refl _)
  rw [hcanon] at h3
  -- Stage 4: navBtoAGapMark (return the head to source slot A across the wide gap, mark-anchored).
  have h4 := navBtoAGapMark_runBounded k (g + 1) L
      (List.replicate (k' + 1) Symbol.zero ++ r :: R') Symbol.zero
      (B := k + (g + 1) + 6) (Nat.le_refl _)
  -- Compose the four stages.
  have h34 := seq_runBounded_compose counterIncrement
    (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))
    _ _ _ (2 * k' + 7) (k + (g + 1) + 6) h3 h4
  have h234 := seq_runBounded_compose (seq walkRightToBlank walkRightToNonblank)
    (seq counterIncrement
      (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce))))
    _ _ _ (k + (g + 1) + 4) ((2 * k' + 7) + (k + (g + 1) + 6)) h2 h34
  have h1234 := seq_runBounded_compose counterDecrementMark
    (seq (seq walkRightToBlank walkRightToNonblank)
      (seq counterIncrement
        (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))))
    _ _ _ (2 * k + 6) ((k + (g + 1) + 4) + ((2 * k' + 7) + (k + (g + 1) + 6))) h1 h234
  exact runBounded_mono (by omega) h1234


/-- **`relocateUnitGapMark_lone` — the FINAL-iteration shuttle step
    (`13_remote_read_design.md §10i-quater`).** The same fixed mark-anchored
    g-uniform body MACHINE as `relocateUnitGapMark_runBounded`, but run on the
    LONE input — source slot A holds exactly ONE unit (the head `zero`, no
    `replicate (k+1)` run behind it), bounded on the left by the permanent
    `Symbol.mark`. Relocating that last unit DRAINS A: the consume half
    (`counterDecrementMark` on the lone input, `…_lone`) erases the head `zero`
    to `blank`; `walkRightToBlank` then self-halts on that blank head;
    `walkRightToNonblank` crosses the gap to B; `counterIncrement` deposits;
    and the return-nav (`moveLeftOnce ; walkLeftToNonblank ; walkLeftToMark ;
    moveRightOnce`) re-homes onto the mark's right neighbour — which, A being
    drained, is the gap `blank`. Here `walkLeftToNonblank` lands directly on the
    `mark` (no zeros remain in A) and `walkLeftToMark` self-halts on it. Net:
    one unit relocated A→B, A empty, head = `blank` at `mark + 1`, gap widened.
    This is the iteration that fires the `loop_with_exit … Symbol.blank` exit.
    Step bound `2k' + 2g + 21 ≤ 2k' + 2g + 25` (matching the general body's
    constant at `k = 0`, so the loop can use one uniform bound formula). -/
theorem relocateUnitGapMark_lone_runBounded (k' g : Nat) (L R' : List Symbol) (r : Symbol) {B : Nat}
    (hB : 2 * k' + 2 * g + 25 ≤ B) :
    RunBounded
      (seq counterDecrementMark
        (seq (seq walkRightToBlank walkRightToNonblank)
          (seq counterIncrement
            (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce))))))
      ⟨Symbol.mark :: L, Symbol.zero,
        Symbol.blank :: (List.replicate g Symbol.blank ++
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨Symbol.mark :: L, Symbol.blank,
        List.replicate (g + 1) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ B := by
  -- Stage 1: counterDecrementMark on the lone input (erase the last unit to blank).
  have h1 := counterDecrementMark_runBounded_lone L
      (List.replicate g Symbol.blank ++
        Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))
      (B := 4) (by omega)
  -- Stage 2a: walkRightToBlank self-halts on the blank head (no move).
  have h2a : RunBounded walkRightToBlank
      ⟨Symbol.mark :: L, Symbol.blank, Symbol.blank :: (List.replicate g Symbol.blank ++
        Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨Symbol.mark :: L, Symbol.blank, Symbol.blank :: (List.replicate g Symbol.blank ++
        Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩ 1 :=
    runBounded_of_step walkRightToBlank _ _ 1
      (step_walkRightToBlank_blank _ rfl) (by omega)
  -- Stage 2b: walkRightToNonblank crosses the gap to B's leftmost zero.
  have h2b : RunBounded walkRightToNonblank
      ⟨Symbol.mark :: L, Symbol.blank, Symbol.blank :: (List.replicate g Symbol.blank ++
        Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨List.replicate (g + 2) Symbol.blank ++ Symbol.mark :: L, Symbol.zero,
        List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'⟩ (g + 3) := by
    have h := walkRightToNonblank_runBounded (Symbol.mark :: L)
      (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R') (g + 1) Symbol.zero (by decide)
      (B := g + 3) (by omega)
    rw [show List.replicate (g + 1) Symbol.blank ++ [Symbol.zero] ++
          (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R')
        = Symbol.blank :: (List.replicate g Symbol.blank ++
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))
      from by rw [List.replicate_succ]; simp [List.append_assoc]] at h
    exact h
  have h2 := seq_runBounded_compose walkRightToBlank walkRightToNonblank _ _ _ 1 (g + 3) h2a h2b
  -- Stage 3: counterIncrement deposits the unit in B.
  have h3 := counterIncrement_runBounded k'
      (List.replicate (g + 1) Symbol.blank ++ Symbol.mark :: L) R' r (B := 2 * k' + 7) (Nat.le_refl _)
  have hcanon : Symbol.blank :: (List.replicate (g + 1) Symbol.blank ++ Symbol.mark :: L)
      = List.replicate (g + 2) Symbol.blank ++ Symbol.mark :: L := by
    simp [List.replicate_succ]
  rw [hcanon] at h3
  -- Stage 4a: moveLeftOnce (step left off B's leftmost zero onto the rightmost gap blank).
  have h4a : RunBounded moveLeftOnce
      ⟨List.replicate (g + 2) Symbol.blank ++ Symbol.mark :: L, Symbol.zero,
        List.replicate (k' + 1) Symbol.zero ++ r :: R'⟩
      ⟨List.replicate (g + 1) Symbol.blank ++ Symbol.mark :: L, Symbol.blank,
        Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ 1 := by
    have h := moveLeftOnce_runBounded
      (⟨List.replicate (g + 2) Symbol.blank ++ Symbol.mark :: L, Symbol.zero,
        List.replicate (k' + 1) Symbol.zero ++ r :: R'⟩ : Tape) (B := 1) (by omega)
    have heq : (⟨List.replicate (g + 2) Symbol.blank ++ Symbol.mark :: L, Symbol.zero,
          List.replicate (k' + 1) Symbol.zero ++ r :: R'⟩ : Tape).moveLeft
        = ⟨List.replicate (g + 1) Symbol.blank ++ Symbol.mark :: L, Symbol.blank,
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ := by
      simp [Tape.moveLeft, List.replicate_succ]
    rw [heq] at h; exact h
  -- Stage 4b: walkLeftToNonblank crosses the gap blanks back onto the mark (A is drained).
  have h4b : RunBounded walkLeftToNonblank
      ⟨List.replicate (g + 1) Symbol.blank ++ Symbol.mark :: L, Symbol.blank,
        Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩
      ⟨L, Symbol.mark, List.replicate (g + 2) Symbol.blank ++
        Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ (g + 3) := by
    have h := walkLeftToNonblank_runBounded
      (Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')) (g + 1) Symbol.mark L
      (by decide) (B := g + 3) (by omega)
    rw [show List.replicate (g + 1) Symbol.blank ++ [Symbol.mark] ++ L
          = List.replicate (g + 1) Symbol.blank ++ Symbol.mark :: L
        from by simp] at h
    exact h
  -- Stage 4c: walkLeftToMark self-halts on the mark head (no move).
  have h4c : RunBounded walkLeftToMark
      ⟨L, Symbol.mark, List.replicate (g + 2) Symbol.blank ++
        Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩
      ⟨L, Symbol.mark, List.replicate (g + 2) Symbol.blank ++
        Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ 1 :=
    runBounded_of_step walkLeftToMark _ _ 1
      (step_walkLeftToMark_mark _ rfl) (by omega)
  -- Stage 4d: moveRightOnce re-homes onto the mark's right neighbour (the gap blank).
  have h4d : RunBounded moveRightOnce
      ⟨L, Symbol.mark, List.replicate (g + 2) Symbol.blank ++
        Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩
      ⟨Symbol.mark :: L, Symbol.blank, List.replicate (g + 1) Symbol.blank ++
        Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ 1 := by
    have h := moveRightOnce_runBounded
      (⟨L, Symbol.mark, List.replicate (g + 2) Symbol.blank ++
        Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ : Tape) (B := 1) (by omega)
    have heq : (⟨L, Symbol.mark, List.replicate (g + 2) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ : Tape).moveRight
        = ⟨Symbol.mark :: L, Symbol.blank, List.replicate (g + 1) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ := by
      simp [Tape.moveRight, List.replicate_succ]
    rw [heq] at h; exact h
  -- Compose stage 4.
  have h4cd := seq_runBounded_compose walkLeftToMark moveRightOnce _ _ _ 1 1 h4c h4d
  have h4bcd := seq_runBounded_compose walkLeftToNonblank (seq walkLeftToMark moveRightOnce)
    _ _ _ (g + 3) (1 + 1) h4b h4cd
  have h4 := seq_runBounded_compose moveLeftOnce
    (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce))
    _ _ _ 1 ((g + 3) + (1 + 1)) h4a h4bcd
  -- Compose the four stages.
  have h34 := seq_runBounded_compose counterIncrement
    (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))
    _ _ _ (2 * k' + 7) (1 + ((g + 3) + (1 + 1))) h3 h4
  have h234 := seq_runBounded_compose (seq walkRightToBlank walkRightToNonblank)
    (seq counterIncrement
      (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce))))
    _ _ _ (1 + (g + 3)) ((2 * k' + 7) + (1 + ((g + 3) + (1 + 1)))) h2 h34
  have h1234 := seq_runBounded_compose counterDecrementMark
    (seq (seq walkRightToBlank walkRightToNonblank)
      (seq counterIncrement
        (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))))
    _ _ _ 4 ((1 + (g + 3)) + ((2 * k' + 7) + (1 + ((g + 3) + (1 + 1))))) h1 h234
  exact runBounded_mono (by omega) h1234


-- ============================================================================
-- The relocation-shuttle loop GATE (`13_remote_read_design.md §10i-quinquies`).
--
-- ⚠ BUG FIX. `loop_with_exit relocateUnitGapMark Symbol.blank` is BROKEN: the body's
-- start state IS `counterDecrementMark`'s state 0 — the rightward-WALK state — which
-- recurs at every step of the initial sweep and is STILL state 0 when the head reaches
-- the gap `blank`. At that mid-run configuration `state = body.start ∧ read = blank`, so
-- the loop's exit clause fires PREMATURELY in iteration 1, halt-accepting before any unit
-- is relocated. (Disproved by concrete evaluation: on a 2-unit input the bare loop exits
-- at step 3 with the tape unchanged but for the head having slid right.) The earlier
-- §10i-quater "resolution" conflated *iteration start* with *body.start state*.
--
-- FIX: prepend a one-step pass-through gate `acceptStay`, so the body's start state is
-- entered ONLY at the top of each iteration (head on the mark's right neighbour) — never
-- mid-walk. The exit clause then fires exactly when, at an iteration top, the head reads
-- `blank` (= A fully drained). Verified by evaluation: the GATED loop runs all iterations
-- and exits only when A is empty. `seqGate_noexit` below is the proof-level confirmation.
-- ============================================================================

/-- **`acceptStay` — a one-step pass-through gate.** On any symbol it halt-accepts
    immediately, writing the read symbol back and not moving (tape unchanged). Its
    sole purpose is to be the START of a `loop_with_exit` body so that the body's
    start state is reached ONLY at an iteration boundary, never during a mid-body
    rightward walk (see the bug-fix note above). -/
def acceptStay : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => { nextState := MachineState.halted HaltState.accept
                             write := r
                             move := Direction.stay }

/-- One step of `acceptStay` halt-accepts, leaving the tape untouched. -/
theorem step_acceptStay (t : Tape) :
    step acceptStay ⟨MachineState.running acceptStay.start, t⟩
      = ⟨MachineState.halted HaltState.accept, t⟩ := by
  unfold step
  simp only
  show (let tr := acceptStay.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) =
        { state := MachineState.halted HaltState.accept, tape := t }
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write t.read) Direction.stay } : Config 1) = _
  show ({ state := MachineState.halted HaltState.accept
          tape := t.write t.read } : Config 1) = _
  rw [Tape.write_read t]

/-- `acceptStay` as a one-step `RunBounded` leaf (identity on the tape). -/
theorem acceptStay_runBounded (t : Tape) {B : Nat} (hB : 1 ≤ B) :
    RunBounded acceptStay t t B :=
  runBounded_of_step acceptStay t t B (step_acceptStay t) hB

/-- `acceptStay` is accepting at step 1 — the hypothesis
    `seq_state_ne_start_after_one` needs for the gated body's no-exit clause. -/
theorem acceptStay_acceptsAt_one (t : Tape) :
    (steps acceptStay ⟨MachineState.running acceptStay.start, t⟩ 1).state
      = MachineState.halted HaltState.accept := by
  simp only [steps_succ, steps_zero]
  rw [step_acceptStay t]

/-- **The gate kills the premature-exit bug.** For a gated body `seq acceptStay M` run
    on a tape whose head ≠ `exit_sym`, the `loop_with_exit` exit clause
    (`state = body.start ∧ read = exit_sym`) never fires at ANY step: at step 0 the head
    reads ≠ `exit_sym`; at every positive step the machine is past its start state
    (`acceptStay` accepts in one step, so `seq_state_ne_start_after_one` applies). This is
    the per-iteration `LoopContinue` no-exit ingredient for the corrected shuttle loop. -/
theorem seqGate_noexit {m : Nat} (M : TM m) (exit_sym : Symbol) (t : Tape)
    (h0 : t.read ≠ exit_sym) (i : Nat) :
    ¬ ((steps (seq acceptStay M)
          ⟨MachineState.running (seq acceptStay M).start, t⟩ i).state
        = MachineState.running (seq acceptStay M).start ∧
      (steps (seq acceptStay M)
          ⟨MachineState.running (seq acceptStay M).start, t⟩ i).tape.read = exit_sym) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h0 hread
  | succ k =>
      exact seq_state_ne_start_after_one acceptStay M t (acceptStay_acceptsAt_one t) k hstate

/-- **`relocateUnitGapMarkG` — the GATED shuttle body** (the actual
    `loop_with_exit` body). Prepends `acceptStay` to `relocateUnitGapMark`; same I/O
    as `relocateUnitGapMark_runBounded`, step bound `+1` (the gate consumes one step).
    The gate makes the body's start state un-reachable mid-run (`seqGate_noexit`), so
    `loop_with_exit (seq acceptStay …) Symbol.blank` exits only at an iteration top. -/
theorem relocateUnitGapMarkG_runBounded (k k' g : Nat) (L R' : List Symbol) (r : Symbol) {B : Nat}
    (hB : 4 * k + 2 * k' + 2 * g + 26 ≤ B) :
    RunBounded
      (seq acceptStay
        (seq counterDecrementMark
          (seq (seq walkRightToBlank walkRightToNonblank)
            (seq counterIncrement
              (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))))))
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: (List.replicate g Symbol.blank ++
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ List.replicate (g + 2) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ B := by
  have h1 := acceptStay_runBounded
    (⟨Symbol.mark :: L, Symbol.zero,
      List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: (List.replicate g Symbol.blank ++
        Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩ : Tape)
    (B := 1) (Nat.le_refl _)
  have h2 := relocateUnitGapMark_runBounded k k' g L R' r
    (B := 4 * k + 2 * k' + 2 * g + 25) (Nat.le_refl _)
  exact runBounded_mono (by omega)
    (seq_runBounded_compose acceptStay _ _ _ _ 1 (4 * k + 2 * k' + 2 * g + 25) h1 h2)

/-- **`relocateUnitGapMarkG` on the LONE (final) iteration** — gated mirror of
    `relocateUnitGapMark_lone_runBounded`. Same I/O, step bound `+1`. The unit's
    relocation DRAINS A: the post-iteration head re-homes onto the gap `blank`, which
    fires the loop's `Symbol.blank` exit on the next iteration top. -/
theorem relocateUnitGapMarkG_lone_runBounded (k' g : Nat) (L R' : List Symbol) (r : Symbol) {B : Nat}
    (hB : 2 * k' + 2 * g + 26 ≤ B) :
    RunBounded
      (seq acceptStay
        (seq counterDecrementMark
          (seq (seq walkRightToBlank walkRightToNonblank)
            (seq counterIncrement
              (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))))))
      ⟨Symbol.mark :: L, Symbol.zero,
        Symbol.blank :: (List.replicate g Symbol.blank ++
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨Symbol.mark :: L, Symbol.blank,
        List.replicate (g + 1) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ B := by
  have h1 := acceptStay_runBounded
    (⟨Symbol.mark :: L, Symbol.zero,
      Symbol.blank :: (List.replicate g Symbol.blank ++
        Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩ : Tape)
    (B := 1) (Nat.le_refl _)
  have h2 := relocateUnitGapMark_lone_runBounded k' g L R' r
    (B := 2 * k' + 2 * g + 25) (Nat.le_refl _)
  exact runBounded_mono (by omega)
    (seq_runBounded_compose acceptStay _ _ _ _ 1 (2 * k' + 2 * g + 25) h1 h2)


/-- **`LoopContinue` from a gated `RunBounded`.** Any gate-prefixed body
    `seq acceptStay M` that `RunBounded`s from `t` to `t'` within `B`, on a tape whose
    head ≠ `exit_sym`, yields a per-iteration `LoopContinue`: the `RunBounded` supplies
    the accepting run + running-throughout (its first three components ARE `RunBounded`),
    and `seqGate_noexit` supplies the no-exit clause (the gate makes `body.start`
    unreachable mid-run). The reusable bridge from the gated shuttle body lemmas
    (`relocateUnitGapMarkG_runBounded` / `…_lone_runBounded`) to
    `loop_with_exit_runBounded`'s per-iteration `h_iter`. -/
theorem LoopContinue_seqGate {m : Nat} (M : TM m) (exit_sym : Symbol) (t t' : Tape) (B : Nat)
    (hrun : RunBounded (seq acceptStay M) t t' B)
    (h0 : t.read ≠ exit_sym) :
    LoopContinue (seq acceptStay M) exit_sym B t t' := by
  obtain ⟨N, hN, hcfg, hrunning⟩ := hrun
  exact ⟨N, hN, hcfg, hrunning, fun i _ => seqGate_noexit M exit_sym t h0 i⟩

/-- **Per-iteration `LoopContinue` for a NON-final shuttle iteration** (A ≥ 2).
    Combines `relocateUnitGapMarkG_runBounded` with `LoopContinue_seqGate`: the
    iteration tape's head is `zero` (≠ the exit symbol `blank`), so the gated body
    halt-accepts to the next canonical tape without firing the exit clause. The
    `h_iter` ingredient for `k < K` in `loop_with_exit_runBounded`. -/
theorem relocateUnitGapMarkG_LoopContinue (k k' g : Nat) (L R' : List Symbol) (r : Symbol)
    {B : Nat} (hB : 4 * k + 2 * k' + 2 * g + 26 ≤ B) :
    LoopContinue
      (seq acceptStay
        (seq counterDecrementMark
          (seq (seq walkRightToBlank walkRightToNonblank)
            (seq counterIncrement
              (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))))))
      Symbol.blank B
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: (List.replicate g Symbol.blank ++
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨Symbol.mark :: L, Symbol.zero,
        List.replicate k Symbol.zero ++ List.replicate (g + 2) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ :=
  LoopContinue_seqGate _ Symbol.blank _ _ B
    (relocateUnitGapMarkG_runBounded k k' g L R' r hB)
    (by simp [Tape.read])

/-- **Per-iteration `LoopContinue` for the FINAL (lone) shuttle iteration** (A = 1).
    Same as above but via `relocateUnitGapMarkG_lone_runBounded`. The output head is
    `blank` (A drained), so the NEXT iteration top fires the loop's exit clause — this
    is the `k = K - 1` ingredient for `loop_with_exit_runBounded`. -/
theorem relocateUnitGapMarkG_lone_LoopContinue (k' g : Nat) (L R' : List Symbol) (r : Symbol)
    {B : Nat} (hB : 2 * k' + 2 * g + 26 ≤ B) :
    LoopContinue
      (seq acceptStay
        (seq counterDecrementMark
          (seq (seq walkRightToBlank walkRightToNonblank)
            (seq counterIncrement
              (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce)))))))
      Symbol.blank B
      ⟨Symbol.mark :: L, Symbol.zero,
        Symbol.blank :: (List.replicate g Symbol.blank ++
          Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: r :: R'))⟩
      ⟨Symbol.mark :: L, Symbol.blank,
        List.replicate (g + 1) Symbol.blank ++
          Symbol.zero :: (List.replicate (k' + 1) Symbol.zero ++ r :: R')⟩ :=
  LoopContinue_seqGate _ Symbol.blank _ _ B
    (relocateUnitGapMarkG_lone_runBounded k' g L R' r hB)
    (by simp [Tape.read])

-- ============================================================================
-- The shuttle loop: assembling `relocateUnitGapMarkG{,_lone}_LoopContinue`
-- into `loop_with_exit (shuttleBody) Symbol.blank`.
--
-- The inter-iteration tape family is parametrized ADDITIVELY (banner
-- 2026-06-27) to dodge Nat-subtraction friction: a "running" row carries an
-- A-tail count, gap count, B-tail count, and trailing-blank count; one shuttle
-- iteration sends `(a+1, g, b, s+2) ↦ (a, g+1, b+1, s+1)` (non-final) and the
-- final unit `(0, g, b, s+2) ↦ exit (g+1, b+1, s+1)`. Both are the existing
-- `*_LoopContinue` lemmas re-stated in this normal form, with `r := blank` and
-- `R' := replicate s blank ++ junk` (the absorbed separator blank reappears as
-- the leading trailing blank — the chaining insight from the corrected banner).
-- ============================================================================

/-- The gated shuttle body — the `loop_with_exit` body machine. -/
def shuttleBody :=
  seq acceptStay
    (seq counterDecrementMark
      (seq (seq walkRightToBlank walkRightToNonblank)
        (seq counterIncrement
          (seq moveLeftOnce (seq walkLeftToNonblank (seq walkLeftToMark moveRightOnce))))))

/-- A "running" shuttle row: head `zero`, A-tail of `a` zeros, a gap of `g+1`
    blanks, a B-region of `b+1` zeros, then `t` trailing blanks before `junk`. -/
def shuttleRunTape (L junk : List Symbol) (a g b t : Nat) : Tape :=
  ⟨Symbol.mark :: L, Symbol.zero,
    List.replicate a Symbol.zero ++ Symbol.blank :: (List.replicate g Symbol.blank ++
      Symbol.zero :: (List.replicate b Symbol.zero ++ List.replicate t Symbol.blank ++ junk))⟩

/-- The shuttle exit row (A drained): head `blank`, a gap of `g` blanks, a
    B-region of `b+1` zeros, then `t` trailing blanks before `junk`. -/
def shuttleExitTape (L junk : List Symbol) (g b t : Nat) : Tape :=
  ⟨Symbol.mark :: L, Symbol.blank,
    List.replicate g Symbol.blank ++
      Symbol.zero :: (List.replicate b Symbol.zero ++ List.replicate t Symbol.blank ++ junk)⟩

/-- **Non-final shuttle iteration in additive normal form.**
    `relocateUnitGapMarkG_LoopContinue` re-stated over `shuttleRunTape`: one unit
    moves from A to B, the gap and trailing counts shift by one. -/
theorem shuttleRun_LoopContinue (a g b s : Nat) (L junk : List Symbol) {B : Nat}
    (hB : 4 * a + 2 * b + 2 * g + 26 ≤ B) :
    LoopContinue shuttleBody Symbol.blank B
      (shuttleRunTape L junk (a + 1) g b (s + 2))
      (shuttleRunTape L junk a (g + 1) (b + 1) (s + 1)) := by
  have h := relocateUnitGapMarkG_LoopContinue a b g L
    (List.replicate s Symbol.blank ++ junk) Symbol.blank hB
  simp only [shuttleBody, shuttleRunTape, List.replicate_succ, List.cons_append,
    List.append_assoc] at h ⊢
  exact h

/-- **Final (lone) shuttle iteration in additive normal form.**
    `relocateUnitGapMarkG_lone_LoopContinue` re-stated: the last A unit moves and
    the head re-homes onto `blank` (the exit row). -/
theorem shuttleLone_LoopContinue (g b s : Nat) (L junk : List Symbol) {B : Nat}
    (hB : 2 * b + 2 * g + 26 ≤ B) :
    LoopContinue shuttleBody Symbol.blank B
      (shuttleRunTape L junk 0 g b (s + 2))
      (shuttleExitTape L junk (g + 1) (b + 1) (s + 1)) := by
  have h := relocateUnitGapMarkG_lone_LoopContinue b g L
    (List.replicate s Symbol.blank ++ junk) Symbol.blank hB
  simp only [shuttleBody, shuttleRunTape, shuttleExitTape, List.replicate_zero,
    List.nil_append, List.replicate_succ, List.cons_append, List.append_assoc] at h ⊢
  exact h

/-- The inter-iteration tape family for the `K`-iteration shuttle loop. Rows
    `0 ≤ j < K` are running rows (A-tail `K-1-j`, gap `G0+j+1`, B `B0+j+1`,
    trailing `W-j`); row `K` is the exit row (A drained). -/
def shuttleT (L junk : List Symbol) (K G0 B0 W : Nat) (j : Nat) : Tape :=
  if j < K then shuttleRunTape L junk (K - 1 - j) (G0 + j) (B0 + j) (W - j)
  else shuttleExitTape L junk (G0 + K) (B0 + K) (W - K)

/-- **The shuttle loop, bounded.** `loop_with_exit shuttleBody Symbol.blank` runs
    from the entry row `shuttleT … 0` (A-region of `K` units) to the exit row
    `shuttleT … K` (A drained, B grown by `K`) within `K · B + 1` steps. Each of
    the `K` iterations is a `shuttleRun_LoopContinue` (non-final) or
    `shuttleLone_LoopContinue` (final); the exit row reads `blank`, firing the
    exit clause. Requires `K ≥ 1` and enough trailing blanks (`W ≥ K + 1`). -/
theorem shuttleLoop_runBounded (L junk : List Symbol) (K G0 B0 W : Nat)
    (hK : 1 ≤ K) (hW : K + 1 ≤ W) {B : Nat}
    (hB : 4 * K + 2 * (B0 + K) + 2 * (G0 + K) + 26 ≤ B) :
    RunBounded (loop_with_exit shuttleBody Symbol.blank)
      (shuttleT L junk K G0 B0 W 0) (shuttleT L junk K G0 B0 W K) (K * B + 1) := by
  apply loop_with_exit_runBounded shuttleBody Symbol.blank K B (shuttleT L junk K G0 B0 W)
  · intro k hk
    have hkK : k < K := hk
    have hgoal_k : shuttleT L junk K G0 B0 W k
        = shuttleRunTape L junk (K - 1 - k) (G0 + k) (B0 + k) (W - k) := by
      unfold shuttleT; rw [if_pos hkK]
    rcases Nat.lt_or_ge (k + 1) K with hk1 | hk1
    · -- non-final iteration
      have hgoal_k1 : shuttleT L junk K G0 B0 W (k + 1)
          = shuttleRunTape L junk (K - 1 - (k + 1)) (G0 + (k + 1)) (B0 + (k + 1)) (W - (k + 1)) := by
        unfold shuttleT; rw [if_pos hk1]
      rw [hgoal_k, hgoal_k1,
        show K - 1 - k = (K - 2 - k) + 1 from by omega,
        show W - k = (W - k - 2) + 2 from by omega,
        show K - 1 - (k + 1) = K - 2 - k from by omega,
        show G0 + (k + 1) = (G0 + k) + 1 from by omega,
        show B0 + (k + 1) = (B0 + k) + 1 from by omega,
        show W - (k + 1) = (W - k - 2) + 1 from by omega]
      exact shuttleRun_LoopContinue (K - 2 - k) (G0 + k) (B0 + k) (W - k - 2) L junk (by omega)
    · -- final (lone) iteration: k + 1 = K
      have hgoal_k1 : shuttleT L junk K G0 B0 W (k + 1)
          = shuttleExitTape L junk (G0 + K) (B0 + K) (W - K) := by
        unfold shuttleT; rw [if_neg (by omega : ¬ (k + 1) < K)]
      rw [hgoal_k, hgoal_k1,
        show K - 1 - k = 0 from by omega,
        show W - k = (W - K - 1) + 2 from by omega,
        show G0 + K = (G0 + k) + 1 from by omega,
        show B0 + K = (B0 + k) + 1 from by omega,
        show W - K = (W - K - 1) + 1 from by omega]
      exact shuttleLone_LoopContinue (G0 + k) (B0 + k) (W - K - 1) L junk (by omega)
  · show (shuttleT L junk K G0 B0 W K).read = Symbol.blank
    unfold shuttleT; rw [if_neg (by omega : ¬ K < K)]
    simp [shuttleExitTape, Tape.read]

/-- **Phase 3b1, bounded** (mirror of `phase3b1_run`): `seq phase3a (seq
    moveLeftOnce sweepGap)` — parity-sweep the gap to deposit the counter. -/
theorem phase3b1_runBounded (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) {B : Nat}
    (hB : (((rest.length + 5) + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1))
          + ((5 * rest.length + 15) + ((rest.length + 1) * (6 * rest.length + 21) + 1)))
        + (1 + (2 * rest.length + 3)) ≤ B) :
    RunBounded phase3b1 (initTape (b :: rest))
      ⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark,
        gapPat (((b :: rest).map bitToSymbol).reverse).length ++ [Symbol.mark]⟩ B := by
  obtain ⟨y, yt, hys⟩ : ∃ y yt, ((b :: rest).map bitToSymbol).reverse = y :: yt := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exfalso; have hl := congrArg List.length h
             simp [List.length_reverse, List.length_map] at hl
    | cons y yt => exact ⟨y, yt, rfl⟩
  have hlen : rest.length = yt.length := by
    have hl := congrArg List.length hys
    simp only [List.length_reverse, List.length_map, List.length_cons] at hl
    omega
  -- phase3a, output bridged to the moveLeftOnce input
  have ht_a := phase3a_runBounded b rest
    (B := (((rest.length + 5) + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1))
        + ((5 * rest.length + 15) + ((rest.length + 1) * (6 * rest.length + 21) + 1)))) (Nat.le_refl _)
  have htmid_a : (⟨List.replicate (2 * (((b :: rest).map bitToSymbol).reverse).length) Symbol.blank ++
        Symbol.mark :: (((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
      = ⟨List.replicate (2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ := by rw [hys]
  -- moveLeftOnce: peel a blank, land on the rightmost gap cell
  have hbridge : (⟨List.replicate (2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape).moveLeft
      = ⟨List.replicate (2 * yt.length + 1) Symbol.blank ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]),
          Symbol.blank, [Symbol.mark]⟩ := by
    rw [show (List.replicate (2 * (y :: yt).length) Symbol.blank)
          = Symbol.blank :: List.replicate (2 * yt.length + 1) Symbol.blank from by
        rw [show 2 * (y :: yt).length = (2 * yt.length + 1) + 1 from by
          simp only [List.length_cons]; omega]; rfl]
    simp [Tape.moveLeft]
  have hML : RunBounded moveLeftOnce
      ⟨List.replicate (2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩
      ⟨List.replicate (2 * yt.length + 1) Symbol.blank ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]),
        Symbol.blank, [Symbol.mark]⟩ 1 := by
    rw [show (⟨List.replicate (2 * yt.length + 1) Symbol.blank ++
            Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.blank, [Symbol.mark]⟩ : Tape)
          = (⟨List.replicate (2 * (y :: yt).length) Symbol.blank ++
            Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape).moveLeft
        from hbridge.symm]
    exact moveLeftOnce_runBounded _ (Nat.le_refl 1)
  have hSG := sweepGap_runBounded yt.length ((y :: yt) ++ [Symbol.mark]) [Symbol.mark]
    (B := 2 * yt.length + 3) (Nat.le_refl _)
  have hInner := seq_runBounded_compose moveLeftOnce sweepGap _ _ _ _ _ hML hSG
  have hOuter := seq_runBounded_compose phase3a (seq moveLeftOnce sweepGap)
    (initTape (b :: rest)) _ _ _ _ (htmid_a ▸ ht_a) hInner
  have htfin : (⟨(y :: yt) ++ [Symbol.mark], Symbol.mark,
        gapPat (yt.length + 1) ++ [Symbol.mark]⟩ : Tape)
      = ⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark,
        gapPat (((b :: rest).map bitToSymbol).reverse).length ++ [Symbol.mark]⟩ := by
    rw [hys]; simp only [List.length_cons]
  refine runBounded_mono ?_ (htfin ▸ hOuter)
  rw [← hlen]; omega

-- ============================================================================
-- Final assembly: counterPrependerCore_steps_le — width helpers
-- ============================================================================

/-- `gapPat n` has length `2n` (each unit contributes `[blank, one]`). -/
theorem gapPat_length (n : Nat) : (gapPat n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [gapPat, List.length_append, List.length_cons, List.length_nil, ih]; omega

/-- Triangular number is bounded by the square. -/
theorem triNat_le_sq (n : Nat) : triNat n ≤ n * n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      have hexp : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.succ_mul, Nat.mul_succ]; omega
      rw [triNat]; omega

/-- `cpcGaps m c` has `m + c` gaps. -/
theorem cpcGaps_length (m c : Nat) : (cpcGaps m c).length = m + c := by
  simp [cpcGaps, List.length_append, List.length_replicate]

/-- The counter body of `cpcGaps m c` has length `2m + c`. -/
theorem counterTail_cpcGaps_length (m c : Nat) :
    (counterTail (cpcGaps m c) []).length = 2 * m + c := by
  rw [counterTail_cpcGaps]; simp only [List.length_append, List.length_replicate, gapPat_length]

/-- `2 · triNat n = n · (n+1)` (exact, for tight degree-4 domination). -/
theorem two_mul_triNat (n : Nat) : 2 * triNat n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) + (k + 1) := by
        rw [Nat.mul_succ, Nat.succ_mul]
      rw [triNat, Nat.mul_add, ih, h]; omega

/-- Linear-times-linear monomial bound: `x·k ≤ A·P² + B·P` when `x ≤ P`, `k ≤ A·P+B`. -/
theorem mul_le_AP_B (x P k A B : Nat) (hx : x ≤ P) (hk : k ≤ A * P + B) :
    x * k ≤ A * (P * P) + B * P := by
  have h1 : x * k ≤ P * (A * P + B) := Nat.mul_le_mul hx hk
  have e : P * (A * P + B) = A * (P * P) + B * P := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [e] at h1; exact h1

/-- The `outerLoop` (degree-4) term bound: `a·(a·Q + w + 21 + 1) + 1 ≤ P⁴+8P³+45P²+22P+1`
    (chained-addition form matching the OL term in `counterPrependerCore_steps_le`'s bound). -/
theorem nested_prod_le (a P Q w : Nat) (ha : a ≤ P)
    (hQ : Q ≤ P * P + 8 * P + 23) (hw : w ≤ 22 * P) :
    a * (a * Q + w + 21 + 1) + 1
      ≤ P*P*P*P + 8*(P*P*P) + 45*(P*P) + 22*P + 1 := by
  have h1 : a * Q ≤ P * (P * P + 8 * P + 23) := Nat.mul_le_mul ha hQ
  have e1 : P * (P * P + 8 * P + 23) = P*P*P + 8*(P*P) + 23*P := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [e1] at h1
  have h2 : a * Q + w + 21 + 1 ≤ P*P*P + 8*(P*P) + 45*P + 22 := by omega
  have h3 : a * (a * Q + w + 21 + 1) ≤ P * (P*P*P + 8*(P*P) + 45*P + 22) := Nat.mul_le_mul ha h2
  have e2 : P * (P*P*P + 8*(P*P) + 45*P + 22) = P*P*P*P + 8*(P*P*P) + 45*(P*P) + 22*P := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [e2] at h3
  omega

/-- **Degree-4 domination** of the `counterPrependerCore` step bound: the tight per-stage
    sum (= `counterPrependerCore_steps_le`'s `hB` LHS) is `≤ 5·(c+|x|)⁴`. Needs `c ≥ 1`.
    Proof: a leading-preserving monomial bound `≤ G(t)` with `G(t) ≤ 5t⁴` for `t ≥ 4`,
    leaving a single base case `c=1, n=0`. -/
theorem cpcStepBound_le (c n : Nat) (hc : 1 ≤ c) :
    (n + 5)
      + ((n + 1) * (6 * (n + 1) + 13) + 1)
      + (5 * n + 15)
      + ((n + 1) * (6 * n + 21) + 1)
      + (1 + (2 * n + 3))
      + (2 * (n + 1) + c + 3)
      + ((1 + (2 * n + c)) + 4)
      + 2
      + ((n + c + 1)
          * ((n + c + 1)
              * (3 * (2 * n + c) + 2 * (n + 1) + 2 * triNat (n + c + 1) + 23)
            + 11 * (2 * n + c) + 21 + 1) + 1)
      + (c + 3 * (n + 1) + 3 * (4 * n + 3 * c + 2) + triNat (n + c + 1) + 23)
    ≤ 5 * ((c + n + 2) * (c + n + 2) * (c + n + 2) * (c + n + 2)) := by
  rcases Nat.lt_or_ge (c + n) 4 with hsmall | hlarge
  · -- base case: c + n ≤ 3, c ≥ 1
    rcases c with _ | _ | _ | _ | c <;> rcases n with _ | _ | _ | _ | n <;>
      first | omega | decide
  · -- large case: c + n ≥ 4, so t := c+n+2 ≥ 6
    have htri : 2 * triNat (n + c + 1) ≤ (c + n + 2) * (c + n + 2) := by
      rw [two_mul_triNat]; exact Nat.mul_le_mul (by omega) (by omega)
    have hOL := nested_prod_le (n + c + 1) (c + n + 2)
      (3 * (2 * n + c) + 2 * (n + 1) + 2 * triNat (n + c + 1) + 23)
      (11 * (2 * n + c))
      (by omega) (by omega) (by omega)
    have hP1 := mul_le_AP_B (n + 1) (c + n + 2) (6 * (n + 1) + 13) 6 13 (by omega) (by omega)
    have hP2 := mul_le_AP_B (n + 1) (c + n + 2) (6 * n + 21) 6 21 (by omega) (by omega)
    have hT : triNat (n + c + 1) ≤ (c + n + 2) * (c + n + 2) :=
      Nat.le_trans (triNat_le_sq (n + c + 1)) (Nat.mul_le_mul (by omega) (by omega))
    generalize hP : c + n + 2 = P at *
    have e6 : 6 ≤ P := by omega
    have p3 : 6 * P ≤ P * P := Nat.mul_le_mul e6 (Nat.le_refl P)
    have p2 : 6 * (P * P) ≤ P * P * P := by
      have h := Nat.mul_le_mul e6 (Nat.le_refl (P * P)); simpa [Nat.mul_assoc] using h
    have p1 : 6 * (P * P * P) ≤ P * P * P * P := by
      have h := Nat.mul_le_mul e6 (Nat.le_refl (P * P * P)); simpa [Nat.mul_assoc] using h
    omega

/-- **Degree-4 domination for `c = 0`** — the c=0 per-stage sum (= `counterPrependerCore
    _steps_le_zero`'s `hB` LHS) is `≤ 5·(n+3)⁴`. Mirror of `cpcStepBound_le` with
    `P = n+3` (the looser `+3` shift gives the room the `+c` shift gave for c≥1). -/
theorem cpcStepBound_le_zero (n : Nat) :
    (n + 5)
      + ((n + 1) * (6 * (n + 1) + 13) + 1)
      + (5 * n + 15)
      + ((n + 1) * (6 * n + 21) + 1)
      + (1 + (2 * n + 3))
      + (2 * (n + 1) + 0 + 3)
      + ((1 + (2 * n + 0)) + 4)
      + 2
      + ((n + 0 + 1)
          * ((n + 0 + 1)
              * (3 * (2 * n + 0) + 2 * (n + 1) + 2 * triNat (n + 0 + 1) + 23)
            + 11 * (2 * n + 0) + 21 + 1) + 1)
      + (0 + 3 * (n + 1) + 3 * (4 * n + 3 * 0 + 2) + triNat (n + 0 + 1) + 23)
    ≤ 5 * ((n + 3) * (n + 3) * (n + 3) * (n + 3)) := by
  rcases Nat.lt_or_ge n 4 with hsmall | hlarge
  · rcases n with _ | _ | _ | _ | n <;> first | omega | decide
  · have htri : 2 * triNat (n + 0 + 1) ≤ (n + 3) * (n + 3) := by
      rw [two_mul_triNat]; exact Nat.mul_le_mul (by omega) (by omega)
    have hOL := nested_prod_le (n + 0 + 1) (n + 3)
      (3 * (2 * n + 0) + 2 * (n + 1) + 2 * triNat (n + 0 + 1) + 23)
      (11 * (2 * n + 0))
      (by omega) (by omega) (by omega)
    have hP1 := mul_le_AP_B (n + 1) (n + 3) (6 * (n + 1) + 13) 6 13 (by omega) (by omega)
    have hP2 := mul_le_AP_B (n + 1) (n + 3) (6 * n + 21) 6 21 (by omega) (by omega)
    have hT : triNat (n + 0 + 1) ≤ (n + 3) * (n + 3) :=
      Nat.le_trans (triNat_le_sq (n + 0 + 1)) (Nat.mul_le_mul (by omega) (by omega))
    generalize hP : n + 3 = P at *
    have e6 : 6 ≤ P := by omega
    have p3 : 6 * P ≤ P * P := Nat.mul_le_mul e6 (Nat.le_refl P)
    have p2 : 6 * (P * P) ≤ P * P * P := by
      have h := Nat.mul_le_mul e6 (Nat.le_refl (P * P)); simpa [Nat.mul_assoc] using h
    have p1 : 6 * (P * P * P) ≤ P * P * P * P := by
      have h := Nat.mul_le_mul e6 (Nat.le_refl (P * P * P)); simpa [Nat.mul_assoc] using h
    omega

/-- **Flat-4 domination of the prepender count.** Any `T ≤ 5·(c+n+2)⁴` (e.g. the
    `counterPrependerCore` halt time via `cpcStepBound_le`) satisfies
    `T + k ≤ eval (flat 4 ((e+c+1)²+1)) (k+e+c+(n+1))` for `c ≥ 1`, `k ≥ 1`. This is
    the step-count clause-(2) inequality for the `smn_TM_exists` discharge. -/
theorem cpc_flat4_dominates (T c n e k : Nat) (hc : 1 ≤ c) (hk1 : 1 ≤ k)
    (hT : T ≤ 5 * ((c + n + 2) * (c + n + 2) * (c + n + 2) * (c + n + 2))) :
    T + k ≤ Polynomial.eval (Polynomial.flat 4 ((e + c + 1) * (e + c + 1) + 1))
              (k + e + c + n + 1) := by
  refine flat4_dominates ?_ ?_
  · have hBs : k + e + c + n + 1
        ≤ ((e + c + 1) * (e + c + 1) + 1) * (k + e + c + n + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have hts : c + n + 2 ≤ k + e + c + n + 1 := by omega
    have hmono : (c + n + 2) * (c + n + 2) * (c + n + 2) * (c + n + 2)
        ≤ (k + e + c + n + 1)
            * ((k + e + c + n + 1) * ((k + e + c + n + 1) * (k + e + c + n + 1))) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hts hts) hts) hts
      simpa [Nat.mul_assoc] using h
    have hB5 : 5 ≤ (e + c + 1) * (e + c + 1) + 1 := by
      have h22 : 2 * 2 ≤ (e + c + 1) * (e + c + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have key : 5 * ((c + n + 2) * (c + n + 2) * (c + n + 2) * (c + n + 2))
        ≤ ((e + c + 1) * (e + c + 1) + 1)
            * ((k + e + c + n + 1)
                * ((k + e + c + n + 1) * ((k + e + c + n + 1) * (k + e + c + n + 1)))) :=
      Nat.mul_le_mul hB5 hmono
    omega

/-- **`counterPrependerCore` step bound** — the load-bearing degree-4 bound for
    item 10b. Mirrors `counterPrependerCore_run`, threading every stage's
    `RunBounded` (phase3b1 ; seedC ; nav ; walkRightToOne ; outerLoop ; static). -/
theorem counterPrependerCore_steps_le (c : Nat) (h_c : 0 < c) (b : PNP.Strings.Bit)
    (rest : List PNP.Strings.Bit) {B : Nat}
    (hB :
      (rest.length + 5)
      + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1)
      + (5 * rest.length + 15)
      + ((rest.length + 1) * (6 * rest.length + 21) + 1)
      + (1 + (2 * rest.length + 3))
      + (2 * (rest.length + 1) + c + 3)
      + ((1 + (2 * rest.length + c)) + 4)
      + 2
      + ((rest.length + c + 1)
          * ((rest.length + c + 1)
              * (3 * (2 * rest.length + c) + 2 * (rest.length + 1)
                  + 2 * triNat (rest.length + c + 1) + 23)
            + 11 * (2 * rest.length + c) + 21 + 1) + 1)
      + (c + 3 * (rest.length + 1) + 3 * (4 * rest.length + 3 * c + 2)
          + triNat (rest.length + c + 1) + 23) ≤ B) :
    ∃ (N : Nat) (cfin : List Symbol), (∀ s ∈ cfin, s = Symbol.blank) ∧
      steps (counterPrependerCore c)
          ⟨MachineState.running (counterPrependerCore c).start, initTape (b :: rest)⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨[Symbol.blank], Symbol.zero,
              List.replicate (c + triNat (((b :: rest).map bitToSymbol).length + c) - 1) Symbol.zero
                ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩⟩
      ∧ N ≤ B
      ∧ (∀ i < N, ∃ q, (steps (counterPrependerCore c)
          ⟨MachineState.running (counterPrependerCore c).start, initTape (b :: rest)⟩ i).state
          = MachineState.running q) := by
  obtain ⟨y, yt, hys⟩ : ∃ y yt, ((b :: rest).map bitToSymbol).reverse = y :: yt := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exact absurd h (by simp)
    | cons y yt => exact ⟨y, yt, rfl⟩
  obtain ⟨_, h_ys_nb, h_ys_mf⟩ := ys_props b rest
  rw [hys] at h_ys_nb h_ys_mf
  have h_ys_ne : (y :: yt) ≠ [] := by simp
  have h_ys_bits : ∀ w ∈ y :: yt, w = Symbol.zero ∨ w = Symbol.one := by
    rw [← hys]; intro w hw
    rw [List.mem_reverse, List.mem_map] at hw
    obtain ⟨b', _, rfl⟩ := hw; cases b' <;> simp [bitToSymbol]
  have hlen : rest.length = yt.length := by
    have hl := congrArg List.length hys
    simp only [List.length_reverse, List.length_map, List.length_cons] at hl; omega
  have hgaps_blank : ∀ g ∈ cpcGaps yt.length c, ∀ s ∈ g, s = Symbol.blank := by
    intro g hg s hs
    rw [cpcGaps] at hg; simp only [List.mem_append] at hg
    rcases hg with hb | he
    · rw [List.eq_of_mem_replicate hb] at hs; simpa using hs
    · rw [List.eq_of_mem_replicate he] at hs; simp at hs
  have hxs : (y :: yt).reverse = (b :: rest).map bitToSymbol := by rw [← hys, List.reverse_reverse]
  have hCeq : Symbol.blank :: Symbol.one :: counterTail (cpcGaps yt.length c) []
      = gapPat (yt.length + 1) ++ List.replicate c Symbol.one := by
    rw [counterTail_cpcGaps, gapPat_cons]; rfl
  have hKlen' : ((b :: rest).map bitToSymbol).length = yt.length + 1 := by
    rw [← List.length_reverse, hys]; simp
  -- ===== outerLoop (packaged as RunBounded, output reshaped to triNat) =====
  obtain ⟨Mol, cfin, hcfin_blank, hcfin_ne, hcfin_len, hMol_le, hOLcfg, hOLrun⟩ :=
    outerLoop_runBounded (cpcGaps yt.length c) [] (y :: yt) [] 0 []
      (by intro s hs; simp at hs) hgaps_blank (by intro s hs; simp at hs) h_ys_ne h_ys_mf
      (Wtot := 2 * yt.length + c) (Zf := triNat (yt.length + c + 1)) (G := yt.length + c)
      (by rw [counterTail_cpcGaps_length]; simp)
      (by rw [cpcGaps_length]; omega)
      (by rw [cpcGaps_length]; omega)
      (Nat.le_refl _)
  rw [show (0 : Nat) + triNat ((cpcGaps yt.length c).length + 1) = triNat (yt.length + c + 1) from by
      rw [cpcGaps_length, Nat.zero_add]] at hOLcfg
  have hOL : RunBounded outerLoop
      ⟨(Symbol.blank :: ([] : List Symbol)).reverse ++ Symbol.mark
        :: ((y :: yt) ++ Symbol.mark :: List.replicate 0 Symbol.zero),
        Symbol.one, counterTail (cpcGaps yt.length c) [] ++ Symbol.mark :: []⟩
      ⟨cfin.reverse ++ Symbol.mark :: ((y :: yt) ++ Symbol.mark
        :: List.replicate (triNat (yt.length + c + 1)) Symbol.zero), Symbol.mark, []⟩
      (((cpcGaps yt.length c).length + 1)
        * (((yt.length + c + 1)
            * (3 * (2 * yt.length + c) + 2 * (y :: yt).length + 2 * triNat (yt.length + c + 1) + 23)
              + 11 * (2 * yt.length + c) + 21) + 1) + 1) :=
    ⟨Mol, hMol_le, hOLcfg, hOLrun⟩
  -- ===== staticAndCleanup (cfin bounded via hcfin_len) =====
  have hStatic : RunBounded (staticAndCleanup c)
      ⟨cfin.reverse ++ Symbol.mark :: ((y :: yt) ++ Symbol.mark
        :: List.replicate (triNat (yt.length + c + 1)) Symbol.zero), Symbol.mark, []⟩
      ⟨[Symbol.blank], Symbol.zero,
        List.replicate (c + triNat (yt.length + c + 1) - 1) Symbol.zero ++ (y :: yt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ []⟩
      (c + 3 * (rest.length + 1) + 3 * (4 * rest.length + 3 * c + 2)
        + triNat (rest.length + c + 1) + 23) := by
    refine staticAndCleanup_runBounded c h_c cfin (y :: yt) (triNat (yt.length + c + 1)) []
      hcfin_ne hcfin_blank h_ys_ne h_ys_nb h_ys_mf ?_
    simp only [List.length_cons]
    rw [counterTail_cpcGaps_length, cpcGaps_length] at hcfin_len
    simp only [List.length_nil] at hcfin_len
    rw [← hlen] at hcfin_len ⊢; omega
  have hC := seq_runBounded_compose outerLoop (staticAndCleanup c) _ _ _ _ _ hOL hStatic
  -- ===== walkRightToOne =====
  have hWRTO := walkRightToOne_runBounded [] (Symbol.mark :: ((y :: yt) ++ [Symbol.mark]))
    Symbol.blank Symbol.one (counterTail (cpcGaps yt.length c) [] ++ [Symbol.mark])
    (Or.inl rfl) (by intro s hs; simp at hs) (Or.inl rfl) (B := 2) (by simp)
  have hWRTO_C := seq_runBounded_compose walkRightToOne (seq outerLoop (staticAndCleanup c))
    _ _ _ _ _ hWRTO hC
  -- ===== nav prefix =====
  have h_C_mf : ∀ s ∈ Symbol.blank :: (Symbol.one :: counterTail (cpcGaps yt.length c) []),
      s ≠ Symbol.mark := by
    intro s hs
    rw [hCeq] at hs
    simp only [List.mem_append] at hs
    rcases hs with hg | ho
    · have hgp : ∀ k, ∀ t ∈ gapPat k, t = Symbol.blank ∨ t = Symbol.one := by
        intro k; induction k with
        | zero => intro t ht; simp [gapPat] at ht
        | succ k ih => intro t ht; rw [gapPat_cons] at ht
                       rcases List.mem_cons.mp ht with rfl | ht2
                       · exact Or.inl rfl
                       · rcases List.mem_cons.mp ht2 with rfl | ht3
                         · exact Or.inr rfl
                         · exact ih t ht3
      rcases hgp _ s hg with h | h <;> rw [h] <;> decide
    · rw [List.eq_of_mem_replicate ho]; decide
  have hNav := nav_prefix_runBounded (seq walkRightToOne (seq outerLoop (staticAndCleanup c)))
    Symbol.blank (Symbol.one :: counterTail (cpcGaps yt.length c) [])
    ((y :: yt) ++ [Symbol.mark]) [] _ h_C_mf hWRTO_C (Nat.le_refl _)
  -- ===== seedC (output bridged to nav input) =====
  have hSeed := seedC_runBounded c (y :: yt) yt.length
    (B := (gapPat (yt.length + 1)).length + c + 3) (Nat.le_refl _)
  have hbridge_sn : (⟨List.replicate c Symbol.one ++ (gapPat (yt.length + 1)).reverse
        ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
      = ⟨(Symbol.blank :: Symbol.one :: counterTail (cpcGaps yt.length c) []).reverse
          ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ := by
    rw [hCeq, List.reverse_append, List.reverse_replicate]
  have hSeedNav := seq_runBounded_compose (seedC c)
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq walkRightToOne (seq outerLoop (staticAndCleanup c)))))) _ _ _ _ _
    (hbridge_sn ▸ hSeed) hNav
  -- ===== phase3b1 (output bridged to seedC input) =====
  have hPhase := phase3b1_runBounded b rest
    (B := (((rest.length + 5) + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1))
        + ((5 * rest.length + 15) + ((rest.length + 1) * (6 * rest.length + 21) + 1)))
      + (1 + (2 * rest.length + 3))) (Nat.le_refl _)
  have hbridge_ps : (⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark,
        gapPat (((b :: rest).map bitToSymbol).reverse).length ++ [Symbol.mark]⟩ : Tape)
      = ⟨(y :: yt) ++ [Symbol.mark], Symbol.mark, gapPat (yt.length + 1) ++ [Symbol.mark]⟩ := by
    rw [hys]; simp only [List.length_cons]
  have hOuter := seq_runBounded_compose phase3b1
    (seq (seedC c) (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq walkRightToOne (seq outerLoop (staticAndCleanup c))))))) _ _ _ _ _
    (hbridge_ps ▸ hPhase) hSeedNav
  -- ===== unpack & conclude =====
  obtain ⟨N, hNle, hNcfg, hNrun⟩ := hOuter
  refine ⟨N, cfin, hcfin_blank, ?_, ?_, hNrun⟩
  · refine hNcfg.trans ?_
    rw [hxs, List.append_nil,
      show c + triNat (((b :: rest).map bitToSymbol).length + c) - 1
          = c + triNat (yt.length + c + 1) - 1
        from by rw [hKlen', show yt.length + 1 + c = yt.length + c + 1 from by omega]]
  · refine Nat.le_trans hNle (Nat.le_trans ?_ hB)
    simp only [cpcGaps_length, counterTail_cpcGaps_length, gapPat_length, List.length_cons]
    rw [← hlen]; omega

/-- **`counterPrependerCore` step bound for `c = 0`** — mirror of
    `counterPrependerCore_steps_le` with `c = 0`, using `staticAndCleanup_runBounded_zero`
    (output left `[blank, blank]`). Same per-stage `hB` sum (`c` substituted to `0`). -/
theorem counterPrependerCore_steps_le_zero (b : PNP.Strings.Bit)
    (rest : List PNP.Strings.Bit) {B : Nat}
    (hB :
      (rest.length + 5)
      + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1)
      + (5 * rest.length + 15)
      + ((rest.length + 1) * (6 * rest.length + 21) + 1)
      + (1 + (2 * rest.length + 3))
      + (2 * (rest.length + 1) + 0 + 3)
      + ((1 + (2 * rest.length + 0)) + 4)
      + 2
      + ((rest.length + 0 + 1)
          * ((rest.length + 0 + 1)
              * (3 * (2 * rest.length + 0) + 2 * (rest.length + 1)
                  + 2 * triNat (rest.length + 0 + 1) + 23)
            + 11 * (2 * rest.length + 0) + 21 + 1) + 1)
      + (0 + 3 * (rest.length + 1) + 3 * (4 * rest.length + 3 * 0 + 2)
          + triNat (rest.length + 0 + 1) + 23) ≤ B) :
    ∃ (N : Nat) (cfin : List Symbol), (∀ s ∈ cfin, s = Symbol.blank) ∧
      steps (counterPrependerCore 0)
          ⟨MachineState.running (counterPrependerCore 0).start, initTape (b :: rest)⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
              List.replicate (triNat (((b :: rest).map bitToSymbol).length) - 1) Symbol.zero
                ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩⟩
      ∧ N ≤ B
      ∧ (∀ i < N, ∃ q, (steps (counterPrependerCore 0)
          ⟨MachineState.running (counterPrependerCore 0).start, initTape (b :: rest)⟩ i).state
          = MachineState.running q) := by
  obtain ⟨y, yt, hys⟩ : ∃ y yt, ((b :: rest).map bitToSymbol).reverse = y :: yt := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exact absurd h (by simp)
    | cons y yt => exact ⟨y, yt, rfl⟩
  obtain ⟨_, h_ys_nb, h_ys_mf⟩ := ys_props b rest
  rw [hys] at h_ys_nb h_ys_mf
  have h_ys_ne : (y :: yt) ≠ [] := by simp
  have hlen : rest.length = yt.length := by
    have hl := congrArg List.length hys
    simp only [List.length_reverse, List.length_map, List.length_cons] at hl; omega
  have hgaps_blank : ∀ g ∈ cpcGaps yt.length 0, ∀ s ∈ g, s = Symbol.blank := by
    intro g hg s hs
    rw [cpcGaps] at hg; simp only [List.mem_append] at hg
    rcases hg with hb | he
    · rw [List.eq_of_mem_replicate hb] at hs; simpa using hs
    · rw [List.eq_of_mem_replicate he] at hs; simp at hs
  have hxs : (y :: yt).reverse = (b :: rest).map bitToSymbol := by rw [← hys, List.reverse_reverse]
  have hCeq : Symbol.blank :: Symbol.one :: counterTail (cpcGaps yt.length 0) []
      = gapPat (yt.length + 1) ++ List.replicate 0 Symbol.one := by
    rw [counterTail_cpcGaps, gapPat_cons]; rfl
  have hKlen' : ((b :: rest).map bitToSymbol).length = yt.length + 1 := by
    rw [← List.length_reverse, hys]; simp
  have hKpos : 0 < triNat (yt.length + 0 + 1) := by
    have h : triNat (yt.length + 0 + 1) = triNat (yt.length + 0) + (yt.length + 0 + 1) := rfl
    omega
  obtain ⟨Mol, cfin, hcfin_blank, hcfin_ne, hcfin_len, hMol_le, hOLcfg, hOLrun⟩ :=
    outerLoop_runBounded (cpcGaps yt.length 0) [] (y :: yt) [] 0 []
      (by intro s hs; simp at hs) hgaps_blank (by intro s hs; simp at hs) h_ys_ne h_ys_mf
      (Wtot := 2 * yt.length + 0) (Zf := triNat (yt.length + 0 + 1)) (G := yt.length + 0)
      (by rw [counterTail_cpcGaps_length]; simp)
      (by rw [cpcGaps_length]; omega)
      (by rw [cpcGaps_length]; omega)
      (Nat.le_refl _)
  rw [show (0 : Nat) + triNat ((cpcGaps yt.length 0).length + 1) = triNat (yt.length + 0 + 1) from by
      rw [cpcGaps_length, Nat.zero_add]] at hOLcfg
  have hOL : RunBounded outerLoop
      ⟨(Symbol.blank :: ([] : List Symbol)).reverse ++ Symbol.mark
        :: ((y :: yt) ++ Symbol.mark :: List.replicate 0 Symbol.zero),
        Symbol.one, counterTail (cpcGaps yt.length 0) [] ++ Symbol.mark :: []⟩
      ⟨cfin.reverse ++ Symbol.mark :: ((y :: yt) ++ Symbol.mark
        :: List.replicate (triNat (yt.length + 0 + 1)) Symbol.zero), Symbol.mark, []⟩
      (((cpcGaps yt.length 0).length + 1)
        * (((yt.length + 0 + 1)
            * (3 * (2 * yt.length + 0) + 2 * (y :: yt).length + 2 * triNat (yt.length + 0 + 1) + 23)
              + 11 * (2 * yt.length + 0) + 21) + 1) + 1) :=
    ⟨Mol, hMol_le, hOLcfg, hOLrun⟩
  have hStatic : RunBounded (staticAndCleanup 0)
      ⟨cfin.reverse ++ Symbol.mark :: ((y :: yt) ++ Symbol.mark
        :: List.replicate (triNat (yt.length + 0 + 1)) Symbol.zero), Symbol.mark, []⟩
      ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
        List.replicate (triNat (yt.length + 0 + 1) - 1) Symbol.zero ++ (y :: yt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ []⟩
      (3 * (rest.length + 1) + 3 * (4 * rest.length + 3 * 0 + 2)
        + triNat (rest.length + 0 + 1) + 23) := by
    refine staticAndCleanup_runBounded_zero cfin (y :: yt) (triNat (yt.length + 0 + 1)) hKpos []
      hcfin_ne hcfin_blank h_ys_ne h_ys_nb h_ys_mf ?_
    simp only [List.length_cons]
    rw [counterTail_cpcGaps_length, cpcGaps_length] at hcfin_len
    simp only [List.length_nil] at hcfin_len
    rw [← hlen] at hcfin_len ⊢; omega
  have hC := seq_runBounded_compose outerLoop (staticAndCleanup 0) _ _ _ _ _ hOL hStatic
  have hWRTO := walkRightToOne_runBounded [] (Symbol.mark :: ((y :: yt) ++ [Symbol.mark]))
    Symbol.blank Symbol.one (counterTail (cpcGaps yt.length 0) [] ++ [Symbol.mark])
    (Or.inl rfl) (by intro s hs; simp at hs) (Or.inl rfl) (B := 2) (by simp)
  have hWRTO_C := seq_runBounded_compose walkRightToOne (seq outerLoop (staticAndCleanup 0))
    _ _ _ _ _ hWRTO hC
  have h_C_mf : ∀ s ∈ Symbol.blank :: (Symbol.one :: counterTail (cpcGaps yt.length 0) []),
      s ≠ Symbol.mark := by
    intro s hs
    rw [hCeq] at hs
    simp only [List.mem_append] at hs
    rcases hs with hg | ho
    · have hgp : ∀ k, ∀ t ∈ gapPat k, t = Symbol.blank ∨ t = Symbol.one := by
        intro k; induction k with
        | zero => intro t ht; simp [gapPat] at ht
        | succ k ih => intro t ht; rw [gapPat_cons] at ht
                       rcases List.mem_cons.mp ht with rfl | ht2
                       · exact Or.inl rfl
                       · rcases List.mem_cons.mp ht2 with rfl | ht3
                         · exact Or.inr rfl
                         · exact ih t ht3
      rcases hgp _ s hg with h | h <;> rw [h] <;> decide
    · rw [List.eq_of_mem_replicate ho]; decide
  have hNav := nav_prefix_runBounded (seq walkRightToOne (seq outerLoop (staticAndCleanup 0)))
    Symbol.blank (Symbol.one :: counterTail (cpcGaps yt.length 0) [])
    ((y :: yt) ++ [Symbol.mark]) [] _ h_C_mf hWRTO_C (Nat.le_refl _)
  have hSeed := seedC_runBounded 0 (y :: yt) yt.length
    (B := (gapPat (yt.length + 1)).length + 0 + 3) (Nat.le_refl _)
  have hbridge_sn : (⟨List.replicate 0 Symbol.one ++ (gapPat (yt.length + 1)).reverse
        ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
      = ⟨(Symbol.blank :: Symbol.one :: counterTail (cpcGaps yt.length 0) []).reverse
          ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ := by
    rw [hCeq, List.reverse_append, List.reverse_replicate]
  have hSeedNav := seq_runBounded_compose (seedC 0)
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq walkRightToOne (seq outerLoop (staticAndCleanup 0)))))) _ _ _ _ _
    (hbridge_sn ▸ hSeed) hNav
  have hPhase := phase3b1_runBounded b rest
    (B := (((rest.length + 5) + ((rest.length + 1) * (6 * (rest.length + 1) + 13) + 1))
        + ((5 * rest.length + 15) + ((rest.length + 1) * (6 * rest.length + 21) + 1)))
      + (1 + (2 * rest.length + 3))) (Nat.le_refl _)
  have hbridge_ps : (⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark,
        gapPat (((b :: rest).map bitToSymbol).reverse).length ++ [Symbol.mark]⟩ : Tape)
      = ⟨(y :: yt) ++ [Symbol.mark], Symbol.mark, gapPat (yt.length + 1) ++ [Symbol.mark]⟩ := by
    rw [hys]; simp only [List.length_cons]
  have hOuter := seq_runBounded_compose phase3b1
    (seq (seedC 0) (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq walkRightToOne (seq outerLoop (staticAndCleanup 0))))))) _ _ _ _ _
    (hbridge_ps ▸ hPhase) hSeedNav
  obtain ⟨N, hNle, hNcfg, hNrun⟩ := hOuter
  refine ⟨N, cfin, hcfin_blank, ?_, ?_, hNrun⟩
  · refine hNcfg.trans ?_
    rw [hxs, List.append_nil,
      show triNat (((b :: rest).map bitToSymbol).length) - 1
          = triNat (yt.length + 0 + 1) - 1 from by rw [hKlen']]
  · refine Nat.le_trans hNle (Nat.le_trans ?_ hB)
    simp only [cpcGaps_length, counterTail_cpcGaps_length, gapPat_length, List.length_cons]
    rw [← hlen]; omega

end PNP.TM
