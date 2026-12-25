import PNP.Complexity.ForwardNP.StepMachine

/-!
# Forward direction — Phase 04: the resolution machine `resolveApplyF` (DRAFT)

The crux machine: from the head on the first choice cell (the unary index
`1^i 0` of the current step), select `cl[i]` from the concrete choice list
`cl = ntm.choices q σ` and apply it. The trick that makes it *definable* in the
`Fin N` `TM` model:

- **recursive dispatch tree** on `cl` (`dispatch_by_bit`): reading `zero` at depth
  `i` means index `i` ⇒ apply `cl[i]`; reading `one` consumes it and recurses to
  depth `i+1`. The index is encoded by the *tree path*, so nothing is carried in
  finite control across the home-walk.
- **uniform apply size**: the head-move is padded to a fixed `TM 12` (`moveMark`),
  so `applyTr`/`contApply` have data-*independent* sizes and the machine's `Fin N`
  size depends only on the recursion depth `D`.

This is a working draft; the run-correctness proof is in progress.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

variable {n : Nat}

-- ============================================================================
-- Fixed-size helper machines
-- ============================================================================

/-- A `(k+1)`-state machine that halt-accepts immediately, tape unchanged. -/
def idTMn (k : Nat) : TM (k + 1) where
  start := ⟨0, by omega⟩
  transition := fun _ s => { nextState := MachineState.halted HaltState.accept, write := s, move := Direction.stay }

/-- A `(k+1)`-state machine that halt-rejects immediately, tape unchanged. -/
def rejectTMn (k : Nat) : TM (k + 1) where
  start := ⟨0, by omega⟩
  transition := fun _ s => { nextState := MachineState.halted HaltState.reject, write := s, move := Direction.stay }

/-- Move the head `mark` one code per a direction — **uniform `TM 12`** (the
    `stay` case is padded with a 12-state identity). -/
def moveMark : Direction → TM 12
  | Direction.right => moveMarkRightCode
  | Direction.left  => moveMarkLeftCode
  | Direction.stay  => idTMn 11

/-- Apply a transition's tape action: write `code(tr.write)` at the head, move the
    mark per `tr.move`. Uniform `TM 16`. -/
def applyTr (tr : Transition n) : TM 16 :=
  seq (writePairAtHead (code2 tr.write).1 (code2 tr.write).2) (moveMark tr.move)

/-- Continuation for a selected index: **erase the index terminator `0`** (so the
    consumed index merges into the separator — cert-as-clock), walk home to the
    head flag, then apply. Uniform `TM 18`. -/
def contApply (tr : Transition n) : TM 18 :=
  seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToMark (applyTr tr))

-- ============================================================================
-- The recursive dispatch machine
-- ============================================================================

/-- Size of `resolveApplyF D` — defined to match the body's natural index. -/
def rsize : Nat → Nat
  | 0     => 1
  | D + 1 => 1 + 18 + (1 + rsize D)

/-- A default (reject) transition for `headD` when the list is exhausted. -/
def rejectTr : Transition n :=
  { nextState := MachineState.halted HaltState.reject, write := Symbol.zero, move := Direction.stay }

/-- The resolution machine to recursion depth `D`: from the head on a choice cell,
    read the unary index by descending the dispatch tree; on `zero` at depth `i`
    apply `cl[i]` (`contApply`), on `one` consume it and recurse; depth/list
    exhaustion ⇒ reject. -/
def resolveApplyF : (D : Nat) → List (Transition n) → TM (rsize D)
  | 0,     _  => rejectTMn 0
  | D + 1, cl => dispatch_by_bit (contApply (cl.headD rejectTr))
                   (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyF D cl.tail))

-- ============================================================================
-- Helper run lemmas
-- ============================================================================

/-- `idTMn k` halt-accepts in one step, tape unchanged. -/
theorem idTMn_run (k : Nat) (t : Tape) : RunTo (idTMn k) t t := by
  refine RunTo.ofStep (idTMn k) ?_
  show (⟨MachineState.halted HaltState.accept, applyMove (t.write t.read) Direction.stay⟩
        : Config (k + 1)) = ⟨MachineState.halted HaltState.accept, t⟩
  show (⟨MachineState.halted HaltState.accept, t.write t.read⟩ : Config (k + 1))
     = ⟨MachineState.halted HaltState.accept, t⟩
  congr 1

/-- `moveMark right` carries the mark past the head code. -/
theorem moveMark_right_run (L rest : List Symbol) (a b : Symbol) :
    RunTo (moveMark Direction.right) ⟨L, Symbol.mark, a :: b :: rest⟩
      ⟨b :: a :: L, Symbol.mark, rest⟩ :=
  moveMarkRightCode_run L rest a b

/-- `moveMark left` carries the mark past the left code. -/
theorem moveMark_left_run (L rest : List Symbol) (a b : Symbol) :
    RunTo (moveMark Direction.left) ⟨a :: b :: L, Symbol.mark, rest⟩
      ⟨L, Symbol.mark, b :: a :: rest⟩ :=
  moveMarkLeftCode_run L rest a b

/-- `moveMark stay` leaves the tape unchanged. -/
theorem moveMark_stay_run (t : Tape) : RunTo (moveMark Direction.stay) t t :=
  idTMn_run 11 t

/-- `applyTr` for a `stay` transition: rewrite the head code. -/
theorem applyTr_stay_run (L rest : List Symbol) (tr : Transition n)
    (hm : tr.move = Direction.stay) (c0 c1 : Symbol) :
    RunTo (applyTr tr) ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨L, Symbol.mark, (code2 tr.write).1 :: (code2 tr.write).2 :: rest⟩ := by
  unfold applyTr
  rw [hm]
  exact RunTo.seq (writePairAtHead_run L rest (code2 tr.write).1 (code2 tr.write).2 c0 c1)
    (moveMark_stay_run _)

/-- `applyTr` for a `right` transition. -/
theorem applyTr_right_run (L rest : List Symbol) (tr : Transition n)
    (hm : tr.move = Direction.right) (c0 c1 : Symbol) :
    RunTo (applyTr tr) ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨(code2 tr.write).2 :: (code2 tr.write).1 :: L, Symbol.mark, rest⟩ := by
  unfold applyTr
  rw [hm]
  exact RunTo.seq (writePairAtHead_run L rest (code2 tr.write).1 (code2 tr.write).2 c0 c1)
    (moveMark_right_run L rest (code2 tr.write).1 (code2 tr.write).2)

/-- `applyTr` for a `left` transition. -/
theorem applyTr_left_run (L rest : List Symbol) (tr : Transition n)
    (hm : tr.move = Direction.left) (a b c0 c1 : Symbol) :
    RunTo (applyTr tr) ⟨a :: b :: L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨L, Symbol.mark, b :: a :: (code2 tr.write).1 :: (code2 tr.write).2 :: rest⟩ := by
  unfold applyTr
  rw [hm]
  exact RunTo.seq (writePairAtHead_run (a :: b :: L) rest (code2 tr.write).1 (code2 tr.write).2 c0 c1)
    (moveMark_left_run L ((code2 tr.write).1 :: (code2 tr.write).2 :: rest) a b)

-- ============================================================================
-- `dispatch_by_bit` RunTo-transport (state-lifting correspondence)
-- ============================================================================

/-- Single-step correspondence in the `m_zero` region: a `dispatch_by_bit` step
    from the lifted state `⟨1 + qz.val⟩` mirrors an `m_zero` step (state lifted by
    `+1`, halts preserved). -/
theorem step_dispatch_zero_region {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (qz : Fin n_zero) (τ : Tape) :
    step (dispatch_by_bit m_zero m_one)
        ⟨MachineState.running ⟨1 + qz.val, by have := qz.isLt; omega⟩, τ⟩
      = { state := (match (m_zero.transition qz τ.read).nextState with
            | MachineState.running q' => MachineState.running ⟨1 + q'.val, by have := q'.isLt; omega⟩
            | MachineState.halted h => MachineState.halted h),
          tape := applyMove (τ.write (m_zero.transition qz τ.read).write)
                    (m_zero.transition qz τ.read).move } := by
  unfold step dispatch_by_bit
  simp only [Tape.read]
  rw [dif_neg (by omega), dif_pos (by have := qz.isLt; omega)]
  simp only [Nat.add_sub_cancel_left, Fin.eta]
  cases (m_zero.transition qz τ.head).nextState <;> rfl

/-- Lift an `m_zero` state into the `dispatch_by_bit` state space (offset `+1`). -/
def liftZ {n_zero n_one : Nat} : MachineState n_zero → MachineState (1 + n_zero + n_one)
  | MachineState.running q => MachineState.running ⟨1 + q.val, by have := q.isLt; omega⟩
  | MachineState.halted h  => MachineState.halted h

/-- Multi-step correspondence: while `m_zero` stays running, `dispatch_by_bit`
    mirrors it (state lifted by `liftZ`, tape identical). -/
theorem steps_dispatch_zero_match {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (c : Config n_zero) (k : Nat)
    (h : ∀ i ≤ k, ∃ q, (steps m_zero c i).state = MachineState.running q) :
    steps (dispatch_by_bit m_zero m_one) ⟨liftZ c.state, c.tape⟩ k
      = ⟨liftZ (steps m_zero c k).state, (steps m_zero c k).tape⟩ := by
  induction k with
  | zero => rfl
  | succ j ih =>
      have ih' := ih (fun i hi => h i (Nat.le_succ_of_le hi))
      obtain ⟨q_j, hq_j⟩ := h j (Nat.le_succ j)
      show step (dispatch_by_bit m_zero m_one)
          (steps (dispatch_by_bit m_zero m_one) ⟨liftZ c.state, c.tape⟩ j) = _
      rw [ih', hq_j]
      show step (dispatch_by_bit m_zero m_one)
          ⟨MachineState.running ⟨1 + q_j.val, by have := q_j.isLt; omega⟩,
           (steps m_zero c j).tape⟩ = _
      rw [step_dispatch_zero_region m_zero m_one q_j (steps m_zero c j).tape]
      have hstep : steps m_zero c (j + 1) = step m_zero (steps m_zero c j) := rfl
      rw [hstep]
      have : step m_zero (steps m_zero c j)
          = { state := (m_zero.transition q_j (steps m_zero c j).tape.read).nextState,
              tape := applyMove ((steps m_zero c j).tape.write
                        (m_zero.transition q_j (steps m_zero c j).tape.read).write)
                        (m_zero.transition q_j (steps m_zero c j).tape.read).move } := by
        unfold step; rw [hq_j]
      rw [this]
      cases (m_zero.transition q_j (steps m_zero c j).tape.read).nextState <;> rfl

/-- **`dispatch_by_bit` `RunTo`-transport (zero branch).** Reading `zero`, the
    dispatcher runs `m_zero` to the same accepting tape. -/
theorem dispatch_zero_run {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (t tout : Tape) (hread : t.read = Symbol.zero) (hrun : RunTo m_zero t tout) :
    RunTo (dispatch_by_bit m_zero m_one) t tout := by
  obtain ⟨N, hhalt, hrunning⟩ := hrun
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hhalt; simp at hhalt
    | succ j => exact ⟨j, rfl⟩
  have hstart : steps (dispatch_by_bit m_zero m_one)
      ⟨MachineState.running (dispatch_by_bit m_zero m_one).start, t⟩ 1
      = ⟨liftZ (MachineState.running m_zero.start : MachineState n_zero), t⟩ := by
    show step (dispatch_by_bit m_zero m_one) ⟨MachineState.running ⟨0, by omega⟩, t⟩ = _
    rw [step_dispatch_by_bit_zero m_zero m_one t hread]; rfl
  obtain ⟨qj, hqj⟩ := hrunning j (by omega)
  have hsm : step m_zero (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j)
      = { state := (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).nextState,
          tape := applyMove ((steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.write
                    (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).write)
                    (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).move } := by
    unfold step; rw [hqj]
  have hlast : step m_zero (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j)
      = ⟨MachineState.halted HaltState.accept, tout⟩ := hhalt
  have hns : (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).nextState
      = MachineState.halted HaltState.accept := by
    have := congrArg Config.state hlast; rw [hsm] at this; exact this
  have htp : applyMove ((steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.write
      (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).write)
      (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).move = tout := by
    have := congrArg Config.tape hlast; rw [hsm] at this; exact this
  refine ⟨j + 2, ?_, ?_⟩
  · rw [show j + 2 = 1 + (j + 1) from by omega, steps_add, hstart, steps_succ,
        steps_dispatch_zero_match m_zero m_one ⟨MachineState.running m_zero.start, t⟩ j
          (fun i hi => hrunning i (by omega)), hqj]
    show step (dispatch_by_bit m_zero m_one)
        ⟨MachineState.running ⟨1 + qj.val, by have := qj.isLt; omega⟩,
         (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape⟩ = _
    rw [step_dispatch_zero_region m_zero m_one qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape,
        hns, htp]
  · intro i hi
    rcases i with _ | i
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · rw [show i + 1 = 1 + i from by omega, steps_add, hstart,
          steps_dispatch_zero_match m_zero m_one ⟨MachineState.running m_zero.start, t⟩ i
            (fun i' hi' => hrunning i' (by omega))]
      obtain ⟨qi, hqi⟩ := hrunning i (by omega)
      rw [hqi]
      exact ⟨⟨1 + qi.val, by have := qi.isLt; omega⟩, rfl⟩

-- ----------------------------------------------------------------------------
-- The `one` branch (mirror, offset `1 + n_zero`)
-- ----------------------------------------------------------------------------

/-- Single-step correspondence in the `m_one` region. -/
theorem step_dispatch_one_region {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (qo : Fin n_one) (τ : Tape) :
    step (dispatch_by_bit m_zero m_one)
        ⟨MachineState.running ⟨1 + n_zero + qo.val, by have := qo.isLt; omega⟩, τ⟩
      = { state := (match (m_one.transition qo τ.read).nextState with
            | MachineState.running q' => MachineState.running ⟨1 + n_zero + q'.val, by have := q'.isLt; omega⟩
            | MachineState.halted h => MachineState.halted h),
          tape := applyMove (τ.write (m_one.transition qo τ.read).write)
                    (m_one.transition qo τ.read).move } := by
  unfold step dispatch_by_bit
  simp only [Tape.read]
  rw [dif_neg (by omega), dif_neg (by omega)]
  simp only [show 1 + n_zero + qo.val - 1 - n_zero = qo.val from by omega, Fin.eta]
  cases (m_one.transition qo τ.head).nextState <;> rfl

/-- Lift an `m_one` state into the `dispatch_by_bit` state space (offset `1+n_zero`). -/
def liftO {n_zero n_one : Nat} : MachineState n_one → MachineState (1 + n_zero + n_one)
  | MachineState.running q => MachineState.running ⟨1 + n_zero + q.val, by have := q.isLt; omega⟩
  | MachineState.halted h  => MachineState.halted h

/-- Multi-step correspondence in the `m_one` region. -/
theorem steps_dispatch_one_match {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (c : Config n_one) (k : Nat)
    (h : ∀ i ≤ k, ∃ q, (steps m_one c i).state = MachineState.running q) :
    steps (dispatch_by_bit m_zero m_one) ⟨liftO c.state, c.tape⟩ k
      = ⟨liftO (steps m_one c k).state, (steps m_one c k).tape⟩ := by
  induction k with
  | zero => rfl
  | succ j ih =>
      have ih' := ih (fun i hi => h i (Nat.le_succ_of_le hi))
      obtain ⟨q_j, hq_j⟩ := h j (Nat.le_succ j)
      show step (dispatch_by_bit m_zero m_one)
          (steps (dispatch_by_bit m_zero m_one) ⟨liftO c.state, c.tape⟩ j) = _
      rw [ih', hq_j]
      show step (dispatch_by_bit m_zero m_one)
          ⟨MachineState.running ⟨1 + n_zero + q_j.val, by have := q_j.isLt; omega⟩,
           (steps m_one c j).tape⟩ = _
      rw [step_dispatch_one_region m_zero m_one q_j (steps m_one c j).tape]
      have hstep : steps m_one c (j + 1) = step m_one (steps m_one c j) := rfl
      rw [hstep]
      have : step m_one (steps m_one c j)
          = { state := (m_one.transition q_j (steps m_one c j).tape.read).nextState,
              tape := applyMove ((steps m_one c j).tape.write
                        (m_one.transition q_j (steps m_one c j).tape.read).write)
                        (m_one.transition q_j (steps m_one c j).tape.read).move } := by
        unfold step; rw [hq_j]
      rw [this]
      cases (m_one.transition q_j (steps m_one c j).tape.read).nextState <;> rfl

/-- **`dispatch_by_bit` `RunTo`-transport (one branch).** Reading `one`, the
    dispatcher runs `m_one` to the same accepting tape. -/
theorem dispatch_one_run {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (t tout : Tape) (hread : t.read = Symbol.one) (hrun : RunTo m_one t tout) :
    RunTo (dispatch_by_bit m_zero m_one) t tout := by
  obtain ⟨N, hhalt, hrunning⟩ := hrun
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hhalt; simp at hhalt
    | succ j => exact ⟨j, rfl⟩
  have hstart : steps (dispatch_by_bit m_zero m_one)
      ⟨MachineState.running (dispatch_by_bit m_zero m_one).start, t⟩ 1
      = ⟨liftO (MachineState.running m_one.start : MachineState n_one), t⟩ := by
    show step (dispatch_by_bit m_zero m_one) ⟨MachineState.running ⟨0, by omega⟩, t⟩ = _
    rw [step_dispatch_by_bit_one m_zero m_one t hread]; rfl
  obtain ⟨qj, hqj⟩ := hrunning j (by omega)
  have hsm : step m_one (steps m_one ⟨MachineState.running m_one.start, t⟩ j)
      = { state := (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).nextState,
          tape := applyMove ((steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.write
                    (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).write)
                    (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).move } := by
    unfold step; rw [hqj]
  have hlast : step m_one (steps m_one ⟨MachineState.running m_one.start, t⟩ j)
      = ⟨MachineState.halted HaltState.accept, tout⟩ := hhalt
  have hns : (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).nextState
      = MachineState.halted HaltState.accept := by
    have := congrArg Config.state hlast; rw [hsm] at this; exact this
  have htp : applyMove ((steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.write
      (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).write)
      (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).move = tout := by
    have := congrArg Config.tape hlast; rw [hsm] at this; exact this
  refine ⟨j + 2, ?_, ?_⟩
  · rw [show j + 2 = 1 + (j + 1) from by omega, steps_add, hstart, steps_succ,
        steps_dispatch_one_match m_zero m_one ⟨MachineState.running m_one.start, t⟩ j
          (fun i hi => hrunning i (by omega)), hqj]
    show step (dispatch_by_bit m_zero m_one)
        ⟨MachineState.running ⟨1 + n_zero + qj.val, by have := qj.isLt; omega⟩,
         (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape⟩ = _
    rw [step_dispatch_one_region m_zero m_one qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape,
        hns, htp]
  · intro i hi
    rcases i with _ | i
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · rw [show i + 1 = 1 + i from by omega, steps_add, hstart,
          steps_dispatch_one_match m_zero m_one ⟨MachineState.running m_one.start, t⟩ i
            (fun i' hi' => hrunning i' (by omega))]
      obtain ⟨qi, hqi⟩ := hrunning i (by omega)
      rw [hqi]
      exact ⟨⟨1 + n_zero + qi.val, by have := qi.isLt; omega⟩, rfl⟩

-- ============================================================================
-- Index descent: resolveApplyF reduces to `contApply cl[i]`
-- ============================================================================

/-- **Index descent.** From the head on the first choice cell, with the choice
    region `1^i 0 ++ more` (index `i < D`), `resolveApplyF D cl` descends `i`
    levels (**erasing** the ones to `blank`) and runs `contApply (cl[i])` on the
    layout with the `i` consumed cells (now `blank`) to the left. Reduces
    `resolveApplyF_run` to `contApply`'s correctness. -/
theorem resolveApplyF_descends :
    ∀ (i D : Nat) (cl : List (Transition n)) (L more : List Symbol)
      (c : Symbol) (cs : List Symbol) (tout : Tape),
      i < D →
      c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more →
      RunTo (contApply ((cl.drop i).headD rejectTr))
        ⟨List.replicate i Symbol.blank ++ L, Symbol.zero, more⟩ tout →
      RunTo (resolveApplyF D cl) ⟨L, c, cs⟩ tout := by
  intro i
  induction i with
  | zero =>
      intro D cl L more c cs tout hiD hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunTo (dispatch_by_bit (contApply (cl.headD rejectTr))
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyF D' cl.tail)))
            ⟨L, Symbol.zero, more⟩ tout
      exact dispatch_zero_run _ _ _ _ rfl hrun
  | succ k ih =>
      intro D cl L more c cs tout hiD hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunTo (dispatch_by_bit (contApply (cl.headD rejectTr))
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyF D' cl.tail)))
            ⟨L, Symbol.one, List.replicate k Symbol.one ++ Symbol.zero :: more⟩ tout
      refine dispatch_one_run _ _ _ _ rfl ?_
      have hne : List.replicate k Symbol.one ++ Symbol.zero :: more ≠ [] := by
        simp [List.append_eq_nil_iff]
      obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
      rw [hcs']
      have hdrop : cl.tail.drop k = cl.drop (k + 1) := by
        cases cl with
        | nil => simp
        | cons a cl'' => rfl
      have hrep : List.replicate k Symbol.blank ++ (Symbol.blank :: L)
          = List.replicate (k + 1) Symbol.blank ++ L := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have ihrun : RunTo (contApply ((cl.tail.drop k).headD rejectTr))
          ⟨List.replicate k Symbol.blank ++ (Symbol.blank :: L), Symbol.zero, more⟩ tout := by
        rw [hdrop, hrep]; exact hrun
      have hih := ih D' cl.tail (Symbol.blank :: L) more c' cs' tout (by omega) hcs'.symm ihrun
      -- the recurse branch erases the `one` to `blank`, moving right
      refine RunTo.seq (RunTo.ofStep (writeAndHalt Symbol.blank Direction.right)
        (step_writeAndHalt Symbol.blank Direction.right _)) ?_
      -- applyMove ((⟨L, one, c'::cs'⟩).write blank) right = ⟨blank::L, c', cs'⟩
      exact hih

/-- **`contApply` correctness.** Erase the index terminator `0`, walk left to the
    head flag, then apply (the apply run on the post-home tape is supplied by the
    caller, who knows the layout-specific tape). -/
theorem contApply_run (tr : Transition n) (pre rest more : List Symbol) (tout : Tape)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (happly : RunTo (applyTr tr)
        ⟨rest, Symbol.mark, pre.reverse ++ Symbol.blank :: more⟩ tout) :
    RunTo (contApply tr) ⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩ tout := by
  have herase : RunTo (writeAndHalt Symbol.blank Direction.stay)
      ⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩
      ⟨pre ++ Symbol.mark :: rest, Symbol.blank, more⟩ :=
    RunTo.ofStep _ (step_writeAndHalt Symbol.blank Direction.stay _)
  have hwalk : RunTo walkLeftToMark
      ⟨pre ++ Symbol.mark :: rest, Symbol.blank, more⟩
      ⟨rest, Symbol.mark, pre.reverse ++ Symbol.blank :: more⟩ :=
    homeToMark_run pre rest more Symbol.blank (by decide) hpre
  exact RunTo.seq herase (RunTo.seq hwalk happly)

-- ============================================================================
-- resolveApplyF_run: one step's tape action on the marked layout
-- ============================================================================

/-- **`resolveApplyF` correctness (layout assembly).** From the head on the first
    choice cell of the marked layout `… mark code(σ) [rightCodes] blank blank
    [choices]`, with choice region `1^i 0 ++ more` (index `i < D`),
    `resolveApplyF D cl` applies `cl[i]`'s tape action — i.e. it reaches whatever
    `applyTr cl[i]` reaches from the head flag on `code(σ)`. The post-home apply run
    is the caller-supplied `happly` (its tape carries `code σ` then the right codes,
    the separator, and the now-`blank` consumed index). -/
theorem resolveApplyF_run (D : Nat) (cl : List (Transition n)) (i : Nat) (σ : Symbol)
    (rightCodes markLeft more : List Symbol) (c : Symbol) (cs : List Symbol) (tout : Tape)
    (hiD : i < D)
    (hcells : c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more)
    (hright : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (happly : RunTo (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ [Symbol.blank, Symbol.blank]
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tout) :
    RunTo (resolveApplyF D cl)
      ⟨[Symbol.blank, Symbol.blank] ++ rightCodes.reverse ++ (code σ).reverse
          ++ Symbol.mark :: markLeft, c, cs⟩ tout := by
  refine resolveApplyF_descends i D cl
    ([Symbol.blank, Symbol.blank] ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft) more c cs tout hiD hcells ?_
  -- goal: RunTo (contApply cl[i]) ⟨replicate i blank ++ L, zero, more⟩ tout
  have hpre : ∀ s ∈ List.replicate i Symbol.blank ++ [Symbol.blank, Symbol.blank]
      ++ rightCodes.reverse ++ (code σ).reverse, s ≠ Symbol.mark := by
    intro s hs heq; subst heq
    simp only [List.mem_append, List.mem_reverse] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact absurd (List.eq_of_mem_replicate hs) (by decide)
    · simp at hs
    · exact hright Symbol.mark hs rfl
    · exact code_ne_mark σ hs
  have hprerev : (List.replicate i Symbol.blank ++ [Symbol.blank, Symbol.blank]
      ++ rightCodes.reverse ++ (code σ).reverse).reverse
      = code σ ++ rightCodes ++ [Symbol.blank, Symbol.blank] ++ List.replicate i Symbol.blank := by
    simp [List.reverse_append, List.reverse_reverse, List.reverse_replicate, List.append_assoc]
  have htape : List.replicate i Symbol.blank ++ ([Symbol.blank, Symbol.blank]
        ++ rightCodes.reverse ++ (code σ).reverse ++ Symbol.mark :: markLeft)
      = (List.replicate i Symbol.blank ++ [Symbol.blank, Symbol.blank]
          ++ rightCodes.reverse ++ (code σ).reverse) ++ Symbol.mark :: markLeft := by
    simp only [List.append_assoc]
  rw [htape]
  refine contApply_run _ _ markLeft more tout hpre ?_
  rw [hprerev]
  exact happly

-- ============================================================================
-- markToChoices: navigate from the head flag to the first choice cell
-- ============================================================================

/-- From the head `mark`, step onto the head code, scan to the separator `blank`,
    and skip the two separator blanks — landing on the first choice cell. -/
def markToChoices :=
  seq moveRightOnce (seq walkRightToBlank (seq moveRightOnce moveRightOnce))

/-- `markToChoices` carries the head from the `mark` (over `code σ = [a,b]` and the
    `rightCodes`, all non-`blank`, then the two separator blanks) to the first
    choice cell — leaving exactly `resolveApplyF_run`'s precondition layout. -/
theorem markToChoices_run (a b : Symbol) (rightCodes markLeft cert : List Symbol)
    (ha : a ≠ Symbol.blank) (hb : b ≠ Symbol.blank)
    (hrc : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (c : Symbol) (cs : List Symbol) (hcert : cert = c :: cs) :
    RunTo markToChoices
      ⟨markLeft, Symbol.mark, a :: b :: rightCodes ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨[Symbol.blank, Symbol.blank] ++ rightCodes.reverse ++ [b, a]
          ++ Symbol.mark :: markLeft, c, cs⟩ := by
  subst hcert
  have hpre : ∀ s ∈ b :: rightCodes, s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hb
    · exact hrc s hs
  have m1 : RunTo moveRightOnce
      ⟨markLeft, Symbol.mark, a :: b :: rightCodes ++ Symbol.blank :: Symbol.blank :: c :: cs⟩
      ⟨Symbol.mark :: markLeft, a,
        (b :: rightCodes) ++ Symbol.blank :: Symbol.blank :: c :: cs⟩ :=
    RunTo.ofStep moveRightOnce (step_moveRightOnce _)
  have w : RunTo walkRightToBlank
      ⟨Symbol.mark :: markLeft, a, (b :: rightCodes) ++ Symbol.blank :: Symbol.blank :: c :: cs⟩
      ⟨(b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft, Symbol.blank,
        Symbol.blank :: c :: cs⟩ :=
    walkRightToBlank_interior_run (Symbol.mark :: markLeft) (b :: rightCodes)
      (Symbol.blank :: c :: cs) a ha hpre
  have m2 : RunTo moveRightOnce
      ⟨(b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft, Symbol.blank,
        Symbol.blank :: c :: cs⟩
      ⟨Symbol.blank :: ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft),
        Symbol.blank, c :: cs⟩ :=
    RunTo.ofStep moveRightOnce (step_moveRightOnce _)
  have m3 : RunTo moveRightOnce
      ⟨Symbol.blank :: ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft),
        Symbol.blank, c :: cs⟩
      ⟨Symbol.blank :: Symbol.blank :: ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft),
        c, cs⟩ :=
    RunTo.ofStep moveRightOnce (step_moveRightOnce _)
  have hfinal : (⟨Symbol.blank :: Symbol.blank ::
        ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft), c, cs⟩ : Tape)
      = ⟨[Symbol.blank, Symbol.blank] ++ rightCodes.reverse ++ [b, a]
          ++ Symbol.mark :: markLeft, c, cs⟩ := by
    congr 1
    simp [List.reverse_cons, List.append_assoc]
  rw [← hfinal]
  exact RunTo.seq m1 (RunTo.seq w (RunTo.seq m2 m3))

/-- **`markToChoices` fixed for the cert-as-clock (skip ALL blanks).** From the head
    `mark`, step onto the head code, scan to the separator `blank`, then skip *every*
    blank (the `Kc+2` separator + consumed-index blanks) to the next index's first cell
    `c` (∉ blank). For `Kc = 0` this is the first step; for `Kc > 0` it crosses the
    consumed indices that earlier steps erased to blanks — so the layout self-composes
    across iterations. Replaces the fixed 2-blank skip with `walkRightToNonblank`. -/
def markToChoicesSkip :=
  seq moveRightOnce (seq walkRightToBlank walkRightToNonblank)

theorem markToChoicesSkip_run (a b : Symbol) (rightCodes markLeft : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol)
    (ha : a ≠ Symbol.blank) (hb : b ≠ Symbol.blank)
    (hrc : ∀ s ∈ rightCodes, s ≠ Symbol.blank) (hc : c ≠ Symbol.blank) :
    RunTo markToChoicesSkip
      ⟨markLeft, Symbol.mark,
        a :: b :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩
      ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ [b, a]
          ++ Symbol.mark :: markLeft, c, cs⟩ := by
  have hpre : ∀ s ∈ b :: rightCodes, s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | h
    · exact hb
    · exact hrc s h
  have m1 : RunTo moveRightOnce
      ⟨markLeft, Symbol.mark, a :: b :: rightCodes
        ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩
      ⟨Symbol.mark :: markLeft, a, (b :: rightCodes)
        ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩ :=
    RunTo.ofStep moveRightOnce (step_moveRightOnce _)
  have w : RunTo walkRightToBlank
      ⟨Symbol.mark :: markLeft, a, (b :: rightCodes)
        ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩
      ⟨(b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft, Symbol.blank,
        List.replicate (Kc + 1) Symbol.blank ++ c :: cs⟩ := by
    rw [show (b :: rightCodes) ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs
          = (b :: rightCodes) ++ Symbol.blank :: (List.replicate (Kc + 1) Symbol.blank ++ c :: cs)
          from by rw [List.replicate_succ]; simp [List.append_assoc]]
    exact walkRightToBlank_interior_run (Symbol.mark :: markLeft) (b :: rightCodes)
      (List.replicate (Kc + 1) Symbol.blank ++ c :: cs) a ha hpre
  have wrn : RunTo walkRightToNonblank
      ⟨(b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft, Symbol.blank,
        List.replicate (Kc + 1) Symbol.blank ++ c :: cs⟩
      ⟨List.replicate (Kc + 2) Symbol.blank
          ++ ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft), c, cs⟩ := by
    have h := walkRightToNonblank_run
      ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft) (Kc + 1) c cs hc
    simpa using h
  have hfinal : (⟨List.replicate (Kc + 2) Symbol.blank
        ++ ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft), c, cs⟩ : Tape)
      = ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ [b, a]
          ++ Symbol.mark :: markLeft, c, cs⟩ := by
    congr 1
    simp [List.reverse_cons, List.append_assoc]
  rw [← hfinal]
  exact RunTo.seq m1 (RunTo.seq w wrn)

-- ============================================================================
-- simStepCL: navigate + resolve = one step for a fixed choice list
-- ============================================================================

/-- One simulated step for a fixed choice list `cl` (`= ntm.choices q σ`): navigate
    from the head flag to the choices, then resolve+apply. -/
def simStepCL (D : Nat) (cl : List (Transition n)) := seq markToChoices (resolveApplyF D cl)

/-- **`simStepCL` correctness.** From the head flag on `code σ` (followed by the
    right codes, the separator, and the choice region `1^i 0 ++ more`),
    `simStepCL D cl` applies `cl[i]`'s tape action (the post-home apply run
    `happly` is the caller's). -/
theorem simStepCL_run (D : Nat) (cl : List (Transition n)) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (tout : Tape)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (happly : RunTo (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ [Symbol.blank, Symbol.blank]
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tout) :
    RunTo (simStepCL D cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ Symbol.blank :: Symbol.blank :: (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout := by
  obtain ⟨c, cs, hcs⟩ :
      ∃ c cs, List.replicate i Symbol.one ++ Symbol.zero :: more = c :: cs := by
    cases hh : List.replicate i Symbol.one ++ Symbol.zero :: more with
    | nil => exact absurd hh (by simp)
    | cons a as => exact ⟨a, as, rfl⟩
  have ha : (code2 σ).1 ≠ Symbol.blank := by cases σ <;> decide
  have hb : (code2 σ).2 ≠ Symbol.blank := by cases σ <;> decide
  have hcode : code σ ++ rightCodes = (code2 σ).1 :: (code2 σ).2 :: rightCodes := by
    rw [code_eq_code2]; rfl
  have hrev : (code σ).reverse = [(code2 σ).2, (code2 σ).1] := by cases σ <;> rfl
  have hmtc := markToChoices_run (code2 σ).1 (code2 σ).2 rightCodes markLeft
    (List.replicate i Symbol.one ++ Symbol.zero :: more) ha hb hrcb c cs hcs
  have hra := resolveApplyF_run D cl i σ rightCodes markLeft more c cs tout hiD hcs.symm hrcm happly
  unfold simStepCL
  -- align input: code σ ++ rightCodes ++ ... = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ ...
  rw [show code σ ++ rightCodes ++ Symbol.blank :: Symbol.blank ::
        (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ Symbol.blank :: Symbol.blank ::
        (List.replicate i Symbol.one ++ Symbol.zero :: more) from by rw [hcode]]
  -- align middle: hmtc output [b,a] = hra input (code σ).reverse
  refine RunTo.seq hmtc ?_
  rw [hrev] at hra
  exact hra

-- ============================================================================
-- σ-dispatch: read the head code, run simStepCL (ntm.choices q σ)
-- ============================================================================

/-- Return from the two read code cells back to the head flag. -/
def backToMark := seq moveLeftOnce moveLeftOnce

theorem backToMark_run (markLeft : List Symbol) (a b : Symbol) (R : List Symbol) :
    RunTo backToMark ⟨a :: Symbol.mark :: markLeft, b, R⟩ ⟨markLeft, Symbol.mark, a :: b :: R⟩ :=
  RunTo.seq (RunTo.ofStep moveLeftOnce (step_moveLeftOnce _))
    (RunTo.ofStep moveLeftOnce (step_moveLeftOnce _))

/-- A leaf of the σ-dispatch: come home, run the per-`(q,σ)` step. -/
def simStepLeaf (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) :=
  seq backToMark (simStepCL D (ntm.choices q σ))

/-- `simStep`: read the head code `code σ` (always `zero`/`one` cells) via a nested
    `dispatch_by_bit`, then run the matching `simStepLeaf` (= `simStepCL` for
    `ntm.choices q σ`). -/
def simStep (D : Nat) (ntm : EffNTM n) (q : Fin n) :=
  seq moveRightOnce
    (dispatch_by_bit
      (seq moveRightOnce
        (dispatch_by_bit (simStepLeaf D ntm q Symbol.zero) (simStepLeaf D ntm q Symbol.blank)))
      (seq moveRightOnce
        (dispatch_by_bit (simStepLeaf D ntm q Symbol.mark) (simStepLeaf D ntm q Symbol.one))))

/-- **`simStep` correctness.** From the head flag on `code σ`, `simStep D ntm q`
    runs `simStepCL D (ntm.choices q σ)` (the run of which is the caller's `hsc`). -/
theorem simStep_run (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (rightCodes markLeft cert : List Symbol) (tout : Tape)
    (hsc : RunTo (simStepCL D (ntm.choices q σ))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ Symbol.blank :: Symbol.blank :: cert⟩ tout) :
    RunTo (simStep D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ Symbol.blank :: Symbol.blank :: cert⟩ tout := by
  unfold simStep
  cases σ with
  | zero =>
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_run _ _ _ _ rfl ?_
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_run _ _ _ _ rfl ?_
      exact RunTo.seq (backToMark_run markLeft Symbol.zero Symbol.zero
        (rightCodes ++ Symbol.blank :: Symbol.blank :: cert)) hsc
  | one =>
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_run _ _ _ _ rfl ?_
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_run _ _ _ _ rfl ?_
      exact RunTo.seq (backToMark_run markLeft Symbol.one Symbol.one
        (rightCodes ++ Symbol.blank :: Symbol.blank :: cert)) hsc
  | blank =>
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_run _ _ _ _ rfl ?_
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_run _ _ _ _ rfl ?_
      exact RunTo.seq (backToMark_run markLeft Symbol.zero Symbol.one
        (rightCodes ++ Symbol.blank :: Symbol.blank :: cert)) hsc
  | mark =>
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_run _ _ _ _ rfl ?_
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_run _ _ _ _ rfl ?_
      exact RunTo.seq (backToMark_run markLeft Symbol.one Symbol.zero
        (rightCodes ++ Symbol.blank :: Symbol.blank :: cert)) hsc

/-- **`simStep` applies `(ntm.choices q σ)[i]`.** Chains `simStep_run` (σ-dispatch) ∘
    `simStepCL_run` (navigate + resolve + apply): from the head flag on `code σ` with
    choice region `1^i 0 ++ more`, `simStep D ntm q` reaches whatever
    `applyTr ((ntm.choices q σ)[i])` reaches from the head flag (the caller supplies
    `happly`, discharged by `applyTr_{stay,right,left}_run` per the move). -/
theorem simStep_applies (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (tout : Tape)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (happly : RunTo (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ [Symbol.blank, Symbol.blank]
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tout) :
    RunTo (simStep D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ Symbol.blank :: Symbol.blank :: (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout :=
  simStep_run D ntm q σ rightCodes markLeft
    (List.replicate i Symbol.one ++ Symbol.zero :: more) tout
    (simStepCL_run D (ntm.choices q σ) σ i rightCodes markLeft more tout hiD hrcb hrcm happly)

/-- **`simStep` for a `stay` transition** (concrete result): the head cell's code is
    rewritten to `code(tr.write)`, the head flag stays, the consumed index is erased
    (merged into the separator as `blank`s). -/
theorem simStep_applies_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    RunTo (simStep D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ Symbol.blank :: Symbol.blank :: (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨markLeft, Symbol.mark,
        (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ [Symbol.blank, Symbol.blank]
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
  apply simStep_applies D ntm q σ i rightCodes markLeft more _ hiD hrcb hrcm
  have hcsr : code σ ++ (rightCodes ++ [Symbol.blank, Symbol.blank]
        ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)
      = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ [Symbol.blank, Symbol.blank]
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) := by
    rw [code_eq_code2]; rfl
  have h := applyTr_stay_run markLeft
    (rightCodes ++ [Symbol.blank, Symbol.blank] ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)
    (((ntm.choices q σ).drop i).headD rejectTr) hm (code2 σ).1 (code2 σ).2
  rw [← hcsr] at h
  -- align happly's input: code σ ++ rightCodes ++ [bb] ++ replicate i blank ++ blank::more
  --   = code σ ++ (rightCodes ++ [bb] ++ replicate i blank ++ blank::more)
  rw [show code σ ++ rightCodes ++ [Symbol.blank, Symbol.blank]
        ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
      = code σ ++ (rightCodes ++ [Symbol.blank, Symbol.blank]
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by simp [List.append_assoc]]
  exact h

/-- **`simStep` for a `right` transition**: write `code(tr.write)` at the head cell
    and move the head flag one code right (the new ntm head is the next code). -/
theorem simStep_applies_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    RunTo (simStep D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ Symbol.blank :: Symbol.blank :: (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨(code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1 :: markLeft, Symbol.mark,
        rightCodes ++ [Symbol.blank, Symbol.blank]
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ := by
  apply simStep_applies D ntm q σ i rightCodes markLeft more _ hiD hrcb hrcm
  have hcsr : code σ ++ (rightCodes ++ [Symbol.blank, Symbol.blank]
        ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)
      = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ [Symbol.blank, Symbol.blank]
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) := by
    rw [code_eq_code2]; rfl
  have h := applyTr_right_run markLeft
    (rightCodes ++ [Symbol.blank, Symbol.blank] ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)
    (((ntm.choices q σ).drop i).headD rejectTr) hm (code2 σ).1 (code2 σ).2
  rw [← hcsr] at h
  rw [show code σ ++ rightCodes ++ [Symbol.blank, Symbol.blank]
        ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
      = code σ ++ (rightCodes ++ [Symbol.blank, Symbol.blank]
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by simp [List.append_assoc]]
  exact h

/-- **`simStep` for a `left` transition**: needs a left code `[u,v]` (the previous
    ntm cell, `markLeft = u :: v :: markLeft'`); writes `code(tr.write)` and moves
    the flag one code left. -/
theorem simStep_applies_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (rightCodes markLeft' more : List Symbol) (u v : Symbol)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left) :
    RunTo (simStep D ntm q)
      ⟨u :: v :: markLeft', Symbol.mark, code σ ++ rightCodes
          ++ Symbol.blank :: Symbol.blank :: (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨markLeft', Symbol.mark, v :: u
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ [Symbol.blank, Symbol.blank]
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
  apply simStep_applies D ntm q σ i rightCodes (u :: v :: markLeft') more _ hiD hrcb hrcm
  have hcsr : code σ ++ (rightCodes ++ [Symbol.blank, Symbol.blank]
        ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)
      = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ [Symbol.blank, Symbol.blank]
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) := by
    rw [code_eq_code2]; rfl
  have h := applyTr_left_run markLeft'
    (rightCodes ++ [Symbol.blank, Symbol.blank] ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)
    (((ntm.choices q σ).drop i).headD rejectTr) hm u v (code2 σ).1 (code2 σ).2
  rw [← hcsr] at h
  rw [show code σ ++ rightCodes ++ [Symbol.blank, Symbol.blank]
        ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
      = code σ ++ (rightCodes ++ [Symbol.blank, Symbol.blank]
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by simp [List.append_assoc]]
  exact h

-- ============================================================================
-- Generic n-way unary dispatch (the core of the q-dispatch)
-- ============================================================================

/-- Size of `dispatchMachines` over a length-`ℓ` list of `TM K`. -/
def dmsize (K : Nat) : Nat → Nat
  | 0      => 1
  | l + 1 => 1 + K + (1 + dmsize K l)

/-- Read a unary index `1^k 0` and run `ms[k]` (the `k`-th machine), descending a
    dispatch tree. Unlike `resolveApplyF` it does **not** erase (the unary stays —
    used for `q`, which persists across steps). -/
def dispatchMachines (K : Nat) : (ms : List (TM K)) → TM (dmsize K ms.length)
  | []      => rejectTMn 0
  | m :: ms => dispatch_by_bit m (seq moveRightOnce (dispatchMachines K ms))

/-- **Index descent for `dispatchMachines`.** Reading `1^k 0 ++ more` (`k <
    |ms|`), descend `k` levels and run `ms[k]` on the layout with the `k` ones moved
    left. -/
theorem dispatchMachines_descends (K : Nat) (dflt : TM K) :
    ∀ (k : Nat) (ms : List (TM K)) (L more : List Symbol) (c : Symbol) (cs : List Symbol)
      (tout : Tape),
      k < ms.length →
      c :: cs = List.replicate k Symbol.one ++ Symbol.zero :: more →
      RunTo ((ms.drop k).headD dflt) ⟨List.replicate k Symbol.one ++ L, Symbol.zero, more⟩ tout →
      RunTo (dispatchMachines K ms) ⟨L, c, cs⟩ tout := by
  intro k
  induction k with
  | zero =>
      intro ms L more c cs tout hk hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      cases ms with
      | nil => simp at hk
      | cons m ms' =>
          show RunTo (dispatch_by_bit m (seq moveRightOnce (dispatchMachines K ms')))
                ⟨L, Symbol.zero, more⟩ tout
          exact dispatch_zero_run _ _ _ _ rfl hrun
  | succ j ih =>
      intro ms L more c cs tout hk hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      cases ms with
      | nil => simp at hk
      | cons m ms' =>
          show RunTo (dispatch_by_bit m (seq moveRightOnce (dispatchMachines K ms')))
                ⟨L, Symbol.one, List.replicate j Symbol.one ++ Symbol.zero :: more⟩ tout
          refine dispatch_one_run _ _ _ _ rfl ?_
          have hne : List.replicate j Symbol.one ++ Symbol.zero :: more ≠ [] := by
            simp [List.append_eq_nil_iff]
          obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
          rw [hcs']
          have hrep : List.replicate j Symbol.one ++ (Symbol.one :: L)
              = List.replicate (j + 1) Symbol.one ++ L := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          have ihrun : RunTo ((ms'.drop j).headD dflt)
              ⟨List.replicate j Symbol.one ++ (Symbol.one :: L), Symbol.zero, more⟩ tout := by
            rw [hrep]; exact hrun
          refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _))
            (ih ms' (Symbol.one :: L) more c' cs' tout
              (by simp only [List.length_cons] at hk; omega) hcs'.symm ihrun)

-- ============================================================================
-- q-dispatch leaf: from the q-region (after reading q), reach the mark + run simStep
-- ============================================================================

/-- A leaf of the q-dispatch: from the q-region terminator (head on `zero`), walk
    right to the head flag, then run `simStep D ntm q`. (`q` lives in a far-left
    `q`-region, unary; the dispatch reads it, then this navigates to the mark across
    the `q`-trailing zeros and the ntm-left-codes — all non-`mark`.) -/
def qLeaf (D : Nat) (ntm : EffNTM n) (q : Fin n) := seq walkRightToMark (simStep D ntm q)

theorem qLeaf_run (D : Nat) (ntm : EffNTM n) (q : Fin n)
    (L pre rest : List Symbol) (tout : Tape)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (hsimstep : RunTo (simStep D ntm q)
        ⟨pre.reverse ++ Symbol.zero :: L, Symbol.mark, rest⟩ tout) :
    RunTo (qLeaf D ntm q) ⟨L, Symbol.zero, pre ++ Symbol.mark :: rest⟩ tout :=
  RunTo.seq
    (runBounded_to_run
      (walkRightToMark_runBounded L pre Symbol.zero rest (by decide) hpre (Nat.le_refl _)))
    hsimstep

/-- The n-way q-dispatch: read the unary state `q` and run `qLeaf D ntm q`. -/
def qDispatch (D : Nat) (ntm : EffNTM n) :=
  dispatchMachines _ ((List.finRange n).map (qLeaf D ntm))

/-- **q-dispatch descent.** Reading the q-region `1^q 0 ++ more` (`q : Fin n`),
    `qDispatch` descends to and runs `qLeaf D ntm q`. -/
theorem qDispatch_run (D : Nat) (ntm : EffNTM n) (q : Fin n) (L more : List Symbol)
    (c : Symbol) (cs : List Symbol) (tout : Tape)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero :: more)
    (hleaf : RunTo (qLeaf D ntm q)
        ⟨List.replicate q.val Symbol.one ++ L, Symbol.zero, more⟩ tout) :
    RunTo (qDispatch D ntm) ⟨L, c, cs⟩ tout := by
  have hlt : q.val < ((List.finRange n).map (qLeaf D ntm)).length := by
    simp only [List.length_map, List.length_finRange]; exact q.isLt
  refine dispatchMachines_descends _ (qLeaf D ntm q) q.val
    ((List.finRange n).map (qLeaf D ntm)) L more c cs tout
    (by simp only [List.length_map, List.length_finRange]; exact q.isLt) hcells ?_
  have he : (((List.finRange n).map (qLeaf D ntm)).drop q.val).headD (qLeaf D ntm q)
      = qLeaf D ntm q := by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hlt]
    simp [List.getElem_map, List.getElem_finRange]
  rw [he]; exact hleaf

-- ============================================================================
-- q'-write: return navigation (mark → q-region delimiter)
-- ============================================================================

/-- **q'-write return navigation.** From the head flag, walk left across the
    ntm-left-codes (all non-`blank`) to the q-region delimiter `blank`. (The
    separator `blank` is to the *right*, in the choices, so it is never hit going
    left.) Reuses the library `walkLeftToBlank_interior_run`. -/
theorem qReturn_run (ntmLeftCodes qRegion R : List Symbol)
    (hnlc : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank) :
    RunTo walkLeftToBlank
      ⟨ntmLeftCodes ++ Symbol.blank :: qRegion, Symbol.mark, R⟩
      ⟨qRegion, Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩ :=
  walkLeftToBlank_interior_run ntmLeftCodes qRegion R Symbol.mark (by decide) hnlc

-- ============================================================================
-- q'-write leaf gadget: clear cells to `zero` up to the delimiter blank
-- ============================================================================

/-- Overwrite cells with `zero`, moving right, until reading a `blank` (then halt).
    Used to clear the q-region tail after writing the new `1^q'` prefix. -/
def clearToZeroUntilBlank : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    match r with
    | Symbol.blank =>
        { nextState := MachineState.halted HaltState.accept, write := Symbol.blank, move := Direction.stay }
    | _ =>
        { nextState := MachineState.running ⟨0, by omega⟩, write := Symbol.zero, move := Direction.right }

theorem step_ctz_blank (t : Tape) (h : t.head = Symbol.blank) :
    step clearToZeroUntilBlank ⟨MachineState.running ⟨0, by omega⟩, t⟩
      = ⟨MachineState.halted HaltState.accept, t⟩ := by
  unfold step clearToZeroUntilBlank
  simp only [Tape.read, h]
  congr 1
  rw [← h]; exact Tape.write_read t

theorem step_ctz_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step clearToZeroUntilBlank ⟨MachineState.running ⟨0, by omega⟩, t⟩
      = ⟨MachineState.running ⟨0, by omega⟩, applyMove (t.write Symbol.zero) Direction.right⟩ := by
  unfold step clearToZeroUntilBlank
  cases hh : t.head with
  | blank => exact absurd hh h
  | zero => simp only [Tape.read, hh]
  | one => simp only [Tape.read, hh]
  | mark => simp only [Tape.read, hh]

theorem ctz_config (prefix_ : List Symbol) :
    ∀ (L rest : List Symbol) (h : Symbol),
      h ≠ Symbol.blank → (∀ s ∈ prefix_, s ≠ Symbol.blank) →
      steps clearToZeroUntilBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨L, h, prefix_ ++ Symbol.blank :: rest⟩⟩
          (prefix_.length + 2)
        = ⟨MachineState.halted HaltState.accept,
           ⟨List.replicate (prefix_.length + 1) Symbol.zero ++ L, Symbol.blank, rest⟩⟩ := by
  induction prefix_ with
  | nil =>
      intro L rest h hh _
      show step clearToZeroUntilBlank (step clearToZeroUntilBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨L, h, Symbol.blank :: rest⟩⟩) = _
      rw [step_ctz_nonblank ⟨L, h, Symbol.blank :: rest⟩ hh]
      have hm : applyMove ((⟨L, h, Symbol.blank :: rest⟩ : Tape).write Symbol.zero) Direction.right
          = ⟨Symbol.zero :: L, Symbol.blank, rest⟩ := by simp [applyMove, Tape.write, Tape.moveRight]
      rw [hm, step_ctz_blank ⟨Symbol.zero :: L, Symbol.blank, rest⟩ rfl]
      simp
  | cons p ps ih =>
      intro L rest h hh hpre
      rw [show (p :: ps).length + 2 = 1 + (ps.length + 2) from by simp [List.length_cons]; omega,
          steps_add]
      show steps clearToZeroUntilBlank (step clearToZeroUntilBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨L, h, p :: (ps ++ Symbol.blank :: rest)⟩⟩)
          (ps.length + 2) = _
      rw [step_ctz_nonblank ⟨L, h, p :: (ps ++ Symbol.blank :: rest)⟩ hh]
      have hm : applyMove ((⟨L, h, p :: (ps ++ Symbol.blank :: rest)⟩ : Tape).write Symbol.zero)
          Direction.right = ⟨Symbol.zero :: L, p, ps ++ Symbol.blank :: rest⟩ := by
        simp [applyMove, Tape.write, Tape.moveRight]
      rw [hm, ih (Symbol.zero :: L) rest p (hpre p (List.mem_cons_self ..))
            (fun s hs => hpre s (List.mem_cons_of_mem p hs))]
      simp [List.length_cons, List.replicate_succ', List.append_assoc]

theorem ctz_running (prefix_ : List Symbol) :
    ∀ (L rest : List Symbol) (h : Symbol) (i : Nat),
      h ≠ Symbol.blank → (∀ s ∈ prefix_, s ≠ Symbol.blank) → i < prefix_.length + 2 →
      (steps clearToZeroUntilBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨L, h, prefix_ ++ Symbol.blank :: rest⟩⟩ i).state
        = MachineState.running ⟨0, by omega⟩ := by
  induction prefix_ with
  | nil =>
      intro L rest h i hh _ hi
      rcases i with _ | _ | i
      · rfl
      · rw [steps_succ, steps_zero, step_ctz_nonblank ⟨L, h, [] ++ Symbol.blank :: rest⟩ hh]
      · simp only [List.length_nil] at hi; omega
  | cons p ps ih =>
      intro L rest h i hh hpre hi
      rcases i with _ | i
      · rfl
      · rw [show i + 1 = 1 + i from by omega, steps_add]
        show (steps clearToZeroUntilBlank (step clearToZeroUntilBlank
            ⟨MachineState.running ⟨0, by omega⟩, ⟨L, h, p :: (ps ++ Symbol.blank :: rest)⟩⟩) i).state = _
        rw [step_ctz_nonblank ⟨L, h, p :: (ps ++ Symbol.blank :: rest)⟩ hh]
        have hm : applyMove ((⟨L, h, p :: (ps ++ Symbol.blank :: rest)⟩ : Tape).write Symbol.zero)
            Direction.right = ⟨Symbol.zero :: L, p, ps ++ Symbol.blank :: rest⟩ := by
          simp [applyMove, Tape.write, Tape.moveRight]
        rw [hm]
        exact ih (Symbol.zero :: L) rest p i (hpre p (List.mem_cons_self ..))
          (fun s hs => hpre s (List.mem_cons_of_mem p hs)) (by simp only [List.length_cons] at hi; omega)

/-- `clearToZeroUntilBlank` overwrites `h ++ prefix` with `zero`s up to the
    delimiter `blank`, as a `RunTo`. -/
theorem clearToZeroUntilBlank_run (L prefix_ rest : List Symbol) (h : Symbol)
    (hh : h ≠ Symbol.blank) (hpre : ∀ s ∈ prefix_, s ≠ Symbol.blank) :
    RunTo clearToZeroUntilBlank ⟨L, h, prefix_ ++ Symbol.blank :: rest⟩
      ⟨List.replicate (prefix_.length + 1) Symbol.zero ++ L, Symbol.blank, rest⟩ :=
  ⟨prefix_.length + 2, ctz_config prefix_ L rest h hh hpre,
   fun i hi => ⟨⟨0, by omega⟩, ctz_running prefix_ L rest h i hh hpre hi⟩⟩

-- ============================================================================
-- q'-write leaf gadget: write k ones moving right
-- ============================================================================

/-- A tape with head at the first cell of `xs` (blank if `xs` is empty). -/
def headAt (L xs : List Symbol) : Tape := ⟨L, xs.headD Symbol.blank, xs.tail⟩

/-- Size of `writeOnes k`. -/
def woSize : Nat → Nat
  | 0     => 1
  | k + 1 => 1 + woSize k

/-- Write `k` ones moving right (overwriting the first `k` cells). -/
def writeOnes : (k : Nat) → TM (woSize k)
  | 0     => idTMn 0
  | k + 1 => seq (writeAndHalt Symbol.one Direction.right) (writeOnes k)

theorem writeOnes_run : ∀ (k : Nat) (L xs : List Symbol),
    k ≤ xs.length →
    RunTo (writeOnes k) (headAt L xs)
      (headAt (List.replicate k Symbol.one ++ L) (xs.drop k))
  | 0,     L, xs, _ => by
      show RunTo (idTMn 0) (headAt L xs) (headAt (List.replicate 0 Symbol.one ++ L) (xs.drop 0))
      simp only [List.replicate_zero, List.nil_append, List.drop_zero]
      exact idTMn_run 0 _
  | k + 1, L, xs, hk => by
      obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x :: xs' := by
        cases xs with
        | nil => simp at hk
        | cons x xs' => exact ⟨x, xs', rfl⟩
      have hmr : applyMove ((headAt L (x :: xs')).write Symbol.one) Direction.right
          = headAt (Symbol.one :: L) xs' := by
        cases xs' with
        | nil => simp [headAt, applyMove, Tape.write, Tape.moveRight]
        | cons y ys => simp [headAt, applyMove, Tape.write, Tape.moveRight]
      have w1 : RunTo (writeAndHalt Symbol.one Direction.right) (headAt L (x :: xs'))
          (headAt (Symbol.one :: L) xs') := by
        rw [← hmr]; exact RunTo.ofStep _ (step_writeAndHalt Symbol.one Direction.right _)
      have hih := writeOnes_run k (Symbol.one :: L) xs' (by simp only [List.length_cons] at hk; omega)
      show RunTo (seq (writeAndHalt Symbol.one Direction.right) (writeOnes k))
        (headAt L (x :: xs'))
        (headAt (List.replicate (k + 1) Symbol.one ++ L) ((x :: xs').drop (k + 1)))
      have he : headAt (List.replicate k Symbol.one ++ (Symbol.one :: L)) (xs'.drop k)
          = headAt (List.replicate (k + 1) Symbol.one ++ L) ((x :: xs').drop (k + 1)) := by
        simp only [List.drop_succ_cons]
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [← he]
      exact RunTo.seq w1 hih

/-- The thermometer q'-write: overwrite the q-region with `1^q' 0^(rest)` — write
    `q'` ones then clear the rest of the region to `zero` up to the delimiter. -/
def writeThermo (q' : Nat) := seq (writeOnes q') clearToZeroUntilBlank

theorem writeThermo_run (q' : Nat) (L oldRegion rest : List Symbol)
    (hq : q' ≤ oldRegion.length)
    (hnb : ∀ s ∈ oldRegion.drop q', s ≠ Symbol.blank)
    (hne : oldRegion.drop q' ≠ []) :
    RunTo (writeThermo q') (headAt L (oldRegion ++ Symbol.blank :: rest))
      ⟨List.replicate (oldRegion.drop q').length Symbol.zero
          ++ List.replicate q' Symbol.one ++ L, Symbol.blank, rest⟩ := by
  obtain ⟨d0, ds, hd⟩ := List.exists_cons_of_ne_nil hne
  have hw := writeOnes_run q' L (oldRegion ++ Symbol.blank :: rest)
    (by rw [List.length_append]; omega)
  rw [List.drop_append_of_le_length hq, hd] at hw
  have hc := clearToZeroUntilBlank_run (List.replicate q' Symbol.one ++ L) ds rest d0
    (hnb d0 (by rw [hd]; exact List.mem_cons_self ..))
    (fun s hs => hnb s (by rw [hd]; exact List.mem_cons_of_mem d0 hs))
  rw [show (oldRegion.drop q').length = ds.length + 1 from by rw [hd]; simp,
      List.append_assoc]
  exact RunTo.seq hw hc

/-- Like `writeThermo` but for the **accept exit**: write `mark` as the q-region's first
    cell, then zeros to the delimiter. The resulting region `mark 0^(n-1)` has first cell
    `mark` = the loop's `exit_sym`, so the next loop re-entry halt-accepts. -/
def writeMarkRegion := seq (writeAndHalt Symbol.mark Direction.right) clearToZeroUntilBlank

theorem writeMarkRegion_run (L oldRegion rest : List Symbol)
    (hnb : ∀ s ∈ oldRegion.drop 1, s ≠ Symbol.blank)
    (hne : oldRegion.drop 1 ≠ []) :
    RunTo writeMarkRegion (headAt L (oldRegion ++ Symbol.blank :: rest))
      ⟨List.replicate (oldRegion.drop 1).length Symbol.zero ++ Symbol.mark :: L,
        Symbol.blank, rest⟩ := by
  obtain ⟨a0, as, ha⟩ := List.exists_cons_of_ne_nil (show oldRegion ≠ [] from by
    intro h; rw [h] at hne; simp at hne)
  obtain ⟨b0, bs, hb⟩ := List.exists_cons_of_ne_nil (show as ≠ [] from by
    have := hne; rw [ha] at this; simpa using this)
  subst ha; subst hb
  have hw : RunTo (writeAndHalt Symbol.mark Direction.right)
      (headAt L ((a0 :: b0 :: bs) ++ Symbol.blank :: rest))
      ⟨Symbol.mark :: L, b0, bs ++ Symbol.blank :: rest⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.right)
      (step_writeAndHalt Symbol.mark Direction.right
        (headAt L ((a0 :: b0 :: bs) ++ Symbol.blank :: rest)))
    rw [show applyMove ((headAt L ((a0 :: b0 :: bs) ++ Symbol.blank :: rest)).write Symbol.mark)
          Direction.right
        = (⟨Symbol.mark :: L, b0, bs ++ Symbol.blank :: rest⟩ : Tape) from by
      simp [headAt, Tape.write, applyMove, Tape.moveRight]] at h
    exact h
  have hc := clearToZeroUntilBlank_run (Symbol.mark :: L) bs rest b0
    (hnb b0 (by simp)) (fun s hs => hnb s (by simp [hs]))
  refine RunTo.seq hw ?_
  simpa using hc

/-- Size of `walkLeftN k`. -/
def wlnSize : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + wlnSize k

/-- **Walk `k` cells left into a blank region** (the head on a blank, left list already
    empty — the implicit blanks materialise to the right). The setup machine's left-extend
    step: makes room for the initial q-region. -/
def walkLeftN : (k : Nat) → TM (wlnSize k)
  | 0     => idTMn 0
  | k + 1 => seq moveLeftOnce (walkLeftN k)

theorem walkLeftN_run : ∀ (k : Nat) (R : List Symbol),
    RunTo (walkLeftN k) ⟨[], Symbol.blank, R⟩
      ⟨[], Symbol.blank, List.replicate k Symbol.blank ++ R⟩ := by
  intro k
  induction k with
  | zero => intro R; exact idTMn_run 0 _
  | succ k ih =>
    intro R
    have m1 : RunTo moveLeftOnce ⟨[], Symbol.blank, R⟩ ⟨[], Symbol.blank, Symbol.blank :: R⟩ := by
      have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce ⟨[], Symbol.blank, R⟩)
      rw [show (⟨[], Symbol.blank, R⟩ : Tape).moveLeft = ⟨[], Symbol.blank, Symbol.blank :: R⟩ from by
        simp [Tape.moveLeft]] at h
      exact h
    have h2 := ih (Symbol.blank :: R)
    rw [show List.replicate k Symbol.blank ++ (Symbol.blank :: R)
        = List.replicate (k + 1) Symbol.blank ++ R from by
      rw [List.replicate_succ']; simp [List.append_assoc]] at h2
    exact RunTo.seq m1 h2

/-- Size of `writeZerosN k`. -/
def wznSize : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + wznSize k

/-- **Write `k` zeros rightward** (overwriting the cells under and ahead of the head). The
    zero-analog of `writeOnes`; the second half of the initial q-region `1^start 0^(n-start)`
    (which `writeThermo` can't lay over an all-blank region). -/
def writeZerosN : (k : Nat) → TM (wznSize k)
  | 0     => idTMn 0
  | k + 1 => seq (writeAndHalt Symbol.zero Direction.right) (writeZerosN k)

theorem writeZerosN_run : ∀ (k : Nat) (L xs : List Symbol),
    k ≤ xs.length →
    RunTo (writeZerosN k) (headAt L xs)
      (headAt (List.replicate k Symbol.zero ++ L) (xs.drop k))
  | 0,     L, xs, _ => by
      show RunTo (idTMn 0) (headAt L xs) (headAt (List.replicate 0 Symbol.zero ++ L) (xs.drop 0))
      simp only [List.replicate_zero, List.nil_append, List.drop_zero]
      exact idTMn_run 0 _
  | k + 1, L, xs, hk => by
      obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x :: xs' := by
        cases xs with
        | nil => simp at hk
        | cons x xs' => exact ⟨x, xs', rfl⟩
      have hmr : applyMove ((headAt L (x :: xs')).write Symbol.zero) Direction.right
          = headAt (Symbol.zero :: L) xs' := by
        cases xs' with
        | nil => simp [headAt, applyMove, Tape.write, Tape.moveRight]
        | cons y ys => simp [headAt, applyMove, Tape.write, Tape.moveRight]
      have w1 : RunTo (writeAndHalt Symbol.zero Direction.right) (headAt L (x :: xs'))
          (headAt (Symbol.zero :: L) xs') := by
        rw [← hmr]; exact RunTo.ofStep _ (step_writeAndHalt Symbol.zero Direction.right _)
      have hih := writeZerosN_run k (Symbol.zero :: L) xs' (by simp only [List.length_cons] at hk; omega)
      show RunTo (seq (writeAndHalt Symbol.zero Direction.right) (writeZerosN k))
        (headAt L (x :: xs'))
        (headAt (List.replicate (k + 1) Symbol.zero ++ L) ((x :: xs').drop (k + 1)))
      have he : headAt (List.replicate k Symbol.zero ++ (Symbol.zero :: L)) (xs'.drop k)
          = headAt (List.replicate (k + 1) Symbol.zero ++ L) ((x :: xs').drop (k + 1)) := by
        simp only [List.drop_succ_cons]
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [← he]
      exact RunTo.seq w1 hih

/-- **Write the initial q-region** `1^q 0^(n-q)` over a fresh blank region of `n+1` cells,
    leaving the `(n+1)`-th blank as the delimiter; the head ends on that delimiter. Used by
    the setup machine (`writeThermo` can't, as its `clearToZeroUntilBlank` stops at blanks). -/
def writeQInit (q : Nat) := seq (writeOnes q) (writeZerosN (n - q))

theorem writeQInit_run (q : Nat) (L rest : List Symbol) (hq : q ≤ n) :
    RunTo (@writeQInit n q) (headAt L (List.replicate (n + 1) Symbol.blank ++ rest))
      (headAt (List.replicate (n - q) Symbol.zero ++ (List.replicate q Symbol.one ++ L))
        (Symbol.blank :: rest)) := by
  have h1 := writeOnes_run q L (List.replicate (n + 1) Symbol.blank ++ rest)
    (by rw [List.length_append, List.length_replicate]; omega)
  rw [show (List.replicate (n + 1) Symbol.blank ++ rest).drop q
      = List.replicate (n + 1 - q) Symbol.blank ++ rest from by
    rw [List.drop_append_of_le_length (by rw [List.length_replicate]; omega), List.drop_replicate]] at h1
  have h2 := writeZerosN_run (n - q) (List.replicate q Symbol.one ++ L)
    (List.replicate (n + 1 - q) Symbol.blank ++ rest)
    (by rw [List.length_append, List.length_replicate]; omega)
  rw [show (List.replicate (n + 1 - q) Symbol.blank ++ rest).drop (n - q)
        = Symbol.blank :: rest from by
      rw [List.drop_append_of_le_length (by rw [List.length_replicate]; omega), List.drop_replicate,
        show n + 1 - q - (n - q) = 1 from by omega]; rfl] at h2
  exact RunTo.seq h1 h2

-- ============================================================================
-- q'-write assembly: navigate from the head flag to the q-region and rewrite it
-- ============================================================================

/-- The full q'-write: from the head flag, return to the q-region delimiter, descend
    to the region's first cell, and overwrite the region with `1^q' 0^(rest)`. -/
def qWrite (q' : Nat) :=
  seq walkLeftToBlank (seq moveLeftOnce
    (seq walkLeftToBlank (seq moveRightOnce (writeThermo q'))))

theorem qWrite_run (q' : Nat) (ntmLeftCodes qr R : List Symbol)
    (hnlc : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank)
    (hqrne : qr ≠ []) (hq : q' ≤ qr.length) (hdrop : qr.drop q' ≠ []) :
    RunTo (qWrite q')
      ⟨ntmLeftCodes ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark, R⟩
      ⟨List.replicate (qr.drop q').length Symbol.zero ++ List.replicate q' Symbol.one
          ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩ := by
  obtain ⟨e0, es, hqrev⟩ := List.exists_cons_of_ne_nil
    (show qr.reverse ≠ [] by simp [hqrne])
  obtain ⟨c0, cs, hqrc⟩ := List.exists_cons_of_ne_nil hqrne
  have he0 : e0 ≠ Symbol.blank := hqr e0 (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_self ..)
  have hes : ∀ s ∈ es, s ≠ Symbol.blank :=
    fun s hs => hqr s (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_of_mem e0 hs)
  have hqr_eq : es.reverse ++ [e0] = qr := by
    rw [← List.reverse_cons, ← hqrev, List.reverse_reverse]
  -- step 1: return to the delimiter (the q-region + its explicit left-boundary blank)
  have s1 := qReturn_run ntmLeftCodes (qr.reverse ++ [Symbol.blank]) R hnlc
  -- step 2: move left into the region
  have s2 : RunTo moveLeftOnce
      ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩ := by
    rw [hqrev]
    have h := RunTo.ofStep moveLeftOnce
      (step_moveLeftOnce ⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank,
        ntmLeftCodes.reverse ++ Symbol.mark :: R⟩)
    rw [show (⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank,
          ntmLeftCodes.reverse ++ Symbol.mark :: R⟩ : Tape).moveLeft
        = ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
        from by simp [Tape.moveLeft]] at h
    exact h
  -- step 3: walk to the region's explicit left boundary (interior walk)
  have s3 : RunTo walkLeftToBlank
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩ := by
    have h := walkLeftToBlank_interior_run es []
      (Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)) e0 he0 hes
    rw [show es.reverse ++ e0 :: Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)
        = qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R) from by
      rw [← hqr_eq]; simp [List.append_assoc]] at h
    exact h
  -- step 4: move right onto the first cell
  have s4 : RunTo moveRightOnce
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R))) := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩)
    rw [show (⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
        : Tape).moveRight
        = headAt [Symbol.blank] (qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R))
        from by rw [hqrc]; simp [Tape.moveRight, headAt]] at h
    exact h
  -- step 5: write the new thermometer
  have s5 := writeThermo_run q' [Symbol.blank] qr (ntmLeftCodes.reverse ++ Symbol.mark :: R)
    hq (fun s hs => hqr s (List.mem_of_mem_drop hs)) hdrop
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 s5)))

/-- The **accept-exit** q-write: identical navigation to `qWrite`, but overwrite the
    q-region with `mark 0^(n-1)` (first cell `mark` = `exit_sym`) instead of a thermometer.
    Used at the resolution leaf when `tr.nextState = halted accept`. -/
def qWriteAccept :=
  seq walkLeftToBlank (seq moveLeftOnce
    (seq walkLeftToBlank (seq moveRightOnce writeMarkRegion)))

theorem qWriteAccept_run (ntmLeftCodes qr R : List Symbol)
    (hnlc : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank)
    (hqr2 : qr.drop 1 ≠ []) :
    RunTo qWriteAccept
      ⟨ntmLeftCodes ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark, R⟩
      ⟨List.replicate (qr.drop 1).length Symbol.zero ++ Symbol.mark :: [Symbol.blank],
        Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩ := by
  have hqrne : qr ≠ [] := by intro h; rw [h] at hqr2; simp at hqr2
  obtain ⟨e0, es, hqrev⟩ := List.exists_cons_of_ne_nil
    (show qr.reverse ≠ [] by simp [hqrne])
  obtain ⟨c0, cs, hqrc⟩ := List.exists_cons_of_ne_nil hqrne
  have he0 : e0 ≠ Symbol.blank := hqr e0 (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_self ..)
  have hes : ∀ s ∈ es, s ≠ Symbol.blank :=
    fun s hs => hqr s (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_of_mem e0 hs)
  have hqr_eq : es.reverse ++ [e0] = qr := by
    rw [← List.reverse_cons, ← hqrev, List.reverse_reverse]
  have s1 := qReturn_run ntmLeftCodes (qr.reverse ++ [Symbol.blank]) R hnlc
  have s2 : RunTo moveLeftOnce
      ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩ := by
    rw [hqrev]
    have h := RunTo.ofStep moveLeftOnce
      (step_moveLeftOnce ⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank,
        ntmLeftCodes.reverse ++ Symbol.mark :: R⟩)
    rw [show (⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank,
          ntmLeftCodes.reverse ++ Symbol.mark :: R⟩ : Tape).moveLeft
        = ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
        from by simp [Tape.moveLeft]] at h
    exact h
  have s3 : RunTo walkLeftToBlank
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩ := by
    have h := walkLeftToBlank_interior_run es []
      (Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)) e0 he0 hes
    rw [show es.reverse ++ e0 :: Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)
        = qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R) from by
      rw [← hqr_eq]; simp [List.append_assoc]] at h
    exact h
  have s4 : RunTo moveRightOnce
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R))) := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩)
    rw [show (⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
        : Tape).moveRight
        = headAt [Symbol.blank] (qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R))
        from by rw [hqrc]; simp [Tape.moveRight, headAt]] at h
    exact h
  have s5 := writeMarkRegion_run [Symbol.blank] qr (ntmLeftCodes.reverse ++ Symbol.mark :: R)
    (fun s hs => hqr s (List.mem_of_mem_drop hs)) hqr2
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 s5)))

-- ============================================================================
-- contApplyQ: apply the tape action AND write the next state q'
-- ============================================================================

/-- `contApply` extended with the q'-write: after erasing the index, walking home,
    and applying `tr`'s tape action, navigate back to the q-region and rewrite it to
    `1^q'`. Used at the resolution leaf when `tr.nextState` is a *running* state `q'`. -/
def contApplyQ (tr : Transition n) (q' : Nat) := seq (contApply tr) (qWrite q')

/-- **`contApplyQ` correctness.** Chains `contApply_run` (erase · home · apply, giving
    the post-apply tape `tmid`) with `qWrite q'` (navigate back to the q-region and
    rewrite), both supplied by the caller (layout-specific). -/
theorem contApplyQ_run (tr : Transition n) (q' : Nat)
    (pre rest more : List Symbol) (tmid tout : Tape)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (happly : RunTo (applyTr tr)
        ⟨rest, Symbol.mark, pre.reverse ++ Symbol.blank :: more⟩ tmid)
    (hqwrite : RunTo (qWrite q') tmid tout) :
    RunTo (contApplyQ tr q') ⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩ tout :=
  RunTo.seq (contApply_run tr pre rest more tmid hpre happly) hqwrite

/-- **Accept-leaf correctness.** Like `contApplyQ_run` but the q-region is rewritten with
    the `mark`-region (`qWriteAccept`) instead of a thermometer — used when
    `tr.nextState = halted accept`. -/
theorem contApplyAccept_run (tr : Transition n)
    (pre rest more : List Symbol) (tmid tout : Tape)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (happly : RunTo (applyTr tr)
        ⟨rest, Symbol.mark, pre.reverse ++ Symbol.blank :: more⟩ tmid)
    (hawrite : RunTo qWriteAccept tmid tout) :
    RunTo (seq (contApply tr) qWriteAccept) ⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩ tout :=
  RunTo.seq (contApply_run tr pre rest more tmid hpre happly) hawrite

-- ============================================================================
-- resolveApplyFQ: the resolution machine with the q'-write integrated
-- ============================================================================

/-- Size of a resolution leaf, by the next state: a *running* state `q'` uses the
    full `contApplyQ` (apply + q'-write); a *halted* state uses a 1-state halter. -/
def leafSizeOf (ns : MachineState n) : Nat :=
  match ns with
  | MachineState.running q' => 18 + (1 + (1 + (1 + (1 + (woSize q'.val + 1)))))
  | MachineState.halted HaltState.accept => 18 + (1 + (1 + (1 + (1 + 2))))
  | MachineState.halted HaltState.reject => 1

/-- The resolution leaf for a transition `tr`, branching on `tr.nextState` (passed
    explicitly as `ns` so the dependent size reduces on a constructor): running `q'`
    ⇒ apply + write `q'` (`contApplyQ`); halted-accept ⇒ apply + write the `mark`-region
    (`qWriteAccept`) so the next loop re-entry exits-accept; halted-reject ⇒ halt-reject. -/
def contApplyLeafOf (tr : Transition n) (ns : MachineState n) : TM (leafSizeOf ns) :=
  match ns with
  | MachineState.running q' => contApplyQ tr q'.val
  | MachineState.halted HaltState.accept => seq (contApply tr) qWriteAccept
  | MachineState.halted HaltState.reject => rejectTMn 0

/-- Size of `resolveApplyFQ D cl` — structure-dependent (the leaf size varies with
    `cl[i].nextState`); `dispatch_by_bit : TM (1+n_zero+n_one)` permits unequal branches. -/
def rsizeQ : Nat → List (Transition n) → Nat
  | 0,     _  => 1
  | D + 1, cl => 1 + leafSizeOf (cl.headD rejectTr).nextState + (1 + rsizeQ D cl.tail)

/-- The resolution machine with the q'-write integrated: identical descent to
    `resolveApplyF`, but each leaf is `contApplyLeafOf` (apply + write next state /
    halt) instead of the bare `contApply`. -/
def resolveApplyFQ : (D : Nat) → (cl : List (Transition n)) → TM (rsizeQ D cl)
  | 0,     _  => rejectTMn 0
  | D + 1, cl => dispatch_by_bit
                   (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
                   (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D cl.tail))

/-- **Index descent (Q-version).** Mirrors `resolveApplyF_descends`: descend `i`
    levels (erasing ones), then run the `i`-th leaf `contApplyLeafOf cl[i]`. -/
theorem resolveApplyFQ_descends :
    ∀ (i D : Nat) (cl : List (Transition n)) (L more : List Symbol)
      (c : Symbol) (cs : List Symbol) (tout : Tape),
      i < D →
      c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more →
      RunTo (contApplyLeafOf ((cl.drop i).headD rejectTr) ((cl.drop i).headD rejectTr).nextState)
        ⟨List.replicate i Symbol.blank ++ L, Symbol.zero, more⟩ tout →
      RunTo (resolveApplyFQ D cl) ⟨L, c, cs⟩ tout := by
  intro i
  induction i with
  | zero =>
      intro D cl L more c cs tout hiD hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunTo (dispatch_by_bit
              (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
            ⟨L, Symbol.zero, more⟩ tout
      exact dispatch_zero_run _ _ _ _ rfl hrun
  | succ k ih =>
      intro D cl L more c cs tout hiD hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunTo (dispatch_by_bit
              (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
            ⟨L, Symbol.one, List.replicate k Symbol.one ++ Symbol.zero :: more⟩ tout
      refine dispatch_one_run _ _ _ _ rfl ?_
      have hne : List.replicate k Symbol.one ++ Symbol.zero :: more ≠ [] := by
        simp [List.append_eq_nil_iff]
      obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
      rw [hcs']
      have hdrop : cl.tail.drop k = cl.drop (k + 1) := by
        cases cl with
        | nil => simp
        | cons a cl'' => rfl
      have hrep : List.replicate k Symbol.blank ++ (Symbol.blank :: L)
          = List.replicate (k + 1) Symbol.blank ++ L := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have ihrun : RunTo (contApplyLeafOf ((cl.tail.drop k).headD rejectTr)
            ((cl.tail.drop k).headD rejectTr).nextState)
          ⟨List.replicate k Symbol.blank ++ (Symbol.blank :: L), Symbol.zero, more⟩ tout := by
        rw [hdrop, hrep]; exact hrun
      have hih := ih D' cl.tail (Symbol.blank :: L) more c' cs' tout (by omega) hcs'.symm ihrun
      refine RunTo.seq (RunTo.ofStep (writeAndHalt Symbol.blank Direction.right)
        (step_writeAndHalt Symbol.blank Direction.right _)) ?_
      exact hih

/-- **`resolveApplyFQ` correctness (running case).** Like `resolveApplyF_run`, but the
    resolved transition `cl[i]` has a *running* next state `q'`, so the leaf applies
    `cl[i]`'s tape action (`happly`, giving `tmid`) AND writes `q'` (`hqwrite`). -/
theorem resolveApplyFQ_run (D : Nat) (cl : List (Transition n)) (i : Nat) (σ : Symbol)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (c : Symbol) (cs : List Symbol)
    (q' : Fin n) (tmid tout : Tape)
    (hiD : i < D)
    (hcells : c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more)
    (hright : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.running q')
    (happly : RunTo (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid)
    (hqwrite : RunTo (qWrite q'.val) tmid tout) :
    RunTo (resolveApplyFQ D cl)
      ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
          ++ Symbol.mark :: markLeft, c, cs⟩ tout := by
  refine resolveApplyFQ_descends i D cl
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft) more c cs tout hiD hcells ?_
  rw [hns]
  have hpre : ∀ s ∈ List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
      ++ rightCodes.reverse ++ (code σ).reverse, s ≠ Symbol.mark := by
    intro s hs heq; subst heq
    simp only [List.mem_append, List.mem_reverse] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact absurd (List.eq_of_mem_replicate hs) (by decide)
    · exact absurd (List.eq_of_mem_replicate hs) (by decide)
    · exact hright Symbol.mark hs rfl
    · exact code_ne_mark σ hs
  have hprerev : (List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
      ++ rightCodes.reverse ++ (code σ).reverse).reverse
      = code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank := by
    simp only [List.reverse_append, List.reverse_reverse, List.reverse_replicate, List.append_assoc]
  have htape : List.replicate i Symbol.blank ++ (List.replicate (Kc + 2) Symbol.blank
        ++ rightCodes.reverse ++ (code σ).reverse ++ Symbol.mark :: markLeft)
      = (List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
          ++ rightCodes.reverse ++ (code σ).reverse) ++ Symbol.mark :: markLeft := by
    simp only [List.append_assoc]
  rw [htape]
  refine contApplyQ_run _ q'.val _ markLeft more tmid tout hpre ?_ hqwrite
  rw [hprerev]
  exact happly

/-- **`resolveApplyFQ` correctness (accept case).** Like `resolveApplyFQ_run`, but the
    resolved transition has `nextState = halted accept`, so the leaf applies the tape
    action AND writes the `mark`-region (`qWriteAccept`). -/
theorem resolveApplyFQ_accept_run (D : Nat) (cl : List (Transition n)) (i : Nat) (σ : Symbol)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (c : Symbol) (cs : List Symbol)
    (tmid tout : Tape)
    (hiD : i < D)
    (hcells : c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more)
    (hright : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (happly : RunTo (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid)
    (hawrite : RunTo qWriteAccept tmid tout) :
    RunTo (resolveApplyFQ D cl)
      ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
          ++ Symbol.mark :: markLeft, c, cs⟩ tout := by
  refine resolveApplyFQ_descends i D cl
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft) more c cs tout hiD hcells ?_
  rw [hns]
  have hpre : ∀ s ∈ List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
      ++ rightCodes.reverse ++ (code σ).reverse, s ≠ Symbol.mark := by
    intro s hs heq; subst heq
    simp only [List.mem_append, List.mem_reverse] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact absurd (List.eq_of_mem_replicate hs) (by decide)
    · exact absurd (List.eq_of_mem_replicate hs) (by decide)
    · exact hright Symbol.mark hs rfl
    · exact code_ne_mark σ hs
  have hprerev : (List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
      ++ rightCodes.reverse ++ (code σ).reverse).reverse
      = code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank := by
    simp only [List.reverse_append, List.reverse_reverse, List.reverse_replicate, List.append_assoc]
  have htape : List.replicate i Symbol.blank ++ (List.replicate (Kc + 2) Symbol.blank
        ++ rightCodes.reverse ++ (code σ).reverse ++ Symbol.mark :: markLeft)
      = (List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
          ++ rightCodes.reverse ++ (code σ).reverse) ++ Symbol.mark :: markLeft := by
    simp only [List.append_assoc]
  rw [htape]
  refine contApplyAccept_run _ _ markLeft more tmid tout hpre ?_ hawrite
  rw [hprerev]
  exact happly

-- ============================================================================
-- simStepQ: σ-dispatch + resolve + apply + q'-write (the full simulation step)
-- ============================================================================

/-- `simStepCL` with the q'-write integrated (uses `resolveApplyFQ`); the cert-as-clock
    `markToChoicesSkip` skips all the consumed-index blanks to the next index. -/
def simStepCLQ (D : Nat) (cl : List (Transition n)) := seq markToChoicesSkip (resolveApplyFQ D cl)

/-- **`simStepCLQ` correctness (running case).** Mirrors `simStepCL_run` but the leaf
    also writes the running next state `q'` (caller supplies `happly` → `tmid` and the
    q'-write `hqwrite` → `tout`); `Kc` = the accumulated consumed-index blanks in the
    separator (`Kc = 0` on the first step). -/
theorem simStepCLQ_run (D : Nat) (cl : List (Transition n)) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (q' : Fin n) (tmid tout : Tape)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.running q')
    (happly : RunTo (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid)
    (hqwrite : RunTo (qWrite q'.val) tmid tout) :
    RunTo (simStepCLQ D cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout := by
  obtain ⟨c, cs, hcs⟩ :
      ∃ c cs, List.replicate i Symbol.one ++ Symbol.zero :: more = c :: cs := by
    cases hh : List.replicate i Symbol.one ++ Symbol.zero :: more with
    | nil => exact absurd hh (by simp)
    | cons a as => exact ⟨a, as, rfl⟩
  have ha : (code2 σ).1 ≠ Symbol.blank := by cases σ <;> decide
  have hb : (code2 σ).2 ≠ Symbol.blank := by cases σ <;> decide
  have hc : c ≠ Symbol.blank := by
    have hcs' := hcs
    cases i with
    | zero => simp only [List.replicate_zero, List.nil_append] at hcs'
              injection hcs' with h _; rw [← h]; decide
    | succ i' => rw [List.replicate_succ, List.cons_append] at hcs'
                 injection hcs' with h _; rw [← h]; decide
  have hcode : code σ ++ rightCodes = (code2 σ).1 :: (code2 σ).2 :: rightCodes := by
    rw [code_eq_code2]; rfl
  have hrev : (code σ).reverse = [(code2 σ).2, (code2 σ).1] := by cases σ <;> rfl
  have hmtc := markToChoicesSkip_run (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc c cs
    ha hb hrcb hc
  have hra := resolveApplyFQ_run D cl i σ rightCodes markLeft more Kc c cs q' tmid tout
    hiD hcs.symm hrcm hns happly hqwrite
  unfold simStepCLQ
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more) from by rw [hcode]]
  rw [hcs]
  refine RunTo.seq hmtc ?_
  rw [hrev] at hra
  exact hra

/-- **`simStepCLQ` correctness (accept case).** Mirror of `simStepCLQ_run` for a resolved
    transition with `nextState = halted accept` — the leaf applies the tape action then
    writes the `mark`-region (`hawrite`). -/
theorem simStepCLQ_accept_run (D : Nat) (cl : List (Transition n)) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (tmid tout : Tape)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (happly : RunTo (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid)
    (hawrite : RunTo qWriteAccept tmid tout) :
    RunTo (simStepCLQ D cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout := by
  obtain ⟨c, cs, hcs⟩ :
      ∃ c cs, List.replicate i Symbol.one ++ Symbol.zero :: more = c :: cs := by
    cases hh : List.replicate i Symbol.one ++ Symbol.zero :: more with
    | nil => exact absurd hh (by simp)
    | cons a as => exact ⟨a, as, rfl⟩
  have ha : (code2 σ).1 ≠ Symbol.blank := by cases σ <;> decide
  have hb : (code2 σ).2 ≠ Symbol.blank := by cases σ <;> decide
  have hc : c ≠ Symbol.blank := by
    have hcs' := hcs
    cases i with
    | zero => simp only [List.replicate_zero, List.nil_append] at hcs'
              injection hcs' with h _; rw [← h]; decide
    | succ i' => rw [List.replicate_succ, List.cons_append] at hcs'
                 injection hcs' with h _; rw [← h]; decide
  have hcode : code σ ++ rightCodes = (code2 σ).1 :: (code2 σ).2 :: rightCodes := by
    rw [code_eq_code2]; rfl
  have hrev : (code σ).reverse = [(code2 σ).2, (code2 σ).1] := by cases σ <;> rfl
  have hmtc := markToChoicesSkip_run (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc c cs
    ha hb hrcb hc
  have hra := resolveApplyFQ_accept_run D cl i σ rightCodes markLeft more Kc c cs tmid tout
    hiD hcs.symm hrcm hns happly hawrite
  unfold simStepCLQ
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more) from by rw [hcode]]
  rw [hcs]
  refine RunTo.seq hmtc ?_
  rw [hrev] at hra
  exact hra

/-- A leaf of the σ-dispatch (q'-variant). -/
def simStepLeafQ (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) :=
  seq backToMark (simStepCLQ D (ntm.choices q σ))

/-- `simStep` with the q'-write integrated. -/
def simStepQ (D : Nat) (ntm : EffNTM n) (q : Fin n) :=
  seq moveRightOnce
    (dispatch_by_bit
      (seq moveRightOnce
        (dispatch_by_bit (simStepLeafQ D ntm q Symbol.zero) (simStepLeafQ D ntm q Symbol.blank)))
      (seq moveRightOnce
        (dispatch_by_bit (simStepLeafQ D ntm q Symbol.mark) (simStepLeafQ D ntm q Symbol.one))))

/-- **`simStepQ` correctness** — identical σ-dispatch to `simStep_run`, calling the
    caller's `simStepCLQ` run. -/
theorem simStepQ_run (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (rightCodes markLeft cert : List Symbol) (Kc : Nat) (tout : Tape)
    (hsc : RunTo (simStepCLQ D (ntm.choices q σ))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ tout) :
    RunTo (simStepQ D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
        ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ tout := by
  unfold simStepQ
  cases σ with
  | zero =>
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_run _ _ _ _ rfl ?_
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_run _ _ _ _ rfl ?_
      exact RunTo.seq (backToMark_run markLeft Symbol.zero Symbol.zero
        (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc
  | one =>
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_run _ _ _ _ rfl ?_
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_run _ _ _ _ rfl ?_
      exact RunTo.seq (backToMark_run markLeft Symbol.one Symbol.one
        (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc
  | blank =>
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_run _ _ _ _ rfl ?_
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_run _ _ _ _ rfl ?_
      exact RunTo.seq (backToMark_run markLeft Symbol.zero Symbol.one
        (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc
  | mark =>
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_run _ _ _ _ rfl ?_
      refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_run _ _ _ _ rfl ?_
      exact RunTo.seq (backToMark_run markLeft Symbol.one Symbol.zero
        (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc

/-- **`simStepQ` applies `(ntm.choices q σ)[i]` AND writes its (running) next state.**
    Chains `simStepQ_run` ∘ `simStepCLQ_run`. The caller supplies `happly` (the apply
    on the post-home tape, giving `tmid`) and `hqwrite` (the q'-write, giving `tout`). -/
theorem simStepQ_applies (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (q' : Fin n) (tmid tout : Tape)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (happly : RunTo (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid)
    (hqwrite : RunTo (qWrite q'.val) tmid tout) :
    RunTo (simStepQ D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout :=
  simStepQ_run D ntm q σ rightCodes markLeft
    (List.replicate i Symbol.one ++ Symbol.zero :: more) Kc tout
    (simStepCLQ_run D (ntm.choices q σ) σ i rightCodes markLeft more Kc q' tmid tout
      hiD hrcb hrcm hns happly hqwrite)

/-- **`simStepQ` applies `(ntm.choices q σ)[i]` AND writes the `mark`-region (accept case).**
    Chains `simStepQ_run` (parametric) ∘ `simStepCLQ_accept_run`. -/
theorem simStepQ_accept_applies (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (tmid tout : Tape)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (happly : RunTo (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid)
    (hawrite : RunTo qWriteAccept tmid tout) :
    RunTo (simStepQ D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout :=
  simStepQ_run D ntm q σ rightCodes markLeft
    (List.replicate i Symbol.one ++ Symbol.zero :: more) Kc tout
    (simStepCLQ_accept_run D (ntm.choices q σ) σ i rightCodes markLeft more Kc tmid tout
      hiD hrcb hrcm hns happly hawrite)

-- ============================================================================
-- qDispatchQ: read q, navigate to the flag, run the full step (the loop body)
-- ============================================================================

/-- One full simulation step: walk right from the q-region to the head flag, then run
    `simStepQ` (read σ, resolve, apply, write q'). The q'-variant of `qLeaf`. -/
def qLeafQ (D : Nat) (ntm : EffNTM n) (q : Fin n) := seq walkRightToMark (simStepQ D ntm q)

theorem qLeafQ_run (D : Nat) (ntm : EffNTM n) (q : Fin n)
    (L pre rest : List Symbol) (tout : Tape)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (hsimstep : RunTo (simStepQ D ntm q)
        ⟨pre.reverse ++ Symbol.zero :: L, Symbol.mark, rest⟩ tout) :
    RunTo (qLeafQ D ntm q) ⟨L, Symbol.zero, pre ++ Symbol.mark :: rest⟩ tout :=
  RunTo.seq
    (runBounded_to_run
      (walkRightToMark_runBounded L pre Symbol.zero rest (by decide) hpre (Nat.le_refl _)))
    hsimstep

/-- The n-way q-dispatch with the q'-write integrated, built as a **size-bundled
    recursive tree** over the state list (the leaf `qLeafQ D ntm q` has a `q`-dependent
    size — `simStepQ` varies with `ntm.choices q σ` — so a uniform `.map` is ill-typed;
    `dispatch_by_bit : TM (1+n_zero+n_one)` permits the unequal branches). -/
def qDispatchQB (D : Nat) (ntm : EffNTM n) : List (Fin n) → (k : Nat) × TM k
  | []      => ⟨_, rejectTMn 0⟩
  | q :: qs => ⟨_, dispatch_by_bit (qLeafQ D ntm q)
                     (seq moveRightOnce (qDispatchQB D ntm qs).2)⟩

/-- Descent for `qDispatchQB`: reading `1^k 0 ++ more` (`k < |qs|`), descend `k` levels
    and run the `k`-th state's leaf `qLeafQ D ntm qs[k]`. Mirrors
    `dispatchMachines_descends`. -/
theorem qDispatchQB_descends (D : Nat) (ntm : EffNTM n) (dq : Fin n) :
    ∀ (k : Nat) (qs : List (Fin n)) (L more : List Symbol) (c : Symbol) (cs : List Symbol)
      (tout : Tape),
      k < qs.length →
      c :: cs = List.replicate k Symbol.one ++ Symbol.zero :: more →
      RunTo (qLeafQ D ntm ((qs.drop k).headD dq))
        ⟨List.replicate k Symbol.one ++ L, Symbol.zero, more⟩ tout →
      RunTo (qDispatchQB D ntm qs).2 ⟨L, c, cs⟩ tout := by
  intro k
  induction k with
  | zero =>
      intro qs L more c cs tout hk hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunTo (dispatch_by_bit (qLeafQ D ntm q)
                (seq moveRightOnce (qDispatchQB D ntm qs').2)) ⟨L, Symbol.zero, more⟩ tout
          exact dispatch_zero_run _ _ _ _ rfl hrun
  | succ j ih =>
      intro qs L more c cs tout hk hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunTo (dispatch_by_bit (qLeafQ D ntm q)
                (seq moveRightOnce (qDispatchQB D ntm qs').2))
                ⟨L, Symbol.one, List.replicate j Symbol.one ++ Symbol.zero :: more⟩ tout
          refine dispatch_one_run _ _ _ _ rfl ?_
          have hne : List.replicate j Symbol.one ++ Symbol.zero :: more ≠ [] := by
            simp [List.append_eq_nil_iff]
          obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
          rw [hcs']
          have hrep : List.replicate j Symbol.one ++ (Symbol.one :: L)
              = List.replicate (j + 1) Symbol.one ++ L := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          have ihrun : RunTo (qLeafQ D ntm ((qs'.drop j).headD dq))
              ⟨List.replicate j Symbol.one ++ (Symbol.one :: L), Symbol.zero, more⟩ tout := by
            rw [hrep]; exact hrun
          refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _))
            (ih qs' (Symbol.one :: L) more c' cs' tout
              (by simp only [List.length_cons] at hk; omega) hcs'.symm ihrun)

/-- The n-way q-dispatch with the q'-write integrated. -/
def qDispatchQ (D : Nat) (ntm : EffNTM n) := (qDispatchQB D ntm (List.finRange n)).2

theorem qDispatchQ_run (D : Nat) (ntm : EffNTM n) (q : Fin n) (L more : List Symbol)
    (c : Symbol) (cs : List Symbol) (tout : Tape)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero :: more)
    (hleaf : RunTo (qLeafQ D ntm q)
        ⟨List.replicate q.val Symbol.one ++ L, Symbol.zero, more⟩ tout) :
    RunTo (qDispatchQ D ntm) ⟨L, c, cs⟩ tout := by
  have hlt : q.val < (List.finRange n).length := by
    simp only [List.length_finRange]; exact q.isLt
  refine qDispatchQB_descends D ntm q q.val (List.finRange n) L more c cs tout
    (by simp only [List.length_finRange]; exact q.isLt) hcells ?_
  have he : ((List.finRange n).drop q.val).headD q = q := by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hlt]
    simp [List.getElem_finRange]
  rw [he]; exact hleaf

-- ============================================================================
-- toQRegionStart: return from the delimiter to the q-region's first cell
-- ============================================================================

/-- After a step's q'-write the head is on the q-region delimiter with the (new)
    q-region to its left (`qr.reverse`) and an explicit left-boundary `blank`. This
    descends into the region to its first cell, ready for the next `qDispatchQ`. -/
def toQRegionStart := seq moveLeftOnce (seq walkLeftToBlank moveRightOnce)

theorem toQRegionStart_run (qr R : List Symbol)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hne : qr ≠ []) :
    RunTo toQRegionStart ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, R⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: R)) := by
  obtain ⟨e0, es, hqrev⟩ := List.exists_cons_of_ne_nil
    (show qr.reverse ≠ [] by simp [hne])
  obtain ⟨c0, cs, hqrc⟩ := List.exists_cons_of_ne_nil hne
  have he0 : e0 ≠ Symbol.blank := hqr e0 (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_self ..)
  have hes : ∀ s ∈ es, s ≠ Symbol.blank :=
    fun s hs => hqr s (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_of_mem e0 hs)
  have hqr_eq : es.reverse ++ [e0] = qr := by
    rw [← List.reverse_cons, ← hqrev, List.reverse_reverse]
  have s1 : RunTo moveLeftOnce ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, R⟩
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: R⟩ := by
    rw [hqrev]
    have h := RunTo.ofStep moveLeftOnce
      (step_moveLeftOnce ⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank, R⟩)
    rw [show (⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank, R⟩ : Tape).moveLeft
        = ⟨es ++ [Symbol.blank], e0, Symbol.blank :: R⟩ from by simp [Tape.moveLeft]] at h
    exact h
  have s2 : RunTo walkLeftToBlank ⟨es ++ [Symbol.blank], e0, Symbol.blank :: R⟩
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩ := by
    have h := walkLeftToBlank_interior_run es [] (Symbol.blank :: R) e0 he0 hes
    rw [show es.reverse ++ e0 :: Symbol.blank :: R = qr ++ Symbol.blank :: R from by
      rw [← hqr_eq]; simp [List.append_assoc]] at h
    exact h
  have s3 : RunTo moveRightOnce ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: R)) := by
    have h := RunTo.ofStep moveRightOnce
      (step_moveRightOnce ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩)
    rw [show (⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩ : Tape).moveRight
        = headAt [Symbol.blank] (qr ++ Symbol.blank :: R) from by
      rw [hqrc]; simp [Tape.moveRight, headAt]] at h
    exact h
  exact RunTo.seq s1 (RunTo.seq s2 s3)

/-- Variant of `toQRegionStart_run` for an **implicit** left boundary (`qr.reverse` with
    no explicit `[blank]` — the boundary blank is materialised by `walkLeftToBlank`). Used
    by the setup machine after `writeQInit` (whose output has the thermometer to the left
    and only the implicit blank beyond). -/
theorem toQRegionStart_run' (qr R : List Symbol)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hne : qr ≠ []) :
    RunTo toQRegionStart ⟨qr.reverse, Symbol.blank, R⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: R)) := by
  obtain ⟨e0, es, hqrev⟩ := List.exists_cons_of_ne_nil
    (show qr.reverse ≠ [] by simp [hne])
  obtain ⟨c0, cs, hqrc⟩ := List.exists_cons_of_ne_nil hne
  have he0 : e0 ≠ Symbol.blank := hqr e0 (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_self ..)
  have hes : ∀ s ∈ es, s ≠ Symbol.blank :=
    fun s hs => hqr s (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_of_mem e0 hs)
  have hqr_eq : es.reverse ++ [e0] = qr := by
    rw [← List.reverse_cons, ← hqrev, List.reverse_reverse]
  have s1 : RunTo moveLeftOnce ⟨qr.reverse, Symbol.blank, R⟩ ⟨es, e0, Symbol.blank :: R⟩ := by
    rw [hqrev]
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce ⟨e0 :: es, Symbol.blank, R⟩)
    rw [show (⟨e0 :: es, Symbol.blank, R⟩ : Tape).moveLeft = ⟨es, e0, Symbol.blank :: R⟩ from by
      simp [Tape.moveLeft]] at h
    exact h
  have s2 : RunTo walkLeftToBlank ⟨es, e0, Symbol.blank :: R⟩
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩ := by
    have h := runBounded_to_run
      (walkLeftToBlank_runBounded es (Symbol.blank :: R) e0 he0 hes (Nat.le_refl _))
    rw [show es.reverse ++ [e0] ++ (Symbol.blank :: R) = qr ++ Symbol.blank :: R from by
      rw [hqr_eq]] at h
    exact h
  have s3 : RunTo moveRightOnce ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: R)) := by
    have h := RunTo.ofStep moveRightOnce
      (step_moveRightOnce ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩)
    rw [show (⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩ : Tape).moveRight
        = headAt [Symbol.blank] (qr ++ Symbol.blank :: R) from by
      rw [hqrc]; simp [Tape.moveRight, headAt]] at h
    exact h
  exact RunTo.seq s1 (RunTo.seq s2 s3)

-- ============================================================================
-- driverBody: one full loop iteration (read q · step · write q' · return)
-- ============================================================================

/-- One full loop iteration: run the q-dispatch (read `q`, step, write `q'`), then
    return to the new q-region's first cell. The driver loops this body. -/
def driverBody (D : Nat) (ntm : EffNTM n) := seq (qDispatchQ D ntm) toQRegionStart

/-- **One iteration, start-to-start.** From the q-region's first cell, `driverBody`
    runs one full simulation step (`qLeafQ`, leaving the head on the delimiter with the
    new q-region `newqr` to its left) and returns to `newqr`'s first cell. Composes
    `qDispatchQ_run` + `toQRegionStart_run`; the caller supplies the step run `hleaf`. -/
theorem driverBody_run (D : Nat) (ntm : EffNTM n) (q : Fin n)
    (L more newqr R' : List Symbol) (c : Symbol) (cs : List Symbol)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero :: more)
    (hnewqr : ∀ s ∈ newqr, s ≠ Symbol.blank) (hne : newqr ≠ [])
    (hleaf : RunTo (qLeafQ D ntm q)
        ⟨List.replicate q.val Symbol.one ++ L, Symbol.zero, more⟩
        ⟨newqr.reverse ++ [Symbol.blank], Symbol.blank, R'⟩) :
    RunTo (driverBody D ntm) ⟨L, c, cs⟩
      (headAt [Symbol.blank] (newqr ++ Symbol.blank :: R')) :=
  RunTo.seq (qDispatchQ_run D ntm q L more c cs _ hcells hleaf)
    (toQRegionStart_run newqr R' hnewqr hne)

-- ============================================================================
-- Generic loop iteration: RunTo body  ⇒  one loop_with_exit iteration (loop back)
-- ============================================================================

/-- **One loop iteration from a `RunTo`.** If `body` runs from `tin` to `tout`
    (`RunTo`), the head at `tin` is not the exit symbol, and `body` never revisits its
    start state after step 0 (`hnorev` — a body-specific structural fact), then
    `loop_with_exit body exit_sym` runs the body once and loops back to
    `⟨running start, tout⟩`, staying running throughout. Packages the step-level
    `loop_with_exit_runs_body_then_loops` + `loop_with_exit_running_single`. -/
theorem loop_iterate {m : Nat} (body : TM m) (exit_sym : Symbol) (tin tout : Tape)
    (hrun : RunTo body tin tout)
    (hstart : tin.read ≠ exit_sym)
    (hnorev : ∀ i, 0 < i →
      (steps body ⟨MachineState.running body.start, tin⟩ i).state ≠ MachineState.running body.start) :
    ∃ M, steps (loop_with_exit body exit_sym) ⟨MachineState.running body.start, tin⟩ M
        = ⟨MachineState.running body.start, tout⟩
      ∧ ∀ i ≤ M, ∃ q,
        (steps (loop_with_exit body exit_sym) ⟨MachineState.running body.start, tin⟩ i).state
          = MachineState.running q := by
  obtain ⟨N, hcfg, hpre⟩ := hrun
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp [steps_zero] at hcfg
    · exact h
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  have h_run : ∀ i ≤ j, ∃ q,
      (steps body ⟨MachineState.running body.start, tin⟩ i).state = MachineState.running q :=
    fun i hi => hpre i (by omega)
  have h_noexit : ∀ i ≤ j, ¬((steps body ⟨MachineState.running body.start, tin⟩ i).state
      = MachineState.running body.start
      ∧ (steps body ⟨MachineState.running body.start, tin⟩ i).tape.read = exit_sym) := by
    rintro i _ ⟨hs, hr⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp only [steps_zero] at hr; exact hstart hr
    · exact hnorev i h0 hs
  refine ⟨j + 1, ?_, loop_with_exit_running_single body exit_sym _ j h_run h_noexit
    (congrArg Config.state hcfg)⟩
  rw [loop_with_exit_runs_body_then_loops body exit_sym _ j h_run h_noexit
    (congrArg Config.state hcfg), hcfg]

-- ============================================================================
-- No-revisit lemmas: dispatch_by_bit / seq never return to their start state
-- ============================================================================

/-- **`dispatch_by_bit` never revisits its start** (`running ⟨0⟩`) after step 0.
    Self-contained: the lifting (`liftStateM{Zero,One}`) maps *every* sub-machine state
    off `⟨0⟩`, and `blank`/`mark` halt immediately (halts ≠ running). -/
theorem dispatch_by_bit_no_revisit {n0 n1 : Nat} (m0 : TM n0) (m1 : TM n1) (t : Tape)
    (h0 : 0 < 1 + n0 + n1) :
    ∀ i, 0 < i →
      (steps (dispatch_by_bit m0 m1) ⟨MachineState.running ⟨0, h0⟩, t⟩ i).state
        ≠ MachineState.running ⟨0, h0⟩ := by
  have hsteps_halt : ∀ (k : Nat) (c : Config (1 + n0 + n1)), c.IsHalted →
      steps (dispatch_by_bit m0 m1) c k = c := by
    intro k
    induction k with
    | zero => intro c _; rfl
    | succ k ih => intro c hc; rw [steps_succ, ih c hc, halted_stays hc]
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
  rw [steps_add]
  cases hr : t.read with
  | zero =>
      rw [show steps (dispatch_by_bit m0 m1) ⟨MachineState.running ⟨0, h0⟩, t⟩ 1
            = ⟨liftStateMZero n1 (MachineState.running m0.start), t⟩ from
          step_dispatch_by_bit_zero m0 m1 t hr,
          steps_dispatch_mzero m0 m1 ⟨MachineState.running m0.start, t⟩ j]
      generalize (steps m0 ⟨MachineState.running m0.start, t⟩ j).state = st
      cases st with
      | running q => exact liftStateMZero_running_ne q h0
      | halted hh => simp [liftStateMZero]
  | one =>
      rw [show steps (dispatch_by_bit m0 m1) ⟨MachineState.running ⟨0, h0⟩, t⟩ 1
            = ⟨liftStateMOne (MachineState.running m1.start), t⟩ from
          step_dispatch_by_bit_one m0 m1 t hr,
          steps_dispatch_mone m0 m1 ⟨MachineState.running m1.start, t⟩ j]
      generalize (steps m1 ⟨MachineState.running m1.start, t⟩ j).state = st
      cases st with
      | running q => exact liftStateMOne_running_ne q h0
      | halted hh => simp [liftStateMOne]
  | blank =>
      rw [show steps (dispatch_by_bit m0 m1) ⟨MachineState.running ⟨0, h0⟩, t⟩ 1
            = ⟨MachineState.halted HaltState.reject, t⟩ from
          step_dispatch_by_bit_blank m0 m1 t hr,
          hsteps_halt j _ ⟨HaltState.reject, rfl⟩]
      simp
  | mark =>
      rw [show steps (dispatch_by_bit m0 m1) ⟨MachineState.running ⟨0, h0⟩, t⟩ 1
            = ⟨MachineState.halted HaltState.accept, t⟩ from
          step_dispatch_by_bit_mark m0 m1 t hr,
          hsteps_halt j _ ⟨HaltState.accept, rfl⟩]
      simp

-- ============================================================================
-- driverLoopBody: the loop body as a TOP-LEVEL dispatch (return folded into leaves)
-- ============================================================================

/-- A loop-body leaf: one full step (`qLeafQ`) followed by the return to the q-region
    first cell (`toQRegionStart`). Folding the return into the leaf makes the whole
    body a top-level `dispatch_by_bit` tree (so `dispatch_by_bit_no_revisit` discharges
    the loop's no-revisit obligation directly — no `seq` no-revisit needed). -/
def qLeafLoop (D : Nat) (ntm : EffNTM n) (q : Fin n) := seq (qLeafQ D ntm q) toQRegionStart

/-- The loop-body dispatch tree over `qLeafLoop` leaves (size-bundled). -/
def loopDispatchB (D : Nat) (ntm : EffNTM n) : List (Fin n) → (k : Nat) × TM k
  | []      => ⟨_, rejectTMn 0⟩
  | q :: qs => ⟨_, dispatch_by_bit (qLeafLoop D ntm q)
                     (seq moveRightOnce (loopDispatchB D ntm qs).2)⟩

/-- The driver's loop body: read `q`, full step, write `q'`, return — all as one
    top-level dispatch. -/
def driverLoopBody (D : Nat) (ntm : EffNTM n) := (loopDispatchB D ntm (List.finRange n)).2

/-- A nonempty `loopDispatchB` tree never revisits its start (it reduces to a
    `dispatch_by_bit`, so this is `dispatch_by_bit_no_revisit`). -/
theorem loopDispatchB_no_revisit (D : Nat) (ntm : EffNTM n) (qs : List (Fin n))
    (hqs : qs ≠ []) (t : Tape) :
    ∀ i, 0 < i →
      (steps (loopDispatchB D ntm qs).2
          ⟨MachineState.running (loopDispatchB D ntm qs).2.start, t⟩ i).state
        ≠ MachineState.running (loopDispatchB D ntm qs).2.start := by
  obtain ⟨q0, rest, rfl⟩ := List.exists_cons_of_ne_nil hqs
  exact dispatch_by_bit_no_revisit (qLeafLoop D ntm q0)
    (seq moveRightOnce (loopDispatchB D ntm rest).2) t (by omega)

/-- **The loop body never revisits its start.** Discharges `loop_iterate`'s `hnorev`
    for the driver: `driverLoopBody` is a top-level `dispatch_by_bit` tree (the return
    is folded into the leaves), so the no-revisit is `dispatch_by_bit_no_revisit`. -/
theorem driverLoopBody_no_revisit (D : Nat) (ntm : EffNTM n) (hn : 0 < n) (t : Tape) :
    ∀ i, 0 < i →
      (steps (driverLoopBody D ntm)
          ⟨MachineState.running (driverLoopBody D ntm).start, t⟩ i).state
        ≠ MachineState.running (driverLoopBody D ntm).start :=
  loopDispatchB_no_revisit D ntm (List.finRange n)
    (by have := List.length_finRange (n := n)
        intro h; rw [h] at this; simp at this; omega) t

/-- One loop-body leaf run: one full step then the return to the q-region first cell. -/
theorem qLeafLoop_run (D : Nat) (ntm : EffNTM n) (q : Fin n)
    (L pre rest newqr R' : List Symbol)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (hnewqr : ∀ s ∈ newqr, s ≠ Symbol.blank) (hne : newqr ≠ [])
    (hsimstep : RunTo (simStepQ D ntm q)
        ⟨pre.reverse ++ Symbol.zero :: L, Symbol.mark, rest⟩
        ⟨newqr.reverse ++ [Symbol.blank], Symbol.blank, R'⟩) :
    RunTo (qLeafLoop D ntm q) ⟨L, Symbol.zero, pre ++ Symbol.mark :: rest⟩
      (headAt [Symbol.blank] (newqr ++ Symbol.blank :: R')) :=
  RunTo.seq (qLeafQ_run D ntm q L pre rest _ hpre hsimstep)
    (toQRegionStart_run newqr R' hnewqr hne)

/-- Descent for `loopDispatchB` (mirrors `qDispatchQB_descends`, leaf = `qLeafLoop`). -/
theorem loopDispatchB_descends (D : Nat) (ntm : EffNTM n) (dq : Fin n) :
    ∀ (k : Nat) (qs : List (Fin n)) (L more : List Symbol) (c : Symbol) (cs : List Symbol)
      (tout : Tape),
      k < qs.length →
      c :: cs = List.replicate k Symbol.one ++ Symbol.zero :: more →
      RunTo (qLeafLoop D ntm ((qs.drop k).headD dq))
        ⟨List.replicate k Symbol.one ++ L, Symbol.zero, more⟩ tout →
      RunTo (loopDispatchB D ntm qs).2 ⟨L, c, cs⟩ tout := by
  intro k
  induction k with
  | zero =>
      intro qs L more c cs tout hk hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunTo (dispatch_by_bit (qLeafLoop D ntm q)
                (seq moveRightOnce (loopDispatchB D ntm qs').2)) ⟨L, Symbol.zero, more⟩ tout
          exact dispatch_zero_run _ _ _ _ rfl hrun
  | succ j ih =>
      intro qs L more c cs tout hk hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunTo (dispatch_by_bit (qLeafLoop D ntm q)
                (seq moveRightOnce (loopDispatchB D ntm qs').2))
                ⟨L, Symbol.one, List.replicate j Symbol.one ++ Symbol.zero :: more⟩ tout
          refine dispatch_one_run _ _ _ _ rfl ?_
          have hne : List.replicate j Symbol.one ++ Symbol.zero :: more ≠ [] := by
            simp [List.append_eq_nil_iff]
          obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
          rw [hcs']
          have hrep : List.replicate j Symbol.one ++ (Symbol.one :: L)
              = List.replicate (j + 1) Symbol.one ++ L := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          have ihrun : RunTo (qLeafLoop D ntm ((qs'.drop j).headD dq))
              ⟨List.replicate j Symbol.one ++ (Symbol.one :: L), Symbol.zero, more⟩ tout := by
            rw [hrep]; exact hrun
          refine RunTo.seq (RunTo.ofStep moveRightOnce (step_moveRightOnce _))
            (ih qs' (Symbol.one :: L) more c' cs' tout
              (by simp only [List.length_cons] at hk; omega) hcs'.symm ihrun)

/-- **One full driver iteration (folded body).** Reading the q-region `1^q 0` runs
    `qLeafLoop D ntm q` = step + return-to-start. The caller supplies the leaf run. -/
theorem driverLoopBody_run (D : Nat) (ntm : EffNTM n) (q : Fin n) (L more : List Symbol)
    (c : Symbol) (cs : List Symbol) (tout : Tape)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero :: more)
    (hleaf : RunTo (qLeafLoop D ntm q)
        ⟨List.replicate q.val Symbol.one ++ L, Symbol.zero, more⟩ tout) :
    RunTo (driverLoopBody D ntm) ⟨L, c, cs⟩ tout := by
  have hlt : q.val < (List.finRange n).length := by
    simp only [List.length_finRange]; exact q.isLt
  refine loopDispatchB_descends D ntm q q.val (List.finRange n) L more c cs tout
    (by simp only [List.length_finRange]; exact q.isLt) hcells ?_
  have he : ((List.finRange n).drop q.val).headD q = q := by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hlt]
    simp [List.getElem_finRange]
  rw [he]; exact hleaf

-- ============================================================================
-- Concrete per-step correspondence (right move): one step on the full layout
-- ============================================================================

/-- **One full simulation step on the q-region-bearing layout (right head-move).**
    From the head flag on `code σ` with the q-region (`qr`, the old `1^q 0^(n-q)`) +
    delimiter to its left and the choice region `1^i 0 ++ more` to its right, `simStepQ`
    resolves `(ntm.choices q σ)[i]` (running `q'`, head-move right), writes `code(w)`,
    moves the flag one code right, and rewrites the q-region to the new thermometer for
    `q'`. The end tape is exactly `qLeafLoop_run`'s `hsimstep`. Composes
    `simStepQ_applies` + `applyTr_right_run` + `qWrite_run`. -/
theorem simStepQ_step_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat) (q' : Fin n)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqrne : qr ≠ [])
    (hq : q'.val ≤ qr.length) (hdrop : qr.drop q'.val ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    RunTo (simStepQ D ntm q)
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop q'.val).length Symbol.zero ++ List.replicate q'.val Symbol.one
          ++ [Symbol.blank], Symbol.blank,
        ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: ntmLeftCodes').reverse ++ Symbol.mark ::
          (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
  have hw2 : ∀ (x : Symbol), (code2 x).1 ≠ Symbol.blank ∧ (code2 x).2 ≠ Symbol.blank := by
    intro x; cases x <;> exact ⟨by decide, by decide⟩
  have happly : RunTo (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨(code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])), Symbol.mark,
        rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_right_run (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm (code2 σ).1 (code2 σ).2
  have hnlc' : ∀ s ∈ (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1 :: ntmLeftCodes',
      s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs2
    · exact (hw2 _).2
    rcases List.mem_cons.1 hs2 with rfl | hs3
    · exact (hw2 _).1
    · exact hnlc s hs3
  have hqwrite := qWrite_run q'.val
    ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1 :: ntmLeftCodes')
    qr (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more) hnlc' hqr hqrne hq hdrop
  exact simStepQ_applies D ntm q σ i rightCodes
    (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc q' _ _ hiD hrcb hrcm hns happly hqwrite

/-- **One full step (right head-move, ACCEPT).** Mirror of `simStepQ_step_right`: the flag
    moves one code right (code `w` prepended to the left codes), then the q-region becomes
    the `mark`-region (`qWriteAccept`). -/
theorem simStepQ_accept_step_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqr2 : qr.drop 1 ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    RunTo (simStepQ D ntm q)
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop 1).length Symbol.zero ++ Symbol.mark :: [Symbol.blank],
        Symbol.blank,
        ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: ntmLeftCodes').reverse ++ Symbol.mark ::
          (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
  have hw2 : ∀ (x : Symbol), (code2 x).1 ≠ Symbol.blank ∧ (code2 x).2 ≠ Symbol.blank := by
    intro x; cases x <;> exact ⟨by decide, by decide⟩
  have happly : RunTo (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨(code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])), Symbol.mark,
        rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_right_run (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm (code2 σ).1 (code2 σ).2
  have hnlc' : ∀ s ∈ (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1 :: ntmLeftCodes',
      s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs2
    · exact (hw2 _).2
    rcases List.mem_cons.1 hs2 with rfl | hs3
    · exact (hw2 _).1
    · exact hnlc s hs3
  have hawrite := qWriteAccept_run
    ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1 :: ntmLeftCodes')
    qr (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more) hnlc' hqr hqr2
  exact simStepQ_accept_applies D ntm q σ i rightCodes
    (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc _ _ hiD hrcb hrcm hns happly hawrite

/-- **One full step (stay head-move).** Like `simStepQ_step_right` but the flag stays;
    the head code is rewritten in place (no code prepended to the left). -/
theorem simStepQ_step_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat) (q' : Fin n)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqrne : qr ≠ [])
    (hq : q'.val ≤ qr.length) (hdrop : qr.drop q'.val ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    RunTo (simStepQ D ntm q)
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop q'.val).length Symbol.zero ++ List.replicate q'.val Symbol.one
          ++ [Symbol.blank], Symbol.blank,
        ntmLeftCodes'.reverse ++ Symbol.mark ::
          (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
  have happly : RunTo (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_stay_run (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm (code2 σ).1 (code2 σ).2
  have hqwrite := qWrite_run q'.val ntmLeftCodes' qr
    ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)) hnlc hqr hqrne hq hdrop
  exact simStepQ_applies D ntm q σ i rightCodes
    (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc q' _ _ hiD hrcb hrcm hns happly hqwrite

/-- **One full step (stay head-move, ACCEPT).** Mirror of `simStepQ_step_stay` for an
    accept transition: the head code is rewritten in place, then the q-region becomes the
    `mark`-region (`qWriteAccept`) so the next loop re-entry exits-accept. -/
theorem simStepQ_accept_step_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqr2 : qr.drop 1 ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    RunTo (simStepQ D ntm q)
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop 1).length Symbol.zero ++ Symbol.mark :: [Symbol.blank],
        Symbol.blank,
        ntmLeftCodes'.reverse ++ Symbol.mark ::
          (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
  have happly : RunTo (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_stay_run (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm (code2 σ).1 (code2 σ).2
  have hawrite := qWriteAccept_run ntmLeftCodes' qr
    ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)) hnlc hqr hqr2
  exact simStepQ_accept_applies D ntm q σ i rightCodes
    (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc _ _ hiD hrcb hrcm hns happly hawrite

/-- **One full step (left head-move).** Needs a left code `[a,b]` at the flag's
    immediate left (the previous ntm cell). The flag moves one code left. -/
theorem simStepQ_step_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (a b : Symbol) (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat) (q' : Fin n)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqrne : qr ≠ [])
    (hq : q'.val ≤ qr.length) (hdrop : qr.drop q'.val ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left) :
    RunTo (simStepQ D ntm q)
      ⟨a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop q'.val).length Symbol.zero ++ List.replicate q'.val Symbol.one
          ++ [Symbol.blank], Symbol.blank,
        ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
  have happly : RunTo (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        b :: a :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_left_run (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm a b (code2 σ).1 (code2 σ).2
  have hqwrite := qWrite_run q'.val ntmLeftCodes' qr
    (b :: a :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)) hnlc hqr hqrne hq hdrop
  exact simStepQ_applies D ntm q σ i rightCodes
    (a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc q' _ _ hiD hrcb hrcm hns
    happly hqwrite

/-- **One full step (left head-move, ACCEPT).** Mirror of `simStepQ_step_left`: the flag
    moves one code left (past `[a,b]`), then the q-region becomes the `mark`-region. -/
theorem simStepQ_accept_step_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (a b : Symbol) (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqr2 : qr.drop 1 ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left) :
    RunTo (simStepQ D ntm q)
      ⟨a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop 1).length Symbol.zero ++ Symbol.mark :: [Symbol.blank],
        Symbol.blank,
        ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
  have happly : RunTo (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        b :: a :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_left_run (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm a b (code2 σ).1 (code2 σ).2
  have hawrite := qWriteAccept_run ntmLeftCodes' qr
    (b :: a :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)) hnlc hqr hqr2
  exact simStepQ_accept_applies D ntm q σ i rightCodes
    (a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc _ _ hiD hrcb hrcm hns
    happly hawrite

-- ============================================================================
-- Loop invariant: the q-region read tape matches the simStepQ_step input
-- ============================================================================

/-- **The loop-invariant matching identity.** After the q-dispatch reads `1^q` (`k`
    ones) and `walkRightToMark` crosses the q-region's trailing zeros (`0^m`, the
    delimiter, and the left-codes `lc`), the resulting reverse-tape equals the left
    tape `simStepQ_step_*` expects for the q-region `qr = 1^k 0^(m+1)` with its explicit
    left-boundary `[blank]`. This is what lets one loop iteration feed the next. -/
theorem qregion_reverse_match (k m : Nat) (lc : List Symbol) :
    (List.replicate m Symbol.zero ++ Symbol.blank :: lc).reverse
      ++ Symbol.zero :: (List.replicate k Symbol.one ++ [Symbol.blank])
    = lc.reverse ++ Symbol.blank ::
        ((List.replicate k Symbol.one ++ List.replicate (m + 1) Symbol.zero).reverse
          ++ [Symbol.blank]) := by
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.nil_append, List.append_assoc, List.cons_append, List.replicate_succ]

/-- **One loop iteration on the canonical layout (right move).** From the head on the
    q-region's `0` terminator (`1^q` to the left + the boundary `[blank]`), with the
    trailing zeros `0^(n-q-1)`, delimiter, left-codes, flag, `code σ`, right-codes,
    separator and choices `1^i 0 ++ more` to the right, one iteration resolves
    `(ntm.choices q σ)[i]` (running `q'`, move right) and returns to the new q-region
    `1^q' 0^(n-q')`'s first cell. Instantiates `qLeafLoop_run` with `simStepQ_step_right`
    via `qregion_reverse_match`. -/
theorem qLeafLoop_step_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    RunTo (qLeafLoop D ntm q)
      ⟨List.replicate q.val Symbol.one ++ [Symbol.blank], Symbol.zero,
        (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))⟩
      (headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: ntmLeftCodes.reverse).reverse ++ Symbol.mark ::
            (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) := by
  have hqlt : q.val < n := q.isLt
  have hqlt' : q'.val < n := q'.isLt
  -- the q-region 1^q 0^(n-q)
  have hqrlen : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).length = n := by
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  have hnlc_rev : ∀ s ∈ ntmLeftCodes.reverse, s ≠ Symbol.blank :=
    fun s hs => hlcb s (List.mem_reverse.1 hs)
  have hqr_nb : ∀ s ∈ List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero,
      s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  have hqrne : List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero ≠ [] := by
    intro h; have := hqrlen; rw [h] at this; simp at this; omega
  have hdrop : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val ≠ [] := by
    intro h
    have : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val).length = 0 := by
      rw [h]; rfl
    rw [List.length_drop, hqrlen] at this; omega
  -- the per-step run, with ntmLeftCodes' = ntmLeftCodes.reverse, qr = 1^q 0^(n-q)
  have hstep := simStepQ_step_right D ntm q σ i ntmLeftCodes.reverse rightCodes
    (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero) more Kc q'
    hiD hrcb hrcm hnlc_rev hqr_nb hqrne (by rw [hqrlen]; omega) hdrop hns hm
  -- rewrite the drop-length zeros to n-q' zeros in the output
  have hdroplen : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val).length
      = n - q'.val := by rw [List.length_drop, hqrlen]
  rw [hdroplen] at hstep
  -- canonicalise the output's new q-region to newqr.reverse (newqr = 1^q' 0^(n-q'))
  have hrev : (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero).reverse
      = List.replicate (n - q'.val) Symbol.zero ++ List.replicate q'.val Symbol.one := by
    rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]
  rw [← hrev] at hstep
  -- input matching via qregion_reverse_match
  have hnq : n - q.val - 1 + 1 = n - q.val := by omega
  have hmatch := qregion_reverse_match q.val (n - q.val - 1) ntmLeftCodes
  rw [hnq] at hmatch
  -- align hstep's input (ntmLeftCodes.reverse ++ blank :: (qr.reverse ++ [blank])) to pre.reverse ++ zero :: L
  rw [← hmatch] at hstep
  -- now hstep : RunTo (simStepQ q) ⟨(replicate (n-q-1) zero ++ blank :: ntmLeftCodes).reverse
  --   ++ zero :: (replicate q one ++ [blank]), mark, code σ ++ ...⟩ output
  refine qLeafLoop_run D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero) _ ?_ ?_ ?_ hstep
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  · intro h
    have : (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero).length = 0 := by
      rw [h]; rfl
    rw [List.length_append, List.length_replicate, List.length_replicate] at this; omega

/-- **One full `driverLoopBody` iteration on the canonical layout (right move).** Wraps
    `qLeafLoop_step_right` with the q-dispatch: from the head on the q-region's *first*
    cell `⟨[blank], c, cs⟩` (`c :: cs` = the q-region `1^q 0^(n-q)` followed by delimiter,
    ntm tape and choices), reach the next configuration's q-region first cell. The body
    of `loop_with_exit`. -/
theorem driverLoopBody_step_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    RunTo (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: ntmLeftCodes.reverse).reverse ++ Symbol.mark ::
            (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) :=
  driverLoopBody_run D ntm q [Symbol.blank] _ c cs _ hcells
    (qLeafLoop_step_right D ntm q σ i q' ntmLeftCodes rightCodes more Kc hiD hlcb hlcm hrcb hrcm hns hm)

/-- **One full `loop_with_exit` iteration of the driver (right move).** From the loop
    re-entry `⟨[blank], c, cs⟩` (head on the q-region's first cell, `c ≠ mark`), the loop
    runs `driverLoopBody` once and loops back to the next configuration's q-region first
    cell, staying running throughout. Composes `loop_iterate` (the generic bridge) +
    `driverLoopBody_step_right` (the step) + `driverLoopBody_no_revisit` (the `hnorev`). -/
theorem driverLoop_one_iter (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right)
    (hc : c ≠ Symbol.mark)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, ⟨[Symbol.blank], c, cs⟩⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          headAt [Symbol.blank]
            ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
              ++ Symbol.blank ::
              (((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
                :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
                :: ntmLeftCodes.reverse).reverse ++ Symbol.mark ::
                (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
                  ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start, ⟨[Symbol.blank], c, cs⟩⟩ j).state
          = MachineState.running qq := by
  have hn : 0 < n := by have := q.isLt; omega
  exact loop_iterate (driverLoopBody D ntm) Symbol.mark ⟨[Symbol.blank], c, cs⟩ _
    (driverLoopBody_step_right D ntm q σ i q' ntmLeftCodes rightCodes more Kc c cs
      hiD hlcb hlcm hrcb hrcm hns hm hcells)
    hc
    (driverLoopBody_no_revisit D ntm hn ⟨[Symbol.blank], c, cs⟩)

-- ============================================================================
-- Configuration layout + the cert-induction step (right move)
-- ============================================================================

/-- The verifier-tape contents for a configuration: the q-region `1^q 0^(n-q)`, the
    delimiter, the ntm left-codes `lc`, the head flag, `code hd`, the ntm right-codes
    `rc`, the (grown) separator `replicate (Kc+2) blank`, and the remaining cert. -/
def cfgList (q : Fin n) (lc : List Symbol) (hd : Symbol) (rc : List Symbol)
    (Kc : Nat) (cert : List Symbol) : List Symbol :=
  List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero
    ++ Symbol.blank :: lc ++ Symbol.mark :: (code hd ++ rc
      ++ List.replicate (Kc + 2) Symbol.blank ++ cert)

/-- The configuration tape: head on the q-region's first cell, boundary `[blank]` left. -/
def cfgTape (q : Fin n) (lc : List Symbol) (hd : Symbol) (rc : List Symbol)
    (Kc : Nat) (cert : List Symbol) : Tape :=
  headAt [Symbol.blank] (cfgList q lc hd rc Kc cert)

/-- **The cert-induction step (right move).** One `loop_with_exit` iteration maps
    `cfgTape k` to `cfgTape (k+1)`: the resolved transition (running `q'`, move right)
    advances the head past `code(w)` (`lc → lc ++ code w`), reads the next code as the
    new head `σ'` (`rc = code σ' ++ rc'`), and the cert index `1^i 0` is consumed into
    the separator (`Kc → Kc+i+1`). The verifier-config layout is preserved, so the cert
    induction chains this over the choice sequence. -/
theorem driverLoop_step_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ σ' : Symbol)
    (i : Nat) (q' : Fin n) (lc rc' more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ code σ' ++ rc', s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ code σ' ++ rc', s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ (code σ' ++ rc') Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q' (lc ++ code (((ntm.choices q σ).drop i).headD rejectTr).write) σ' rc'
            (Kc + i + 1) more⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTape q lc σ (code σ' ++ rc') Kc
              (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ j).state
          = MachineState.running qq := by
  have hqlt : q.val < n := q.isLt
  -- split the q-region 0^(n-q) = 0 :: 0^(n-q-1) to expose driverLoop_one_iter's form
  have hsplit : cfgList q lc σ (code σ' ++ rc') Kc
        (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ (code σ' ++ rc') ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ (code σ' ++ rc') Kc (List.replicate i Symbol.one ++ Symbol.zero :: more) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  -- one iteration via driverLoop_one_iter
  have hone := driverLoop_one_iter D ntm q σ i q' lc (code σ' ++ rc') more Kc c cs
    hiD hlcb hlcm hrcb hrcm hns hm hc (hcs.symm.trans hsplit)
  -- the input tape: cfgTape = ⟨[blank], c, cs⟩ via cfgList = c :: cs
  have hin : cfgTape q lc σ (code σ' ++ rc') Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by
    unfold cfgTape headAt; rw [hcs]; rfl
  -- the output tape: headAt [blank] (newqr ++ blank :: R') = cfgTape (k+1)
  have hwcode : ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1 :: lc.reverse).reverse
      = lc ++ code (((ntm.choices q σ).drop i).headD rejectTr).write := by
    rw [List.reverse_cons, List.reverse_cons, List.reverse_reverse,
      code_eq_code2 (((ntm.choices q σ).drop i).headD rejectTr).write]
    simp [List.append_assoc]
  have hrep : List.replicate (Kc + i + 1 + 2) Symbol.blank
      = List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ List.replicate 1 Symbol.blank := by
    rw [List.replicate_append_replicate, List.replicate_append_replicate]; congr 1; omega
  have hlist :
      (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
        ++ Symbol.blank ::
        (((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: lc.reverse).reverse ++ Symbol.mark ::
          ((code σ' ++ rc') ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))
      = cfgList q' (lc ++ code (((ntm.choices q σ).drop i).headD rejectTr).write) σ' rc'
          (Kc + i + 1) more := by
    unfold cfgList
    rw [hwcode, hrep]
    simp [List.append_assoc]
  have hout : headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: lc.reverse).reverse ++ Symbol.mark ::
            ((code σ' ++ rc') ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))
      = cfgTape q' (lc ++ code (((ntm.choices q σ).drop i).headD rejectTr).write) σ' rc'
          (Kc + i + 1) more := by
    unfold cfgTape; rw [hlist]
  rw [hin]
  rw [hout] at hone
  exact hone

/-- **Generic loop chaining.** Given a config sequence `cfg : Nat → Tape` where each
    consecutive pair `cfg j → cfg (j+1)` is one loop iteration (back to `⟨running st, …⟩`,
    running throughout), the loop runs from `cfg 0` to `cfg k` in one combined step count,
    staying running. The induction backbone for the cert-as-clock: instantiate `cfg` with
    the configuration sequence and each per-step proof with `driverLoop_step_*`. -/
theorem loop_chain {m : Nat} (M : TM m) (st : Fin m) (cfg : Nat → Tape) :
    ∀ k, (∀ j, j < k → ∃ Mj,
        steps M ⟨MachineState.running st, cfg j⟩ Mj = ⟨MachineState.running st, cfg (j + 1)⟩
        ∧ ∀ i, i ≤ Mj → ∃ qq,
          (steps M ⟨MachineState.running st, cfg j⟩ i).state = MachineState.running qq) →
    ∃ Mtot,
      steps M ⟨MachineState.running st, cfg 0⟩ Mtot = ⟨MachineState.running st, cfg k⟩
      ∧ ∀ i, i ≤ Mtot → ∃ qq,
        (steps M ⟨MachineState.running st, cfg 0⟩ i).state = MachineState.running qq := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨0, rfl, fun i hi => by obtain rfl : i = 0 := Nat.le_zero.1 hi; exact ⟨st, rfl⟩⟩
  | succ k ih =>
      intro hstep
      obtain ⟨Mtot, hcfg, hpre⟩ := ih (fun j hj => hstep j (by omega))
      obtain ⟨Mk, hcfgk, hprek⟩ := hstep k (by omega)
      refine ⟨Mtot + Mk, ?_, ?_⟩
      · rw [steps_add, hcfg, hcfgk]
      · intro i hi
        by_cases h : i ≤ Mtot
        · exact hpre i h
        · obtain ⟨i', rfl⟩ : ∃ i', i = Mtot + i' := ⟨i - Mtot, by omega⟩
          rw [steps_add, hcfg]
          exact hprek i' (by omega)

-- ============================================================================
-- Stay/left cert-induction steps (mirror the right move)
-- ============================================================================

/-- One loop-body leaf iteration, **stay** move (mirror of `qLeafLoop_step_right`). -/
theorem qLeafLoop_step_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    RunTo (qLeafLoop D ntm q)
      ⟨List.replicate q.val Symbol.one ++ [Symbol.blank], Symbol.zero,
        (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))⟩
      (headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes.reverse.reverse ++ Symbol.mark ::
            (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) := by
  have hqlt : q.val < n := q.isLt
  have hqrlen : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).length = n := by
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  have hnlc_rev : ∀ s ∈ ntmLeftCodes.reverse, s ≠ Symbol.blank :=
    fun s hs => hlcb s (List.mem_reverse.1 hs)
  have hqr_nb : ∀ s ∈ List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero,
      s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  have hqrne : List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero ≠ [] := by
    intro h; have := hqrlen; rw [h] at this; simp at this; omega
  have hdrop : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val ≠ [] := by
    intro h
    have : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val).length = 0 := by
      rw [h]; rfl
    rw [List.length_drop, hqrlen] at this; omega
  have hstep := simStepQ_step_stay D ntm q σ i ntmLeftCodes.reverse rightCodes
    (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero) more Kc q'
    hiD hrcb hrcm hnlc_rev hqr_nb hqrne (by rw [hqrlen]; omega) hdrop hns hm
  have hdroplen : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val).length
      = n - q'.val := by rw [List.length_drop, hqrlen]
  rw [hdroplen] at hstep
  have hrev : (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero).reverse
      = List.replicate (n - q'.val) Symbol.zero ++ List.replicate q'.val Symbol.one := by
    rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]
  rw [← hrev] at hstep
  have hnq : n - q.val - 1 + 1 = n - q.val := by omega
  have hmatch := qregion_reverse_match q.val (n - q.val - 1) ntmLeftCodes
  rw [hnq] at hmatch
  rw [← hmatch] at hstep
  refine qLeafLoop_run D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero) _ ?_ ?_ ?_ hstep
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  · intro h
    have : (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero).length = 0 := by
      rw [h]; rfl
    rw [List.length_append, List.length_replicate, List.length_replicate] at this; omega

/-- One full `qLeafLoop` leaf, **stay** move, **ACCEPT**. Mirror of `qLeafLoop_step_stay`
    but the new q-region is the `mark`-region (`mark 0^(n-1)`), so the head lands on `mark`
    = `exit_sym`. Needs `2 ≤ n` (for `qr.drop 1 ≠ []` in `qWriteAccept`). -/
theorem qLeafLoop_accept_step_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    RunTo (qLeafLoop D ntm q)
      ⟨List.replicate q.val Symbol.one ++ [Symbol.blank], Symbol.zero,
        (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))⟩
      (headAt [Symbol.blank]
        ((Symbol.mark :: List.replicate (n - 1) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes.reverse.reverse ++ Symbol.mark ::
            (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) := by
  have hqlt : q.val < n := q.isLt
  have hqrlen : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).length = n := by
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  have hnlc_rev : ∀ s ∈ ntmLeftCodes.reverse, s ≠ Symbol.blank :=
    fun s hs => hlcb s (List.mem_reverse.1 hs)
  have hqr_nb : ∀ s ∈ List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero,
      s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  have hqr2 : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop 1 ≠ [] := by
    intro h
    have : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop 1).length = 0 := by
      rw [h]; rfl
    rw [List.length_drop, hqrlen] at this; omega
  have hstep := simStepQ_accept_step_stay D ntm q σ i ntmLeftCodes.reverse rightCodes
    (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero) more Kc
    hiD hrcb hrcm hnlc_rev hqr_nb hqr2 hns hm
  have hdroplen : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop 1).length
      = n - 1 := by rw [List.length_drop, hqrlen]
  rw [hdroplen] at hstep
  rw [show List.replicate (n - 1) Symbol.zero ++ Symbol.mark :: [Symbol.blank]
      = (Symbol.mark :: List.replicate (n - 1) Symbol.zero).reverse ++ [Symbol.blank] from by
    simp [List.reverse_cons, List.reverse_replicate]] at hstep
  have hnq : n - q.val - 1 + 1 = n - q.val := by omega
  have hmatch := qregion_reverse_match q.val (n - q.val - 1) ntmLeftCodes
  rw [hnq] at hmatch
  rw [← hmatch] at hstep
  refine qLeafLoop_run D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (Symbol.mark :: List.replicate (n - 1) Symbol.zero) _ ?_ ?_ ?_ hstep
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | h
    · decide
    · rw [List.eq_of_mem_replicate h]; decide
  · simp

/-- One full `driverLoopBody` iteration, **stay** move. -/
theorem driverLoopBody_step_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    RunTo (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes.reverse.reverse ++ Symbol.mark ::
            (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) :=
  driverLoopBody_run D ntm q [Symbol.blank] _ c cs _ hcells
    (qLeafLoop_step_stay D ntm q σ i q' ntmLeftCodes rightCodes more Kc hiD hlcb hlcm hrcb hrcm hns hm)

/-- One full `driverLoopBody` iteration, **stay** move, **ACCEPT**: the body halt-accepts
    with the head on the q-region first cell `mark`. -/
theorem driverLoopBody_accept_step_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    RunTo (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((Symbol.mark :: List.replicate (n - 1) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes.reverse.reverse ++ Symbol.mark ::
            (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) :=
  driverLoopBody_run D ntm q [Symbol.blank] _ c cs _ hcells
    (qLeafLoop_accept_step_stay D ntm q σ i ntmLeftCodes rightCodes more Kc hn2
      hiD hlcb hlcm hrcb hrcm hns hm)

/-- One full `qLeafLoop` leaf, **right** move, **ACCEPT**. -/
theorem qLeafLoop_accept_step_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    RunTo (qLeafLoop D ntm q)
      ⟨List.replicate q.val Symbol.one ++ [Symbol.blank], Symbol.zero,
        (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))⟩
      (headAt [Symbol.blank]
        ((Symbol.mark :: List.replicate (n - 1) Symbol.zero)
          ++ Symbol.blank ::
          (((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: ntmLeftCodes.reverse).reverse ++ Symbol.mark ::
            (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) := by
  have hqlt : q.val < n := q.isLt
  have hqrlen : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).length = n := by
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  have hnlc_rev : ∀ s ∈ ntmLeftCodes.reverse, s ≠ Symbol.blank :=
    fun s hs => hlcb s (List.mem_reverse.1 hs)
  have hqr_nb : ∀ s ∈ List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero,
      s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  have hqr2 : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop 1 ≠ [] := by
    intro h
    have : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop 1).length = 0 := by
      rw [h]; rfl
    rw [List.length_drop, hqrlen] at this; omega
  have hstep := simStepQ_accept_step_right D ntm q σ i ntmLeftCodes.reverse rightCodes
    (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero) more Kc
    hiD hrcb hrcm hnlc_rev hqr_nb hqr2 hns hm
  have hdroplen : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop 1).length
      = n - 1 := by rw [List.length_drop, hqrlen]
  rw [hdroplen] at hstep
  rw [show List.replicate (n - 1) Symbol.zero ++ Symbol.mark :: [Symbol.blank]
      = (Symbol.mark :: List.replicate (n - 1) Symbol.zero).reverse ++ [Symbol.blank] from by
    simp [List.reverse_cons, List.reverse_replicate]] at hstep
  have hnq : n - q.val - 1 + 1 = n - q.val := by omega
  have hmatch := qregion_reverse_match q.val (n - q.val - 1) ntmLeftCodes
  rw [hnq] at hmatch
  rw [← hmatch] at hstep
  refine qLeafLoop_run D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (Symbol.mark :: List.replicate (n - 1) Symbol.zero) _ ?_ ?_ ?_ hstep
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | h
    · decide
    · rw [List.eq_of_mem_replicate h]; decide
  · simp

/-- One full `driverLoopBody` iteration, **right** move, **ACCEPT**. -/
theorem driverLoopBody_accept_step_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    RunTo (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((Symbol.mark :: List.replicate (n - 1) Symbol.zero)
          ++ Symbol.blank ::
          (((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: ntmLeftCodes.reverse).reverse ++ Symbol.mark ::
            (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) :=
  driverLoopBody_run D ntm q [Symbol.blank] _ c cs _ hcells
    (qLeafLoop_accept_step_right D ntm q σ i ntmLeftCodes rightCodes more Kc hn2
      hiD hlcb hlcm hrcb hrcm hns hm)

/-- One full `loop_with_exit` iteration, **stay** move. -/
theorem driverLoop_one_iter_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay)
    (hc : c ≠ Symbol.mark)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, ⟨[Symbol.blank], c, cs⟩⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          headAt [Symbol.blank]
            ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
              ++ Symbol.blank ::
              (ntmLeftCodes.reverse.reverse ++ Symbol.mark ::
                (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
                :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
                :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
                  ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start, ⟨[Symbol.blank], c, cs⟩⟩ j).state
          = MachineState.running qq := by
  have hn : 0 < n := by have := q.isLt; omega
  exact loop_iterate (driverLoopBody D ntm) Symbol.mark ⟨[Symbol.blank], c, cs⟩ _
    (driverLoopBody_step_stay D ntm q σ i q' ntmLeftCodes rightCodes more Kc c cs
      hiD hlcb hlcm hrcb hrcm hns hm hcells)
    hc
    (driverLoopBody_no_revisit D ntm hn ⟨[Symbol.blank], c, cs⟩)

/-- **The cert-induction step, stay move.** `cfgTape k → cfgTape (k+1)` with the head
    cell rewritten in place (`σ → w`); `lc`, `rc` unchanged. -/
theorem driverLoop_step_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (q' : Fin n) (lc rc more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) (hrcm : ∀ s ∈ rc, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q' lc (((ntm.choices q σ).drop i).headD rejectTr).write rc (Kc + i + 1) more⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ j).state
          = MachineState.running qq := by
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hone := driverLoop_one_iter_stay D ntm q σ i q' lc rc more Kc c cs
    hiD hlcb hlcm hrcb hrcm hns hm hc (hcs.symm.trans hsplit)
  have hin : cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTape headAt; rw [hcs]; rfl
  have hrep : List.replicate (Kc + i + 1 + 2) Symbol.blank
      = List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ List.replicate 1 Symbol.blank := by
    rw [List.replicate_append_replicate, List.replicate_append_replicate]; congr 1; omega
  have hlist :
      (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
        ++ Symbol.blank ::
        (lc.reverse.reverse ++ Symbol.mark ::
          (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rc ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))
      = cfgList q' lc (((ntm.choices q σ).drop i).headD rejectTr).write rc (Kc + i + 1) more := by
    unfold cfgList
    rw [List.reverse_reverse, hrep,
      code_eq_code2 (((ntm.choices q σ).drop i).headD rejectTr).write]
    simp [List.append_assoc]
  have hout : headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (lc.reverse.reverse ++ Symbol.mark ::
            (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rc ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))
      = cfgTape q' lc (((ntm.choices q σ).drop i).headD rejectTr).write rc (Kc + i + 1) more := by
    unfold cfgTape; rw [hlist]
  rw [hin]; rw [hout] at hone; exact hone

/-- **Semantic bridge, stay move.** The verifier tape for an ntm config `(running q,
    ⟨left, σ, right⟩)` is `cfgTape q (left.reverse.flatMap code) σ (right.flatMap code) …`.
    For a stay transition, one loop iteration maps it to the verifier tape for the next
    config `(running q', ⟨left, w, right⟩)` — exactly `choiceStep`'s stay action (`tape :=
    ⟨left, w, right⟩`). No `grow` needed (the head doesn't move). The code cells are
    `zero`/`one`, hence `≠ blank`, `≠ mark` (`flatMap_code_ne_{blank,mark}`). -/
theorem driverLoop_bridge_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (left right more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q (left.reverse.flatMap code) σ (right.flatMap code) Kc
            (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q' (left.reverse.flatMap code)
            (((ntm.choices q σ).drop i).headD rejectTr).write (right.flatMap code)
            (Kc + i + 1) more⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTape q (left.reverse.flatMap code) σ (right.flatMap code) Kc
              (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ j).state
          = MachineState.running qq :=
  driverLoop_step_stay D ntm q σ i q' (left.reverse.flatMap code) (right.flatMap code) more Kc
    hiD
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
    hns hm

/-- One loop-body leaf iteration, **left** move. The flag moves left past the last code:
    `ntmLeftCodes.reverse = a :: b :: ntmLeftCodes'` (the head's left neighbour `[b,a]`). -/
theorem qLeafLoop_step_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (a b : Symbol) (ntmLeftCodes' : List Symbol)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left)
    (hdecomp : ntmLeftCodes.reverse = a :: b :: ntmLeftCodes') :
    RunTo (qLeafLoop D ntm q)
      ⟨List.replicate q.val Symbol.one ++ [Symbol.blank], Symbol.zero,
        (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))⟩
      (headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) := by
  have hqlt : q.val < n := q.isLt
  have hqrlen : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).length = n := by
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  have hnlc' : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank := by
    intro s hs
    apply hlcb s
    rw [← List.mem_reverse, hdecomp]
    exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hs)
  have hqr_nb : ∀ s ∈ List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero,
      s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  have hqrne : List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero ≠ [] := by
    intro h; have := hqrlen; rw [h] at this; simp at this; omega
  have hdrop : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val ≠ [] := by
    intro h
    have : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val).length = 0 := by
      rw [h]; rfl
    rw [List.length_drop, hqrlen] at this; omega
  have hstep := simStepQ_step_left D ntm q σ i a b ntmLeftCodes' rightCodes
    (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero) more Kc q'
    hiD hrcb hrcm hnlc' hqr_nb hqrne (by rw [hqrlen]; omega) hdrop hns hm
  have hdroplen : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val).length
      = n - q'.val := by rw [List.length_drop, hqrlen]
  rw [hdroplen] at hstep
  have hrev : (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero).reverse
      = List.replicate (n - q'.val) Symbol.zero ++ List.replicate q'.val Symbol.one := by
    rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]
  rw [← hrev] at hstep
  -- input matching: (a :: b :: ntmLeftCodes') ++ … = ntmLeftCodes.reverse ++ …
  rw [← hdecomp] at hstep
  have hnq : n - q.val - 1 + 1 = n - q.val := by omega
  have hmatch := qregion_reverse_match q.val (n - q.val - 1) ntmLeftCodes
  rw [hnq] at hmatch
  rw [← hmatch] at hstep
  refine qLeafLoop_run D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero) _ ?_ ?_ ?_ hstep
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  · intro h
    have : (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero).length = 0 := by
      rw [h]; rfl
    rw [List.length_append, List.length_replicate, List.length_replicate] at this; omega

/-- One full `qLeafLoop` leaf, **left** move, **ACCEPT**. -/
theorem qLeafLoop_accept_step_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (a b : Symbol) (ntmLeftCodes' : List Symbol) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left)
    (hdecomp : ntmLeftCodes.reverse = a :: b :: ntmLeftCodes') :
    RunTo (qLeafLoop D ntm q)
      ⟨List.replicate q.val Symbol.one ++ [Symbol.blank], Symbol.zero,
        (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))⟩
      (headAt [Symbol.blank]
        ((Symbol.mark :: List.replicate (n - 1) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) := by
  have hqlt : q.val < n := q.isLt
  have hqrlen : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).length = n := by
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  have hnlc' : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank := by
    intro s hs
    apply hlcb s
    rw [← List.mem_reverse, hdecomp]
    exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hs)
  have hqr_nb : ∀ s ∈ List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero,
      s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  have hqr2 : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop 1 ≠ [] := by
    intro h
    have : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop 1).length = 0 := by
      rw [h]; rfl
    rw [List.length_drop, hqrlen] at this; omega
  have hstep := simStepQ_accept_step_left D ntm q σ i a b ntmLeftCodes' rightCodes
    (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero) more Kc
    hiD hrcb hrcm hnlc' hqr_nb hqr2 hns hm
  have hdroplen : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop 1).length
      = n - 1 := by rw [List.length_drop, hqrlen]
  rw [hdroplen] at hstep
  rw [show List.replicate (n - 1) Symbol.zero ++ Symbol.mark :: [Symbol.blank]
      = (Symbol.mark :: List.replicate (n - 1) Symbol.zero).reverse ++ [Symbol.blank] from by
    simp [List.reverse_cons, List.reverse_replicate]] at hstep
  rw [← hdecomp] at hstep
  have hnq : n - q.val - 1 + 1 = n - q.val := by omega
  have hmatch := qregion_reverse_match q.val (n - q.val - 1) ntmLeftCodes
  rw [hnq] at hmatch
  rw [← hmatch] at hstep
  refine qLeafLoop_run D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (Symbol.mark :: List.replicate (n - 1) Symbol.zero) _ ?_ ?_ ?_ hstep
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | h
    · decide
    · rw [List.eq_of_mem_replicate h]; decide
  · simp

/-- One full `driverLoopBody` iteration, **left** move, **ACCEPT**. -/
theorem driverLoopBody_accept_step_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (a b : Symbol) (ntmLeftCodes' : List Symbol) (c : Symbol) (cs : List Symbol) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left)
    (hdecomp : ntmLeftCodes.reverse = a :: b :: ntmLeftCodes')
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    RunTo (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((Symbol.mark :: List.replicate (n - 1) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) :=
  driverLoopBody_run D ntm q [Symbol.blank] _ c cs _ hcells
    (qLeafLoop_accept_step_left D ntm q σ i ntmLeftCodes rightCodes more Kc a b ntmLeftCodes' hn2
      hiD hlcb hlcm hrcb hrcm hns hm hdecomp)

/-- One full `driverLoopBody` iteration, **left** move. -/
theorem driverLoopBody_step_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (a b : Symbol) (ntmLeftCodes' : List Symbol) (c : Symbol) (cs : List Symbol)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left)
    (hdecomp : ntmLeftCodes.reverse = a :: b :: ntmLeftCodes')
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    RunTo (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))) :=
  driverLoopBody_run D ntm q [Symbol.blank] _ c cs _ hcells
    (qLeafLoop_step_left D ntm q σ i q' ntmLeftCodes rightCodes more Kc a b ntmLeftCodes'
      hiD hlcb hlcm hrcb hrcm hns hm hdecomp)

/-- One full `loop_with_exit` iteration, **left** move. -/
theorem driverLoop_one_iter_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (a b : Symbol) (ntmLeftCodes' : List Symbol) (c : Symbol) (cs : List Symbol)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left)
    (hc : c ≠ Symbol.mark)
    (hdecomp : ntmLeftCodes.reverse = a :: b :: ntmLeftCodes')
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, ⟨[Symbol.blank], c, cs⟩⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          headAt [Symbol.blank]
            ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
              ++ Symbol.blank ::
              (ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
                :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
                :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
                :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
                  ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start, ⟨[Symbol.blank], c, cs⟩⟩ j).state
          = MachineState.running qq := by
  have hn : 0 < n := by have := q.isLt; omega
  exact loop_iterate (driverLoopBody D ntm) Symbol.mark ⟨[Symbol.blank], c, cs⟩ _
    (driverLoopBody_step_left D ntm q σ i q' ntmLeftCodes rightCodes more Kc a b ntmLeftCodes' c cs
      hiD hlcb hlcm hrcb hrcm hns hm hdecomp hcells)
    hc
    (driverLoopBody_no_revisit D ntm hn ⟨[Symbol.blank], c, cs⟩)

/-- **The cert-induction step, left move.** `cfgTape k → cfgTape (k+1)`: the flag moves
    left past the last code (`lc = lc' ++ code prev`), so the new head is `prev`, the old
    head cell becomes `code w` joining `rc` (`rc → code w ++ rc`). -/
theorem driverLoop_step_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ prev : Symbol)
    (i : Nat) (q' : Fin n) (lc' rc more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc' ++ code prev, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ lc' ++ code prev, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) (hrcm : ∀ s ∈ rc, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q (lc' ++ code prev) σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q' lc' prev (code (((ntm.choices q σ).drop i).headD rejectTr).write ++ rc)
            (Kc + i + 1) more⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTape q (lc' ++ code prev) σ rc Kc
              (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ j).state
          = MachineState.running qq := by
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q (lc' ++ code prev) σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: (lc' ++ code prev))
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q (lc' ++ code prev) σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hdecomp : (lc' ++ code prev).reverse
      = (code2 prev).2 :: (code2 prev).1 :: lc'.reverse := by
    rw [List.reverse_append, code_eq_code2 prev]; rfl
  have hone := driverLoop_one_iter_left D ntm q σ i q' (lc' ++ code prev) rc more Kc
    (code2 prev).2 (code2 prev).1 lc'.reverse c cs
    hiD hlcb hlcm hrcb hrcm hns hm hc hdecomp (hcs.symm.trans hsplit)
  have hin : cfgTape q (lc' ++ code prev) σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTape headAt; rw [hcs]; rfl
  have hrep : List.replicate (Kc + i + 1 + 2) Symbol.blank
      = List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ List.replicate 1 Symbol.blank := by
    rw [List.replicate_append_replicate, List.replicate_append_replicate]; congr 1; omega
  have hlist :
      (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
        ++ Symbol.blank ::
        (lc'.reverse.reverse ++ Symbol.mark :: (code2 prev).1 :: (code2 prev).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rc ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))
      = cfgList q' lc' prev (code (((ntm.choices q σ).drop i).headD rejectTr).write ++ rc)
          (Kc + i + 1) more := by
    unfold cfgList
    rw [List.reverse_reverse, hrep,
      code_eq_code2 prev, code_eq_code2 (((ntm.choices q σ).drop i).headD rejectTr).write]
    simp [List.append_assoc]
  have hout : headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (lc'.reverse.reverse ++ Symbol.mark :: (code2 prev).1 :: (code2 prev).2
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rc ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))
      = cfgTape q' lc' prev (code (((ntm.choices q σ).drop i).headD rejectTr).write ++ rc)
          (Kc + i + 1) more := by
    unfold cfgTape; rw [hlist]
  rw [hin]; rw [hout] at hone; exact hone

/-- **Semantic bridge, right move (non-edge).** When `right = rh :: rt` (the head has a
    cell to its right), one loop iteration maps the verifier tape for `(running q,
    ⟨left, σ, rh :: rt⟩)` to that for the next ntm config `(running q', ⟨w :: left, rh,
    rt⟩)` — exactly `choiceStep`'s right action `applyMove (tape.write w) right =
    ⟨w :: left, rh, rt⟩`. (The `right = []` edge needs `grow`.) -/
theorem driverLoop_bridge_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (left : List Symbol) (rh : Symbol) (rt more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q (left.reverse.flatMap code) σ ((rh :: rt).flatMap code) Kc
            (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q'
            (((((ntm.choices q σ).drop i).headD rejectTr).write :: left).reverse.flatMap code)
            rh (rt.flatMap code) (Kc + i + 1) more⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTape q (left.reverse.flatMap code) σ ((rh :: rt).flatMap code) Kc
              (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ j).state
          = MachineState.running qq := by
  have hstep := driverLoop_step_right D ntm q σ rh i q' (left.reverse.flatMap code)
    (rt.flatMap code) more Kc hiD
    (fun s hs h => flatMap_code_ne_blank left.reverse (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark left.reverse (h ▸ hs))
    (fun s hs h => flatMap_code_ne_blank (rh :: rt) (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark (rh :: rt) (h ▸ hs))
    hns hm
  rw [show List.flatMap code left.reverse ++ code (((ntm.choices q σ).drop i).headD rejectTr).write
        = List.flatMap code ((((ntm.choices q σ).drop i).headD rejectTr).write :: left).reverse from by
      rw [List.reverse_cons, List.flatMap_append]; simp] at hstep
  exact hstep

/-- **Semantic bridge, left move (non-edge).** When `left = lh :: lt` (the head has a
    cell to its left), one loop iteration maps the verifier tape for `(running q,
    ⟨lh :: lt, σ, right⟩)` to that for the next ntm config `(running q', ⟨lt, lh,
    w :: right⟩)` — exactly `choiceStep`'s left action `applyMove (tape.write w) left =
    ⟨lt, lh, w :: right⟩`. (The `left = []` edge needs `grow`.) -/
theorem driverLoop_bridge_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (lh : Symbol) (lt right more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q ((lh :: lt).reverse.flatMap code) σ (right.flatMap code) Kc
            (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q' (lt.reverse.flatMap code) lh
            (((((ntm.choices q σ).drop i).headD rejectTr).write :: right).flatMap code)
            (Kc + i + 1) more⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTape q ((lh :: lt).reverse.flatMap code) σ (right.flatMap code) Kc
              (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ j).state
          = MachineState.running qq := by
  have hlcb : ∀ s ∈ lt.reverse.flatMap code ++ code lh, s ≠ Symbol.blank := by
    intro s hs h; rcases List.mem_append.mp hs with h1 | h1
    · exact flatMap_code_ne_blank lt.reverse (h ▸ h1)
    · exact code_ne_blank lh (h ▸ h1)
  have hlcm : ∀ s ∈ lt.reverse.flatMap code ++ code lh, s ≠ Symbol.mark := by
    intro s hs h; rcases List.mem_append.mp hs with h1 | h1
    · exact flatMap_code_ne_mark lt.reverse (h ▸ h1)
    · exact code_ne_mark lh (h ▸ h1)
  have hstep := driverLoop_step_left D ntm q σ lh i q' (lt.reverse.flatMap code)
    (right.flatMap code) more Kc hiD hlcb hlcm
    (fun s hs h => flatMap_code_ne_blank right (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark right (h ▸ hs))
    hns hm
  rw [show List.flatMap code (lh :: lt).reverse
        = List.flatMap code lt.reverse ++ code lh from by
      rw [List.reverse_cons, List.flatMap_append]; simp]
  exact hstep

/-- The verifier tape that encodes an ntm configuration `(running q, t)` with separator
    growth `Kc` and remaining cert `cert`. The ntm tape `t = ⟨left, head, right⟩` maps to
    the marked layout: `left` (stored closest-first) reversed-and-coded is the left codes,
    the head is `t.head`, and `right` coded is the right codes. -/
def cfgTapeOf (q : Fin n) (t : Tape) (Kc : Nat) (cert : List Symbol) : Tape :=
  cfgTape q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc cert

/-- **The unified per-step semantic bridge.** One driver loop iteration realises exactly
    `choiceStep`'s tape action `applyMove (t.write tr.write) tr.move` on the verifier
    encoding — for every move. Cases on the chosen transition's move and applies the
    matching `driverLoop_bridge_{stay,right,left}`. The edge hypotheses `hER`/`hEL` (the
    relevant side is nonempty on a right/left move) are what `grow`/pre-allocation
    discharges; everywhere else the head stays inside the materialised region. -/
theorem driverLoop_bridge (D : Nat) (ntm : EffNTM n) (q q' : Fin n) (t : Tape) (i : Nat)
    (more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hns : (((ntm.choices q t.head).drop i).headD rejectTr).nextState = MachineState.running q')
    (hER : (((ntm.choices q t.head).drop i).headD rejectTr).move = Direction.right → t.right ≠ [])
    (hEL : (((ntm.choices q t.head).drop i).headD rejectTr).move = Direction.left → t.left ≠ []) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q t Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q'
            (applyMove (t.write (((ntm.choices q t.head).drop i).headD rejectTr).write)
              (((ntm.choices q t.head).drop i).headD rejectTr).move)
            (Kc + i + 1) more⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTapeOf q t Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ j).state
          = MachineState.running qq := by
  cases hmove : (((ntm.choices q t.head).drop i).headD rejectTr).move with
  | stay =>
    have h := driverLoop_bridge_stay D ntm q t.head i q' t.left t.right more Kc hiD hns hmove
    simpa [cfgTapeOf, applyMove, Tape.write] using h
  | right =>
    obtain ⟨r, rest, hr⟩ := List.exists_cons_of_ne_nil (hER hmove)
    have h := driverLoop_bridge_right D ntm q t.head i q' t.left r rest more Kc hiD hns hmove
    simpa [cfgTapeOf, applyMove, Tape.write, Tape.moveRight, hr] using h
  | left =>
    obtain ⟨lh, lt, hl⟩ := List.exists_cons_of_ne_nil (hEL hmove)
    have h := driverLoop_bridge_left D ntm q t.head i q' lh lt t.right more Kc hiD hns hmove
    simpa [cfgTapeOf, applyMove, Tape.write, Tape.moveLeft, hl] using h

/-- When the `i`-th choice at a running config leads to a running state, `choiceStep`
    equals exactly the bridge's transition `tr := (choices q (read)).drop i |>.headD
    rejectTr` applied: `{running q', applyMove (tape.write tr.write) tr.move}`. (A running
    next-state forces `i < #choices`, so `headD` reads the real `choices[i]` and the
    `[i]?` lookup in `choiceStep` agrees; the reject-default is never hit.) -/
theorem choiceStep_running (ntm : EffNTM n) (c : Config n) (i : Nat) (q q' : Fin n)
    (hq : c.state = MachineState.running q)
    (hns : (((ntm.choices q c.tape.read).drop i).headD rejectTr).nextState
      = MachineState.running q') :
    ntm.choiceStep c i
      = { state := MachineState.running q',
          tape := applyMove
            (c.tape.write (((ntm.choices q c.tape.read).drop i).headD rejectTr).write)
            (((ntm.choices q c.tape.read).drop i).headD rejectTr).move } := by
  have hlt : i < (ntm.choices q c.tape.read).length := by
    rcases Nat.lt_or_ge i (ntm.choices q c.tape.read).length with h | h
    · exact h
    · rw [List.drop_eq_nil_of_le h] at hns
      simp [rejectTr] at hns
  have hidx : (ntm.choices q c.tape.read)[i]?
      = some (((ntm.choices q c.tape.read).drop i).headD rejectTr) := by
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    rw [← List.getElem_cons_drop hlt]; rfl
  rw [EffNTM.choiceStep_running_some ntm c i hq hidx, hns]

/-- **Per-step lemma in `choiceStep` form.** One driver loop iteration takes the verifier
    encoding of a running config `c` to that of `choiceStep ntm c i` — the form the
    `runChoices` induction consumes. Combines `driverLoop_bridge` (the loop realises
    `applyMove`) with `choiceStep_running` (that `applyMove` IS `choiceStep`'s tape). -/
theorem driverLoop_bridge_choiceStep (D : Nat) (ntm : EffNTM n) (c : Config n) (i : Nat)
    (more : List Symbol) (Kc : Nat) (q q' : Fin n)
    (hq : c.state = MachineState.running q)
    (hiD : i < D)
    (hns : (((ntm.choices q c.tape.read).drop i).headD rejectTr).nextState
      = MachineState.running q')
    (hER : (((ntm.choices q c.tape.read).drop i).headD rejectTr).move = Direction.right →
      c.tape.right ≠ [])
    (hEL : (((ntm.choices q c.tape.read).drop i).headD rejectTr).move = Direction.left →
      c.tape.left ≠ []) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q' (ntm.choiceStep c i).tape (Kc + i + 1) more⟩
      ∧ ∀ j ≤ M, ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTapeOf q c.tape Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ j).state
          = MachineState.running qq := by
  have hb := driverLoop_bridge D ntm q q' c.tape i more Kc hiD hns hER hEL
  rw [show (ntm.choiceStep c i).tape
        = applyMove (c.tape.write (((ntm.choices q c.tape.read).drop i).headD rejectTr).write)
            (((ntm.choices q c.tape.read).drop i).headD rejectTr).move
      from by rw [choiceStep_running ntm c i q q' hq hns]]
  exact hb

/-- **Converse of `choiceStep_running`'s premise.** If a step from a running config lands
    in a running state, then the bridge transition `(choices q (read)).drop i |>.headD
    rejectTr` has that running next-state — so a "the path stays running" hypothesis feeds
    the per-step lemma's `hns`. (A `none` lookup would reject; `choiceStep_running_some`
    pins `tr.nextState`, and `headD (drop i) = choices[i] = tr`.) -/
theorem choiceStep_running_imp (ntm : EffNTM n) (c : Config n) (i : Nat) (q q' : Fin n)
    (hq : c.state = MachineState.running q)
    (hc' : (ntm.choiceStep c i).state = MachineState.running q') :
    (((ntm.choices q c.tape.read).drop i).headD rejectTr).nextState
      = MachineState.running q' := by
  cases hidx : (ntm.choices q c.tape.read)[i]? with
  | none =>
    rw [EffNTM.choiceStep_running_none ntm c i hq hidx] at hc'
    simp at hc'
  | some tr =>
    obtain ⟨hlt, htr⟩ := List.getElem?_eq_some_iff.mp hidx
    rw [EffNTM.choiceStep_running_some ntm c i hq hidx] at hc'
    rw [show ((ntm.choices q c.tape.read).drop i).headD rejectTr = tr from by
      rw [← List.getElem_cons_drop hlt]; exact htr]
    exact hc'

/-- Accept analog of `choiceStep_running_imp`: a step from a running config that lands in
    `halted accept` makes the bridge transition's next-state `halted accept`. -/
theorem choiceStep_accept_imp (ntm : EffNTM n) (c : Config n) (i : Nat) (q : Fin n)
    (hq : c.state = MachineState.running q)
    (hc' : (ntm.choiceStep c i).state = MachineState.halted HaltState.accept) :
    (((ntm.choices q c.tape.read).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept := by
  cases hidx : (ntm.choices q c.tape.read)[i]? with
  | none =>
    rw [EffNTM.choiceStep_running_none ntm c i hq hidx] at hc'
    simp at hc'
  | some tr =>
    obtain ⟨hlt, htr⟩ := List.getElem?_eq_some_iff.mp hidx
    rw [EffNTM.choiceStep_running_some ntm c i hq hidx] at hc'
    rw [show ((ntm.choices q c.tape.read).drop i).headD rejectTr = tr from by
      rw [← List.getElem_cons_drop hlt]; exact htr]
    exact hc'

-- ============================================================================
-- Padding maintenance: one step shrinks each tape side by at most one cell.
-- (So a tape pre-padded with ≥ |run| blanks per side keeps both sides nonempty
-- throughout the run — discharging the bridge's `hER`/`hEL` edge hypotheses.)
-- ============================================================================

/-- A single tape move drops the left side by at most one cell. -/
theorem applyMove_left_length_ge (t : Tape) (d : Direction) :
    t.left.length - 1 ≤ (applyMove t d).left.length := by
  cases d with
  | stay => simp only [applyMove]; omega
  | right =>
    rcases hr : t.right with _ | ⟨r, rest⟩ <;>
      simp only [applyMove, Tape.moveRight, hr, List.length_cons] <;> omega
  | left =>
    rcases hl : t.left with _ | ⟨s, rest⟩ <;>
      simp only [applyMove, Tape.moveLeft, hl, List.length_cons] <;> omega

/-- A single tape move drops the right side by at most one cell. -/
theorem applyMove_right_length_ge (t : Tape) (d : Direction) :
    t.right.length - 1 ≤ (applyMove t d).right.length := by
  cases d with
  | stay => simp only [applyMove]; omega
  | right =>
    rcases hr : t.right with _ | ⟨r, rest⟩ <;>
      simp only [applyMove, Tape.moveRight, hr, List.length_cons] <;> omega
  | left =>
    rcases hl : t.left with _ | ⟨s, rest⟩ <;>
      simp only [applyMove, Tape.moveLeft, hl, List.length_cons] <;> omega

/-- `Tape.write` preserves both side lengths (only the head changes). -/
@[simp] theorem write_left_length (t : Tape) (s : Symbol) :
    (t.write s).left = t.left := rfl
@[simp] theorem write_right_length (t : Tape) (s : Symbol) :
    (t.write s).right = t.right := rfl

/-- One `choiceStep` drops the left side by at most one cell (every branch: halted/reject
    keep `c.tape`; a real transition does one `applyMove`, and `write` preserves lengths). -/
theorem choiceStep_left_length_ge (ntm : EffNTM n) (c : Config n) (i : Nat) :
    c.tape.left.length - 1 ≤ (ntm.choiceStep c i).tape.left.length := by
  rcases hs : c.state with q | hh
  · cases hidx : (ntm.choices q c.tape.read)[i]? with
    | none => rw [EffNTM.choiceStep_running_none ntm c i hs hidx]; exact Nat.sub_le _ _
    | some tr =>
      rw [EffNTM.choiceStep_running_some ntm c i hs hidx]
      have := applyMove_left_length_ge (c.tape.write tr.write) tr.move
      simpa using this
  · rw [EffNTM.choiceStep_halted ntm c i hs]; exact Nat.sub_le _ _

/-- One `choiceStep` drops the right side by at most one cell. -/
theorem choiceStep_right_length_ge (ntm : EffNTM n) (c : Config n) (i : Nat) :
    c.tape.right.length - 1 ≤ (ntm.choiceStep c i).tape.right.length := by
  rcases hs : c.state with q | hh
  · cases hidx : (ntm.choices q c.tape.read)[i]? with
    | none => rw [EffNTM.choiceStep_running_none ntm c i hs hidx]; exact Nat.sub_le _ _
    | some tr =>
      rw [EffNTM.choiceStep_running_some ntm c i hs hidx]
      have := applyMove_right_length_ge (c.tape.write tr.write) tr.move
      simpa using this
  · rw [EffNTM.choiceStep_halted ntm c i hs]; exact Nat.sub_le _ _

-- ============================================================================
-- Padding maintenance, upper bound: one step grows the TOTAL tape (left+right)
-- by at most one cell. (So after replaying `is`, the simulated tape is no larger
-- than the start tape plus `|is|` cells — the basis for the per-iteration step
-- bound in `B_loop`, since each cfgTape code region is `2 ×` a tape side.)
-- ============================================================================

/-- A single tape move grows the total tape (left+right) by at most one cell. -/
theorem applyMove_total_length_le (t : Tape) (d : Direction) :
    (applyMove t d).left.length + (applyMove t d).right.length
      ≤ t.left.length + t.right.length + 1 := by
  cases d with
  | stay => simp only [applyMove]; omega
  | right =>
    rcases hr : t.right with _ | ⟨r, rest⟩ <;>
      simp only [applyMove, Tape.moveRight, hr, List.length_cons] <;> omega
  | left =>
    rcases hl : t.left with _ | ⟨s, rest⟩ <;>
      simp only [applyMove, Tape.moveLeft, hl, List.length_cons] <;> omega

/-- One `choiceStep` grows the total tape by at most one cell. -/
theorem choiceStep_total_length_le (ntm : EffNTM n) (c : Config n) (i : Nat) :
    (ntm.choiceStep c i).tape.left.length + (ntm.choiceStep c i).tape.right.length
      ≤ c.tape.left.length + c.tape.right.length + 1 := by
  rcases hs : c.state with q | hh
  · cases hidx : (ntm.choices q c.tape.read)[i]? with
    | none => rw [EffNTM.choiceStep_running_none ntm c i hs hidx]; exact Nat.le_succ _
    | some tr =>
      rw [EffNTM.choiceStep_running_some ntm c i hs hidx]
      have := applyMove_total_length_le (c.tape.write tr.write) tr.move
      simpa using this
  · rw [EffNTM.choiceStep_halted ntm c i hs]; exact Nat.le_succ _

/-- Replaying `cs` grows the total tape by at most `|cs|`. -/
theorem runChoices_total_length_le (ntm : EffNTM n) :
    ∀ (cs : List Nat) (c : Config n),
      (ntm.runChoices c cs).tape.left.length + (ntm.runChoices c cs).tape.right.length
        ≤ c.tape.left.length + c.tape.right.length + cs.length := by
  intro cs
  induction cs with
  | nil => intro c; simp
  | cons i is' ih =>
      intro c
      rw [EffNTM.runChoices_cons]
      have h1 := choiceStep_total_length_le ntm c i
      have h2 := ih (ntm.choiceStep c i)
      simp only [List.length_cons]; omega

-- ============================================================================
-- The cert (as symbols on the tape) and the cumulative separator growth.
-- ============================================================================

/-- The choice sequence `is` written on the verifier tape: each index `i` as the unary
    block `1^i 0`, concatenated. (`Symbol` form of `encodeChoiceSeq`.) -/
def encSym (is : List Nat) : List Symbol :=
  is.flatMap (fun i => List.replicate i Symbol.one ++ [Symbol.zero])

/-- Total separator growth after replaying `is`: each step `i` grows it by `i + 1`. -/
def sumPlus (is : List Nat) : Nat :=
  is.foldr (fun i acc => i + 1 + acc) 0

@[simp] theorem encSym_nil : encSym [] = [] := rfl
@[simp] theorem sumPlus_nil : sumPlus [] = 0 := rfl

theorem encSym_cons (i : Nat) (is : List Nat) :
    encSym (i :: is) = List.replicate i Symbol.one ++ Symbol.zero :: encSym is := by
  simp [encSym, List.flatMap_cons]

theorem sumPlus_cons (i : Nat) (is : List Nat) :
    sumPlus (i :: is) = i + 1 + sumPlus is := rfl

theorem encSym_append (xs ys : List Nat) :
    encSym (xs ++ ys) = encSym xs ++ encSym ys := by
  simp [encSym, List.flatMap_append]

theorem encSym_singleton (i : Nat) :
    encSym [i] = List.replicate i Symbol.one ++ [Symbol.zero] := by
  simp [encSym]

/-- **The driver loop replays an entire running choice sequence.** Given a choice list
    `is` whose every prefix leaves the ntm running, with each index `< D` and a tape padded
    with `≥ |is|` cells per side (so the head never escapes the materialised region), the
    driver loop carries the verifier encoding of `c` to that of `ntm.runChoices c is`,
    consuming `encSym is` and growing the separator by `sumPlus is`. Induction on `is`, each
    step = `driverLoop_bridge_choiceStep`; padding maintained by `choiceStep_*_length_ge`,
    `hns` supplied by `choiceStep_running_imp`. -/
theorem driverLoop_runMany (D : Nat) (ntm : EffNTM n) :
    ∀ (is : List Nat) (c : Config n) (q : Fin n) (Kc : Nat) (more : List Symbol),
    c.state = MachineState.running q →
    (∀ k, k ≤ is.length → ∃ qk, (ntm.runChoices c (is.take k)).state = MachineState.running qk) →
    (∀ i ∈ is, i < D) →
    is.length ≤ c.tape.left.length → is.length ≤ c.tape.right.length →
    ∃ M qf, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf qf (ntm.runChoices c is).tape (Kc + sumPlus is) more⟩
      ∧ (ntm.runChoices c is).state = MachineState.running qf
      ∧ ∀ j, j ≤ M → ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ j).state = MachineState.running qq := by
  intro is
  induction is with
  | nil =>
    intro c q Kc more hq _ _ _ _
    refine ⟨0, q, ?_, ?_, ?_⟩
    · simp [EffNTM.runChoices]
    · simpa [EffNTM.runChoices] using hq
    · intro j hj
      obtain rfl : j = 0 := Nat.le_zero.1 hj
      exact ⟨(driverLoopBody D ntm).start, rfl⟩
  | cons i rest ih =>
    intro c q Kc more hq hrun hbound hpadL hpadR
    obtain ⟨q1, hq1⟩ := hrun 1 (by simp)
    have hq1' : (ntm.choiceStep c i).state = MachineState.running q1 := hq1
    have hns := choiceStep_running_imp ntm c i q q1 hq hq1'
    have hiD : i < D := hbound i (by simp)
    have hRne : c.tape.right ≠ [] := by
      intro h; rw [h] at hpadR; simp at hpadR
    have hLne : c.tape.left ≠ [] := by
      intro h; rw [h] at hpadL; simp at hpadL
    obtain ⟨M1, hstep1, hpre1⟩ :=
      driverLoop_bridge_choiceStep D ntm c i (encSym rest ++ more) Kc q q1 hq hiD hns
        (fun _ => hRne) (fun _ => hLne)
    have hrun' : ∀ k, k ≤ rest.length →
        ∃ qk, (ntm.runChoices (ntm.choiceStep c i) (rest.take k)).state
          = MachineState.running qk := by
      intro k hk
      have h := hrun (k + 1) (by simp; omega)
      rwa [show (i :: rest).take (k + 1) = i :: rest.take k from rfl,
        show ntm.runChoices c (i :: rest.take k)
          = ntm.runChoices (ntm.choiceStep c i) (rest.take k) from rfl] at h
    have hpadL' : rest.length ≤ (ntm.choiceStep c i).tape.left.length := by
      have := choiceStep_left_length_ge ntm c i; simp only [List.length_cons] at hpadL; omega
    have hpadR' : rest.length ≤ (ntm.choiceStep c i).tape.right.length := by
      have := choiceStep_right_length_ge ntm c i; simp only [List.length_cons] at hpadR; omega
    obtain ⟨M2, qf, hstep2, hstate2, hpre2⟩ :=
      ih (ntm.choiceStep c i) q1 (Kc + i + 1) more hq1'
        hrun' (fun i' hi' => hbound i' (List.mem_cons_of_mem _ hi')) hpadL' hpadR'
    have hin : encSym (i :: rest) ++ more
        = List.replicate i Symbol.one ++ Symbol.zero :: (encSym rest ++ more) := by
      rw [encSym_cons, List.append_assoc]; rfl
    have hrc : ntm.runChoices c (i :: rest) = ntm.runChoices (ntm.choiceStep c i) rest := rfl
    refine ⟨M1 + M2, qf, ?_, ?_, ?_⟩
    · rw [hin, steps_add, hstep1, hstep2, hrc, sumPlus_cons]
      congr 2; omega
    · rw [hrc]; exact hstate2
    · intro j hj
      rw [hin]
      by_cases hjm : j ≤ M1
      · exact hpre1 j hjm
      · obtain ⟨j', rfl⟩ : ∃ j', j = M1 + j' := ⟨j - M1, by omega⟩
        rw [steps_add, hstep1]
        exact hpre2 j' (by omega)

/-- **The accept exit.** Since the driver loop's `exit_sym` is `mark`, whenever the loop
    re-enters (at `driverLoopBody.start`) with the head reading `mark`, it halt-accepts in
    one step (`step_loop_with_exit_exit`). The accept leaf will arrange exactly this: write
    `mark` to the q-region first cell on the ntm's halt-accept, so the next re-entry exits.
    (`mark` never appears as the q-region first cell during a running step — that cell is
    the thermometer's `one`/`zero` — so no running step exits prematurely.) -/
theorem driverLoop_exit_on_mark (D : Nat) (ntm : EffNTM n) (L rest : List Symbol) :
    ∃ M, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, ⟨L, Symbol.mark, rest⟩⟩ M
      = ⟨MachineState.halted HaltState.accept, ⟨L, Symbol.mark, rest⟩⟩ := by
  refine ⟨1, ?_⟩
  simp only [steps_succ, steps_zero]
  exact step_loop_with_exit_exit (driverLoopBody D ntm) Symbol.mark ⟨L, Symbol.mark, rest⟩ rfl

/-- **The accept step (stay move): the loop HALT-ACCEPTS.** From the pre-accept config
    `cfgTape q lc σ rc Kc cert` whose `i`-th choice resolves to `halted accept`, the loop
    runs one body iteration (writing the `mark`-region q-region, halt-accepting on `mark`),
    is redirected to re-entry, then `driverLoop_exit_on_mark` fires. Ties the whole
    accept-step stack to a halt-accept. -/
theorem driverLoop_accept_stay (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (lc rc more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) (hrcm : ∀ s ∈ rc, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTape headAt; rw [hcs]; rfl
  have hn : 0 < n := by omega
  obtain ⟨M1, h1, _⟩ := loop_iterate (driverLoopBody D ntm) Symbol.mark ⟨[Symbol.blank], c, cs⟩ _
    (driverLoopBody_accept_step_stay D ntm q σ i lc rc more Kc c cs hn2 hiD hlcb hlcm hrcb hrcm
      hns hm (hcs.symm.trans hsplit))
    hc (driverLoopBody_no_revisit D ntm hn ⟨[Symbol.blank], c, cs⟩)
  obtain ⟨M2, h2⟩ := driverLoop_exit_on_mark D ntm [Symbol.blank]
    (List.replicate (n - 1) Symbol.zero ++ Symbol.blank ::
      (lc.reverse.reverse ++ Symbol.mark ::
        (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
        :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
        :: (rc ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)))
  exact ⟨M1 + M2, _, by rw [hin, steps_add, h1]; exact h2⟩

/-- **Factored accept closer.** Given a body run that halt-accepts with the head on the
    q-region first cell `mark` (`headAt [blank] (mark :: markRest)`), the loop runs that
    iteration (`loop_iterate`), is redirected to re-entry, and exits-accept
    (`driverLoop_exit_on_mark`). Move-independent — reused by the right/left accept steps. -/
theorem driverLoop_accept_from_body (D : Nat) (ntm : EffNTM n) (c : Symbol)
    (cs markRest : List Symbol) (hn : 0 < n) (hc : c ≠ Symbol.mark)
    (hbody : RunTo (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
        (headAt [Symbol.blank] (Symbol.mark :: markRest))) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, ⟨[Symbol.blank], c, cs⟩⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
  obtain ⟨M1, h1, _⟩ := loop_iterate (driverLoopBody D ntm) Symbol.mark ⟨[Symbol.blank], c, cs⟩ _
    hbody hc (driverLoopBody_no_revisit D ntm hn ⟨[Symbol.blank], c, cs⟩)
  obtain ⟨M2, h2⟩ := driverLoop_exit_on_mark D ntm [Symbol.blank] markRest
  exact ⟨M1 + M2, _, by rw [steps_add, h1]; exact h2⟩

/-- **The accept step (right move): the loop HALT-ACCEPTS.** -/
theorem driverLoop_accept_right (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (lc rc more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) (hrcm : ∀ s ∈ rc, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTape headAt; rw [hcs]; rfl
  have hn : 0 < n := by omega
  have hbody := driverLoopBody_accept_step_right D ntm q σ i lc rc more Kc c cs hn2 hiD hlcb hlcm
    hrcb hrcm hns hm (hcs.symm.trans hsplit)
  rw [hin]
  exact driverLoop_accept_from_body D ntm c cs _ hn hc hbody

/-- **The accept step (left move): the loop HALT-ACCEPTS.** Needs a left code `[a,b]` at
    the head's immediate left (`lc.reverse = a :: b :: lc'`). -/
theorem driverLoop_accept_left (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (lc rc more : List Symbol) (Kc : Nat) (a b : Symbol) (lc' : List Symbol)
    (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) (hrcm : ∀ s ∈ rc, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left)
    (hdecomp : lc.reverse = a :: b :: lc') :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTape headAt; rw [hcs]; rfl
  have hn : 0 < n := by omega
  have hbody := driverLoopBody_accept_step_left D ntm q σ i lc rc more Kc a b lc' c cs hn2 hiD
    hlcb hlcm hrcb hrcm hns hm hdecomp (hcs.symm.trans hsplit)
  rw [hin]
  exact driverLoop_accept_from_body D ntm c cs _ hn hc hbody

/-- **The unified accept step.** From `cfgTapeOf q t Kc cert` whose `i`-th choice resolves
    to `halted accept`, the loop HALT-ACCEPTS — for every move. Cases on the move and
    dispatches to `driverLoop_accept_{stay,right,left}` (the `Tape`-code representation
    discharges the side-conditions; the left move needs `t.left ≠ []` for the left code). -/
theorem driverLoop_accept (D : Nat) (ntm : EffNTM n) (q : Fin n) (t : Tape) (i : Nat)
    (more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hns : (((ntm.choices q t.head).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hEL : (((ntm.choices q t.head).drop i).headD rejectTr).move = Direction.left →
      t.left ≠ []) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q t Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
  unfold cfgTapeOf
  cases hmove : (((ntm.choices q t.head).drop i).headD rejectTr).move with
  | stay =>
    exact driverLoop_accept_stay D ntm q t.head i (t.left.reverse.flatMap code)
      (t.right.flatMap code) more Kc hn2 hiD
      (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
      (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
      hns hmove
  | right =>
    exact driverLoop_accept_right D ntm q t.head i (t.left.reverse.flatMap code)
      (t.right.flatMap code) more Kc hn2 hiD
      (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
      (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
      hns hmove
  | left =>
    obtain ⟨lh, lt, hl⟩ := List.exists_cons_of_ne_nil (hEL hmove)
    have hdecomp : (t.left.reverse.flatMap code).reverse
        = (code2 lh).2 :: (code2 lh).1 :: (lt.reverse.flatMap code).reverse := by
      rw [hl]
      simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.reverse_append, code_eq_code2 lh, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append]
    exact driverLoop_accept_left D ntm q t.head i (t.left.reverse.flatMap code)
      (t.right.flatMap code) more Kc (code2 lh).2 (code2 lh).1 (lt.reverse.flatMap code).reverse
      hn2 hiD
      (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
      (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
      hns hmove hdecomp

/-- **The verifier accepts an accepting choice sequence.** Given a running prefix `is`
    (every prefix running, post-prefix running `qf`, indices `< D`, tape padded) followed by
    a final choice `lastIdx` that makes the whole run `halt accept`, the driver loop carries
    the verifier encoding `cfgTapeOf q c.tape Kc (encSym (is ++ [lastIdx]) ++ more)` to a
    HALT-ACCEPT. Combines `driverLoop_runMany` (prefix) with `driverLoop_accept` (last step,
    `hns` from `choiceStep_accept_imp`). The heart of the forward correctness. -/
theorem driverLoop_accepts (D : Nat) (ntm : EffNTM n) (is : List Nat) (lastIdx : Nat)
    (c : Config n) (q qf : Fin n) (Kc : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hq : c.state = MachineState.running q)
    (hrun : ∀ k, k ≤ is.length →
      ∃ qk, (ntm.runChoices c (is.take k)).state = MachineState.running qk)
    (hqf : (ntm.runChoices c is).state = MachineState.running qf)
    (hiD : ∀ i ∈ is, i < D) (hlast : lastIdx < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (haccept : (ntm.runChoices c (is ++ [lastIdx])).state = MachineState.halted HaltState.accept)
    (hEL : (((ntm.choices qf (ntm.runChoices c is).tape.head).drop lastIdx).headD rejectTr).move
        = Direction.left → (ntm.runChoices c is).tape.left ≠ []) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym (is ++ [lastIdx]) ++ more)⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
  obtain ⟨M1, qf', h1, hstate1, _⟩ := driverLoop_runMany D ntm is c q Kc
    (encSym [lastIdx] ++ more) hq hrun hiD hpadL hpadR
  have hqfeq : qf' = qf := MachineState.running.inj (hstate1.symm.trans hqf)
  subst hqfeq
  have hcs : (ntm.choiceStep (ntm.runChoices c is) lastIdx).state
      = MachineState.halted HaltState.accept := by
    have h := haccept; rw [EffNTM.runChoices_append] at h; exact h
  have haccept' := choiceStep_accept_imp ntm (ntm.runChoices c is) lastIdx qf' hstate1 hcs
  obtain ⟨M2, tout, h2⟩ := driverLoop_accept D ntm qf' (ntm.runChoices c is).tape lastIdx more
    (Kc + sumPlus is) hn2 hlast haccept' hEL
  refine ⟨M1 + M2, tout, ?_⟩
  rw [show encSym (is ++ [lastIdx]) ++ more = encSym is ++ (encSym [lastIdx] ++ more) from by
    rw [encSym_append, List.append_assoc]]
  rw [steps_add, h1, show encSym [lastIdx] ++ more
      = List.replicate lastIdx Symbol.one ++ Symbol.zero :: more from by
    rw [encSym_singleton]; simp]
  exact h2

/-- **The setup machine** — bridges the decode output to the loop input (modulo padding).
    From the marked layout `⟨lc.reverse, mark, code hd ++ rc ++ blank :: blank :: cert⟩`
    (head ON the mark, no q-region) reach `cfgTape q lc hd rc 0 cert` (head on the q-region
    first cell, thermometer `1^q 0^(n-q)` + delimiter written). `walkLeftToBlank` (mark →
    boundary) · `walkLeftN n` (make room) · `writeQInit q` (lay the thermometer) ·
    `toQRegionStart` (reposition). The codes/cert region already coincides. -/
def setupQ (q : Fin n) :=
  seq walkLeftToBlank (seq (walkLeftN n) (seq (@writeQInit n q.val) toQRegionStart))

theorem setupQ_run (q : Fin n) (lc rc cert : List Symbol) (hd : Symbol)
    (hlc : ∀ s ∈ lc, s ≠ Symbol.blank) :
    RunTo (setupQ q)
      ⟨lc.reverse, Symbol.mark, code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert⟩
      (cfgTape q lc hd rc 0 cert) := by
  have hqlt : q.val < n := q.isLt
  have hlcrev : ∀ s ∈ lc.reverse, s ≠ Symbol.blank := fun s hs => hlc s (List.mem_reverse.1 hs)
  have s1 : RunTo walkLeftToBlank
      ⟨lc.reverse, Symbol.mark, code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨[], Symbol.blank, lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert)⟩ := by
    have h := runBounded_to_run
      (walkLeftToBlank_runBounded lc.reverse (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert)
        Symbol.mark (by decide) hlcrev (Nat.le_refl _))
    rw [show lc.reverse.reverse ++ [Symbol.mark] ++ (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert)
        = lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert) from by
      rw [List.reverse_reverse, List.append_assoc]; rfl] at h
    exact h
  have s2 := walkLeftN_run n (lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert))
  have s3 := writeQInit_run q.val []
    (lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert)) (Nat.le_of_lt hqlt)
  rw [List.append_nil] at s3
  have hther_nb : ∀ s ∈ List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero,
      s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h <;> rw [List.eq_of_mem_replicate h] <;> decide
  have hther_ne : List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero ≠ [] := by
    intro h
    have : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).length = 0 := by
      rw [h]; rfl
    rw [List.length_append, List.length_replicate, List.length_replicate] at this; omega
  have s4 := toQRegionStart_run'
    (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero)
    (lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert)) hther_nb hther_ne
  rw [show (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).reverse
      = List.replicate (n - q.val) Symbol.zero ++ List.replicate q.val Symbol.one from by
    rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]] at s4
  have hchain := RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 s4))
  have hcfglist : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero)
      ++ Symbol.blank :: (lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert))
      = cfgList q lc hd rc 0 cert := by
    unfold cfgList; simp [List.append_assoc]
  rw [hcfglist] at hchain
  exact hchain

-- ============================================================================
-- SOUNDNESS (backward direction): the reject stack
--
-- Mirror of the accept stack but terminating in `halted reject`. The reject leaf
-- `contApplyLeafOf tr (halted reject) = rejectTMn 0` halt-rejects in place (no
-- apply / no q'-write), so the reject stack is LIGHTER than the accept stack.
-- ============================================================================

/-- A deterministic-TM run that halts-REJECT leaving tape `tout`, running throughout.
    The reject analog of `RunTo`. -/
def RunToReject {n : Nat} (M : TM n) (t tout : Tape) : Prop :=
  ∃ N, steps M ⟨MachineState.running M.start, t⟩ N =
        ⟨MachineState.halted HaltState.reject, tout⟩ ∧
    ∀ i < N, ∃ q, (steps M ⟨MachineState.running M.start, t⟩ i).state = MachineState.running q

/-- A one-step halt-reject is a `RunToReject`. -/
theorem RunToReject.ofStep {n : Nat} (M : TM n) {t tout : Tape}
    (h : step M ⟨MachineState.running M.start, t⟩ =
          ⟨MachineState.halted HaltState.reject, tout⟩) : RunToReject M t tout := by
  refine ⟨1, h, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨M.start, rfl⟩

/-- The reject corner machine `rejectTMn 0` halt-rejects immediately, tape unchanged. -/
theorem rejectTMn_runReject (t : Tape) : RunToReject (rejectTMn 0) t t := by
  refine RunToReject.ofStep (rejectTMn 0) ?_
  show (⟨MachineState.halted HaltState.reject, applyMove (t.write t.read) Direction.stay⟩
        : Config 1) = ⟨MachineState.halted HaltState.reject, t⟩
  show (⟨MachineState.halted HaltState.reject, t.write t.read⟩ : Config 1)
     = ⟨MachineState.halted HaltState.reject, t⟩
  congr 1

/-- **`seq` reject composition (left rejects).** If `M₁` reject-runs, so does `seq M₁ M₂`
    (`M₂` never starts). The reject passes through `seq`'s `liftTransitionLeftRedirect`
    (only `halted accept` is redirected; `halted reject` lifts to `halted reject`). -/
theorem RunToReject.seqL {n m : Nat} {M₁ : TM n} {M₂ : TM m} {t tout : Tape}
    (h1 : RunToReject M₁ t tout) : RunToReject (seq M₁ M₂) t tout := by
  obtain ⟨N, hN, hNrun⟩ := h1
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hN; exact absurd (congrArg Config.state hN) (by simp)
    | succ j => exact ⟨j, rfl⟩
  obtain ⟨q_j, hq_j⟩ := hNrun j (by omega)
  have hmatch := steps_seq_left_match M₁ M₂ ⟨MachineState.running M₁.start, t⟩ j
    (fun i hi => hNrun i (by omega))
  -- M₁'s last step (the reject step), decomposed.
  have hsm : step M₁ (steps M₁ ⟨MachineState.running M₁.start, t⟩ j)
      = { state := (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read).nextState,
          tape := applyMove ((steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.write
                    (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read).write)
                    (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read).move } := by
    unfold step; rw [hq_j]
  have hlast : step M₁ (steps M₁ ⟨MachineState.running M₁.start, t⟩ j)
      = ⟨MachineState.halted HaltState.reject, tout⟩ := hN
  have hns : (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read).nextState
      = MachineState.halted HaltState.reject := by
    have := congrArg Config.state hlast; rw [hsm] at this; exact this
  have htp : applyMove ((steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.write
      (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read).write)
      (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read).move = tout := by
    have := congrArg Config.tape hlast; rw [hsm] at this; exact this
  have hseqj : steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ j
      = ⟨liftStateLeft m (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).state,
          (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape⟩ := hmatch
  refine ⟨j + 1, ?_, ?_⟩
  · show step (seq M₁ M₂) (steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ j) = _
    rw [hseqj, hq_j]
    show step (seq M₁ M₂)
        ⟨MachineState.running (liftFinLeft m q_j),
          (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape⟩ = _
    rw [step_seq_left M₁ M₂ q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape]
    show (⟨(liftTransitionLeftRedirect m M₂.start
            (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read)).nextState, _⟩
          : Config (n + m)) = _
    rw [show (liftTransitionLeftRedirect m M₂.start
            (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read)).nextState
          = MachineState.halted HaltState.reject from by
        unfold liftTransitionLeftRedirect; rw [hns]; rfl, htp]
  · intro i hi
    obtain rfl | hpos : i = 0 ∨ 0 < i := by omega
    · exact ⟨(seq M₁ M₂).start, rfl⟩
    · have hst : (⟨MachineState.running (seq M₁ M₂).start, t⟩ : Config (n + m))
          = ⟨liftStateLeft m (⟨MachineState.running M₁.start, t⟩ : Config n).state,
              (⟨MachineState.running M₁.start, t⟩ : Config n).tape⟩ := rfl
      rw [hst, steps_seq_left_match M₁ M₂ ⟨MachineState.running M₁.start, t⟩ i
        (fun i' hi' => hNrun i' (by omega))]
      obtain ⟨q, hq⟩ := hNrun i (by omega)
      exact ⟨liftFinLeft m q, by rw [hq]; rfl⟩

/-- **`seq` reject composition (left accepts, right rejects).** If `M₁` runs-to-accept
    (handing control to `M₂`) and `M₂` then reject-runs, `seq M₁ M₂` reject-runs. -/
theorem RunToReject.seqAR {n m : Nat} {M₁ : TM n} {M₂ : TM m} {t tmid tout : Tape}
    (h1 : RunTo M₁ t tmid) (h2 : RunToReject M₂ tmid tout) :
    RunToReject (seq M₁ M₂) t tout := by
  obtain ⟨N, hN, hNrun⟩ := h1
  obtain ⟨K, hK, hKrun⟩ := h2
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hN; exact absurd (congrArg Config.state hN) (by simp)
    | succ j => exact ⟨j, rfl⟩
  have h_run1 : ∀ i ≤ j, ∃ q,
      (steps M₁ ⟨MachineState.running M₁.start, t⟩ i).state = MachineState.running q :=
    fun i hi => hNrun i (by omega)
  have h_acc1 : (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j + 1)).state =
      MachineState.halted HaltState.accept := congrArg Config.state hN
  have h_tape1 : (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j + 1)).tape = tmid :=
    congrArg Config.tape hN
  have hredirect : steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ (j + 1)
      = ⟨MachineState.running (liftFinRight n M₂.start), tmid⟩ :=
    steps_seq_redirect_config M₁ M₂ ⟨MachineState.running M₁.start, t⟩ tmid j h_run1 h_acc1 h_tape1
  refine ⟨(j + 1) + K, ?_, ?_⟩
  · rw [steps_add, hredirect]
    have hright : steps (seq M₁ M₂)
        ⟨liftStateRight n (MachineState.running M₂.start : MachineState m), tmid⟩ K
        = ⟨liftStateRight n (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ K).state,
            (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ K).tape⟩ :=
      steps_seq_right_match M₁ M₂ ⟨MachineState.running M₂.start, tmid⟩ K
    rw [show (⟨MachineState.running (liftFinRight n M₂.start), tmid⟩ : Config (n + m))
          = ⟨liftStateRight n (MachineState.running M₂.start : MachineState m), tmid⟩ from rfl,
        hright, hK]
    rfl
  · intro i hi
    rcases Nat.lt_or_ge i (j + 1) with h_lt | h_ge
    · obtain rfl | hpos : i = 0 ∨ 0 < i := by omega
      · exact ⟨(seq M₁ M₂).start, rfl⟩
      · have hst : (⟨MachineState.running (seq M₁ M₂).start, t⟩ : Config (n + m))
            = ⟨liftStateLeft m (⟨MachineState.running M₁.start, t⟩ : Config n).state,
                (⟨MachineState.running M₁.start, t⟩ : Config n).tape⟩ := rfl
        rw [hst, steps_seq_left_match M₁ M₂ ⟨MachineState.running M₁.start, t⟩ i
          (fun i' hi' => h_run1 i' (by omega))]
        obtain ⟨q, hq⟩ := h_run1 i (by omega)
        exact ⟨liftFinLeft m q, by rw [hq]; rfl⟩
    · obtain ⟨d, rfl⟩ : ∃ d, i = (j + 1) + d := ⟨i - (j + 1), by omega⟩
      rw [steps_add, hredirect]
      have hd_lt : d < K := by omega
      rw [show (⟨MachineState.running (liftFinRight n M₂.start), tmid⟩ : Config (n + m))
            = ⟨liftStateRight n (MachineState.running M₂.start : MachineState m), tmid⟩ from rfl,
          steps_seq_right_match M₁ M₂ ⟨MachineState.running M₂.start, tmid⟩ d]
      obtain ⟨q, hq⟩ := hKrun d hd_lt
      exact ⟨liftFinRight n q, by rw [hq]; rfl⟩

/-- **`dispatch_by_bit` reject-transport (zero branch).** Reading `zero`, the dispatcher
    reject-runs iff `m_zero` reject-runs. (Mirror of `dispatch_zero_run`; the
    `step_dispatch_zero_region` match preserves `halted h` for any `h`.) -/
theorem dispatch_zero_runR {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (t tout : Tape) (hread : t.read = Symbol.zero) (hrun : RunToReject m_zero t tout) :
    RunToReject (dispatch_by_bit m_zero m_one) t tout := by
  obtain ⟨N, hhalt, hrunning⟩ := hrun
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hhalt; exact absurd (congrArg Config.state hhalt) (by simp)
    | succ j => exact ⟨j, rfl⟩
  have hstart : steps (dispatch_by_bit m_zero m_one)
      ⟨MachineState.running (dispatch_by_bit m_zero m_one).start, t⟩ 1
      = ⟨liftZ (MachineState.running m_zero.start : MachineState n_zero), t⟩ := by
    show step (dispatch_by_bit m_zero m_one) ⟨MachineState.running ⟨0, by omega⟩, t⟩ = _
    rw [step_dispatch_by_bit_zero m_zero m_one t hread]; rfl
  obtain ⟨qj, hqj⟩ := hrunning j (by omega)
  have hsm : step m_zero (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j)
      = { state := (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).nextState,
          tape := applyMove ((steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.write
                    (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).write)
                    (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).move } := by
    unfold step; rw [hqj]
  have hlast : step m_zero (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j)
      = ⟨MachineState.halted HaltState.reject, tout⟩ := hhalt
  have hns : (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).nextState
      = MachineState.halted HaltState.reject := by
    have := congrArg Config.state hlast; rw [hsm] at this; exact this
  have htp : applyMove ((steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.write
      (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).write)
      (m_zero.transition qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape.read).move = tout := by
    have := congrArg Config.tape hlast; rw [hsm] at this; exact this
  refine ⟨j + 2, ?_, ?_⟩
  · rw [show j + 2 = 1 + (j + 1) from by omega, steps_add, hstart, steps_succ,
        steps_dispatch_zero_match m_zero m_one ⟨MachineState.running m_zero.start, t⟩ j
          (fun i hi => hrunning i (by omega)), hqj]
    show step (dispatch_by_bit m_zero m_one)
        ⟨MachineState.running ⟨1 + qj.val, by have := qj.isLt; omega⟩,
         (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape⟩ = _
    rw [step_dispatch_zero_region m_zero m_one qj (steps m_zero ⟨MachineState.running m_zero.start, t⟩ j).tape,
        hns, htp]
  · intro i hi
    rcases i with _ | i
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · rw [show i + 1 = 1 + i from by omega, steps_add, hstart,
          steps_dispatch_zero_match m_zero m_one ⟨MachineState.running m_zero.start, t⟩ i
            (fun i' hi' => hrunning i' (by omega))]
      obtain ⟨qi, hqi⟩ := hrunning i (by omega)
      rw [hqi]
      exact ⟨⟨1 + qi.val, by have := qi.isLt; omega⟩, rfl⟩

/-- **`dispatch_by_bit` reject-transport (one branch).** Mirror of `dispatch_one_run`. -/
theorem dispatch_one_runR {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (t tout : Tape) (hread : t.read = Symbol.one) (hrun : RunToReject m_one t tout) :
    RunToReject (dispatch_by_bit m_zero m_one) t tout := by
  obtain ⟨N, hhalt, hrunning⟩ := hrun
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hhalt; exact absurd (congrArg Config.state hhalt) (by simp)
    | succ j => exact ⟨j, rfl⟩
  have hstart : steps (dispatch_by_bit m_zero m_one)
      ⟨MachineState.running (dispatch_by_bit m_zero m_one).start, t⟩ 1
      = ⟨liftO (MachineState.running m_one.start : MachineState n_one), t⟩ := by
    show step (dispatch_by_bit m_zero m_one) ⟨MachineState.running ⟨0, by omega⟩, t⟩ = _
    rw [step_dispatch_by_bit_one m_zero m_one t hread]; rfl
  obtain ⟨qj, hqj⟩ := hrunning j (by omega)
  have hsm : step m_one (steps m_one ⟨MachineState.running m_one.start, t⟩ j)
      = { state := (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).nextState,
          tape := applyMove ((steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.write
                    (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).write)
                    (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).move } := by
    unfold step; rw [hqj]
  have hlast : step m_one (steps m_one ⟨MachineState.running m_one.start, t⟩ j)
      = ⟨MachineState.halted HaltState.reject, tout⟩ := hhalt
  have hns : (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).nextState
      = MachineState.halted HaltState.reject := by
    have := congrArg Config.state hlast; rw [hsm] at this; exact this
  have htp : applyMove ((steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.write
      (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).write)
      (m_one.transition qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape.read).move = tout := by
    have := congrArg Config.tape hlast; rw [hsm] at this; exact this
  refine ⟨j + 2, ?_, ?_⟩
  · rw [show j + 2 = 1 + (j + 1) from by omega, steps_add, hstart, steps_succ,
        steps_dispatch_one_match m_zero m_one ⟨MachineState.running m_one.start, t⟩ j
          (fun i hi => hrunning i (by omega)), hqj]
    show step (dispatch_by_bit m_zero m_one)
        ⟨MachineState.running ⟨1 + n_zero + qj.val, by have := qj.isLt; omega⟩,
         (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape⟩ = _
    rw [step_dispatch_one_region m_zero m_one qj (steps m_one ⟨MachineState.running m_one.start, t⟩ j).tape,
        hns, htp]
  · intro i hi
    rcases i with _ | i
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · rw [show i + 1 = 1 + i from by omega, steps_add, hstart,
          steps_dispatch_one_match m_zero m_one ⟨MachineState.running m_one.start, t⟩ i
            (fun i' hi' => hrunning i' (by omega))]
      obtain ⟨qi, hqi⟩ := hrunning i (by omega)
      rw [hqi]
      exact ⟨⟨1 + n_zero + qi.val, by have := qi.isLt; omega⟩, rfl⟩

/-- **One loop iteration ending in REJECT.** If `body` reject-runs from `tin` (head not
    the exit symbol, never revisiting its start), then `loop_with_exit body exit_sym`
    halt-rejects: the loop mirrors the body (the reject leaf is non-accept, so the
    exit/redirect clauses never fire; the body's `halted reject` passes through). -/
theorem loop_iterate_reject {m : Nat} (body : TM m) (exit_sym : Symbol) (tin tout : Tape)
    (hrun : RunToReject body tin tout)
    (hstart : tin.read ≠ exit_sym)
    (hnorev : ∀ i, 0 < i →
      (steps body ⟨MachineState.running body.start, tin⟩ i).state ≠ MachineState.running body.start) :
    ∃ M, steps (loop_with_exit body exit_sym) ⟨MachineState.running body.start, tin⟩ M
        = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  obtain ⟨N, hcfg, hpre⟩ := hrun
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; rw [steps_zero] at hcfg; exact absurd (congrArg Config.state hcfg) (by simp)
    · exact h
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  have h_run : ∀ i ≤ j, ∃ q,
      (steps body ⟨MachineState.running body.start, tin⟩ i).state = MachineState.running q :=
    fun i hi => hpre i (by omega)
  have h_noexit : ∀ i ≤ j, ¬((steps body ⟨MachineState.running body.start, tin⟩ i).state
      = MachineState.running body.start
      ∧ (steps body ⟨MachineState.running body.start, tin⟩ i).tape.read = exit_sym) := by
    rintro i _ ⟨hs, hr⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp only [steps_zero] at hr; exact hstart hr
    · exact hnorev i h0 hs
  have h_match := steps_loop_with_exit_match body exit_sym ⟨MachineState.running body.start, tin⟩ j
    h_run (fun i hi => h_noexit i (Nat.le_of_lt hi))
  obtain ⟨q_j, hq_j⟩ := h_run j (Nat.le_refl j)
  have h_rej_tr : (body.transition q_j
      (steps body ⟨MachineState.running body.start, tin⟩ j).tape.read).nextState
      = MachineState.halted HaltState.reject := by
    have h : (steps body ⟨MachineState.running body.start, tin⟩ (j + 1)).state
        = MachineState.halted HaltState.reject := congrArg Config.state hcfg
    rw [steps_succ] at h; unfold step at h; rw [hq_j] at h; exact h
  have h_nonacc : (body.transition q_j
      (steps body ⟨MachineState.running body.start, tin⟩ j).tape.read).nextState
      ≠ MachineState.halted HaltState.accept := by
    rw [h_rej_tr]; intro hh; injection hh with hh'; exact absurd hh' (by decide)
  have h_noexit_cfg : ¬ (q_j = body.start
      ∧ (steps body ⟨MachineState.running body.start, tin⟩ j).tape.read = exit_sym) := by
    intro ⟨hq, hr⟩
    exact h_noexit j (Nat.le_refl j) ⟨by rw [hq_j, hq], hr⟩
  refine ⟨j + 1, ?_⟩
  rw [steps_succ, h_match, step_loop_with_exit_match body exit_sym
    (steps body ⟨MachineState.running body.start, tin⟩ j) q_j hq_j h_noexit_cfg h_nonacc]
  exact hcfg

-- ============================================================================
-- Reject descent + per-step reject runs (mirror the running/accept layers)
-- ============================================================================

/-- **Index descent (reject version).** Mirror of `resolveApplyFQ_descends`: descend `i`
    levels, then the `i`-th leaf reject-runs. -/
theorem resolveApplyFQ_descends_reject :
    ∀ (i D : Nat) (cl : List (Transition n)) (L more : List Symbol)
      (c : Symbol) (cs : List Symbol) (tout : Tape),
      i < D →
      c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more →
      RunToReject (contApplyLeafOf ((cl.drop i).headD rejectTr) ((cl.drop i).headD rejectTr).nextState)
        ⟨List.replicate i Symbol.blank ++ L, Symbol.zero, more⟩ tout →
      RunToReject (resolveApplyFQ D cl) ⟨L, c, cs⟩ tout := by
  intro i
  induction i with
  | zero =>
      intro D cl L more c cs tout hiD hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunToReject (dispatch_by_bit
              (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
            ⟨L, Symbol.zero, more⟩ tout
      exact dispatch_zero_runR _ _ _ _ rfl hrun
  | succ k ih =>
      intro D cl L more c cs tout hiD hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunToReject (dispatch_by_bit
              (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
            ⟨L, Symbol.one, List.replicate k Symbol.one ++ Symbol.zero :: more⟩ tout
      refine dispatch_one_runR _ _ _ _ rfl ?_
      have hne : List.replicate k Symbol.one ++ Symbol.zero :: more ≠ [] := by
        simp [List.append_eq_nil_iff]
      obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
      rw [hcs']
      have hdrop : cl.tail.drop k = cl.drop (k + 1) := by
        cases cl with
        | nil => simp
        | cons a cl'' => rfl
      have hrep : List.replicate k Symbol.blank ++ (Symbol.blank :: L)
          = List.replicate (k + 1) Symbol.blank ++ L := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have ihrun : RunToReject (contApplyLeafOf ((cl.tail.drop k).headD rejectTr)
            ((cl.tail.drop k).headD rejectTr).nextState)
          ⟨List.replicate k Symbol.blank ++ (Symbol.blank :: L), Symbol.zero, more⟩ tout := by
        rw [hdrop, hrep]; exact hrun
      have hih := ih D' cl.tail (Symbol.blank :: L) more c' cs' tout (by omega) hcs'.symm ihrun
      refine RunToReject.seqAR (RunTo.ofStep (writeAndHalt Symbol.blank Direction.right)
        (step_writeAndHalt Symbol.blank Direction.right _)) ?_
      exact hih

/-- **`resolveApplyFQ` correctness (reject case).** When the resolved transition has
    `nextState = halted reject`, the leaf is `rejectTMn 0`, which halt-rejects in place
    (NO apply / NO q'-write). So `resolveApplyFQ` reject-runs to the post-descent tape. -/
theorem resolveApplyFQ_reject_run (D : Nat) (cl : List (Transition n)) (i : Nat) (σ : Symbol)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (c : Symbol) (cs : List Symbol)
    (hiD : i < D)
    (hcells : c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.halted HaltState.reject) :
    RunToReject (resolveApplyFQ D cl)
      ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
          ++ Symbol.mark :: markLeft, c, cs⟩
      ⟨List.replicate i Symbol.blank ++ (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse
          ++ (code σ).reverse ++ Symbol.mark :: markLeft), Symbol.zero, more⟩ := by
  refine resolveApplyFQ_descends_reject i D cl
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft) more c cs _ hiD hcells ?_
  rw [hns]
  exact rejectTMn_runReject _

/-- **`simStepCLQ` correctness (reject case).** `markToChoicesSkip` (RunTo) then
    `resolveApplyFQ` reject-runs. Mirror of `simStepCLQ_accept_run` (no apply needed). -/
theorem simStepCLQ_reject_run (D : Nat) (cl : List (Transition n)) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.halted HaltState.reject) :
    RunToReject (simStepCLQ D cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate i Symbol.blank ++ (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse
          ++ (code σ).reverse ++ Symbol.mark :: markLeft), Symbol.zero, more⟩ := by
  obtain ⟨c, cs, hcs⟩ :
      ∃ c cs, List.replicate i Symbol.one ++ Symbol.zero :: more = c :: cs := by
    cases hh : List.replicate i Symbol.one ++ Symbol.zero :: more with
    | nil => exact absurd hh (by simp)
    | cons a as => exact ⟨a, as, rfl⟩
  have ha : (code2 σ).1 ≠ Symbol.blank := by cases σ <;> decide
  have hb : (code2 σ).2 ≠ Symbol.blank := by cases σ <;> decide
  have hc : c ≠ Symbol.blank := by
    have hcs' := hcs
    cases i with
    | zero => simp only [List.replicate_zero, List.nil_append] at hcs'
              injection hcs' with h _; rw [← h]; decide
    | succ i' => rw [List.replicate_succ, List.cons_append] at hcs'
                 injection hcs' with h _; rw [← h]; decide
  have hcode : code σ ++ rightCodes = (code2 σ).1 :: (code2 σ).2 :: rightCodes := by
    rw [code_eq_code2]; rfl
  have hrev : (code σ).reverse = [(code2 σ).2, (code2 σ).1] := by cases σ <;> rfl
  have hmtc := markToChoicesSkip_run (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc c cs
    ha hb hrcb hc
  have hra := resolveApplyFQ_reject_run D cl i σ rightCodes markLeft more Kc c cs
    hiD hcs.symm hns
  unfold simStepCLQ
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more) from by rw [hcode]]
  rw [hcs]
  rw [← hrev] at hmtc
  exact RunToReject.seqAR hmtc hra

/-- **`simStepQ` correctness (reject case).** Parametric over the inner reject run, just
    like `simStepQ_run`: the σ-dispatch routes to the right `simStepCLQ` leaf. -/
theorem simStepQ_reject_run (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (rightCodes markLeft cert : List Symbol) (Kc : Nat) (tout : Tape)
    (hsc : RunToReject (simStepCLQ D (ntm.choices q σ))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ tout) :
    RunToReject (simStepQ D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
        ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ tout := by
  unfold simStepQ
  cases σ with
  | zero =>
      refine RunToReject.seqAR (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_runR _ _ _ _ rfl ?_
      refine RunToReject.seqAR (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_runR _ _ _ _ rfl ?_
      exact RunToReject.seqAR (backToMark_run markLeft Symbol.zero Symbol.zero
        (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc
  | one =>
      refine RunToReject.seqAR (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_runR _ _ _ _ rfl ?_
      refine RunToReject.seqAR (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_runR _ _ _ _ rfl ?_
      exact RunToReject.seqAR (backToMark_run markLeft Symbol.one Symbol.one
        (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc
  | blank =>
      refine RunToReject.seqAR (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_runR _ _ _ _ rfl ?_
      refine RunToReject.seqAR (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_runR _ _ _ _ rfl ?_
      exact RunToReject.seqAR (backToMark_run markLeft Symbol.zero Symbol.one
        (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc
  | mark =>
      refine RunToReject.seqAR (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_one_runR _ _ _ _ rfl ?_
      refine RunToReject.seqAR (RunTo.ofStep moveRightOnce (step_moveRightOnce _)) ?_
      refine dispatch_zero_runR _ _ _ _ rfl ?_
      exact RunToReject.seqAR (backToMark_run markLeft Symbol.one Symbol.zero
        (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc

/-- **`simStepQ` reject step.** Chains `simStepQ_reject_run` ∘ `simStepCLQ_reject_run`:
    resolving `(ntm.choices q σ)[i]` lands on `halted reject`, so the verifier reject-runs. -/
theorem simStepQ_reject_applies (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.reject) :
    RunToReject (simStepQ D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate i Symbol.blank ++ (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse
          ++ (code σ).reverse ++ Symbol.mark :: markLeft), Symbol.zero, more⟩ :=
  simStepQ_reject_run D ntm q σ rightCodes markLeft
    (List.replicate i Symbol.one ++ Symbol.zero :: more) Kc _
    (simStepCLQ_reject_run D (ntm.choices q σ) σ i rightCodes markLeft more Kc hiD hrcb hns)

/-- **`qLeafQ` reject run** (parametric). Walk right to the flag (`walkRightToMark`, RunTo),
    then `simStepQ` reject-runs. Mirror of `qLeafQ_run`. -/
theorem qLeafQ_reject_run (D : Nat) (ntm : EffNTM n) (q : Fin n)
    (L pre rest : List Symbol) (tout : Tape)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (hsimstep : RunToReject (simStepQ D ntm q)
        ⟨pre.reverse ++ Symbol.zero :: L, Symbol.mark, rest⟩ tout) :
    RunToReject (qLeafQ D ntm q) ⟨L, Symbol.zero, pre ++ Symbol.mark :: rest⟩ tout :=
  RunToReject.seqAR
    (runBounded_to_run
      (walkRightToMark_runBounded L pre Symbol.zero rest (by decide) hpre (Nat.le_refl _)))
    hsimstep

/-- **`qLeafLoop` reject run** (parametric). The leaf `qLeafQ` reject-runs, so the trailing
    `toQRegionStart` never starts — `seqL` passes the reject through. -/
theorem qLeafLoop_reject_run (D : Nat) (ntm : EffNTM n) (q : Fin n) (tin tout : Tape)
    (h : RunToReject (qLeafQ D ntm q) tin tout) :
    RunToReject (qLeafLoop D ntm q) tin tout :=
  RunToReject.seqL h

/-- **q-dispatch reject descent.** Mirror of `loopDispatchB_descends`: reading `1^k 0`,
    descend `k` levels and the `k`-th state's leaf `qLeafLoop` reject-runs. -/
theorem loopDispatchB_descends_reject (D : Nat) (ntm : EffNTM n) (dq : Fin n) :
    ∀ (k : Nat) (qs : List (Fin n)) (L more : List Symbol) (c : Symbol) (cs : List Symbol)
      (tout : Tape),
      k < qs.length →
      c :: cs = List.replicate k Symbol.one ++ Symbol.zero :: more →
      RunToReject (qLeafLoop D ntm ((qs.drop k).headD dq))
        ⟨List.replicate k Symbol.one ++ L, Symbol.zero, more⟩ tout →
      RunToReject (loopDispatchB D ntm qs).2 ⟨L, c, cs⟩ tout := by
  intro k
  induction k with
  | zero =>
      intro qs L more c cs tout hk hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunToReject (dispatch_by_bit (qLeafLoop D ntm q)
                (seq moveRightOnce (loopDispatchB D ntm qs').2)) ⟨L, Symbol.zero, more⟩ tout
          exact dispatch_zero_runR _ _ _ _ rfl hrun
  | succ j ih =>
      intro qs L more c cs tout hk hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunToReject (dispatch_by_bit (qLeafLoop D ntm q)
                (seq moveRightOnce (loopDispatchB D ntm qs').2))
                ⟨L, Symbol.one, List.replicate j Symbol.one ++ Symbol.zero :: more⟩ tout
          refine dispatch_one_runR _ _ _ _ rfl ?_
          have hne : List.replicate j Symbol.one ++ Symbol.zero :: more ≠ [] := by
            simp [List.append_eq_nil_iff]
          obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
          rw [hcs']
          have hrep : List.replicate j Symbol.one ++ (Symbol.one :: L)
              = List.replicate (j + 1) Symbol.one ++ L := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          have ihrun : RunToReject (qLeafLoop D ntm ((qs'.drop j).headD dq))
              ⟨List.replicate j Symbol.one ++ (Symbol.one :: L), Symbol.zero, more⟩ tout := by
            rw [hrep]; exact hrun
          refine RunToReject.seqAR (RunTo.ofStep moveRightOnce (step_moveRightOnce _))
            (ih qs' (Symbol.one :: L) more c' cs' tout
              (by simp only [List.length_cons] at hk; omega) hcs'.symm ihrun)

/-- **`driverLoopBody` reject run** (parametric). Reading the q-region `1^q 0` runs
    `qLeafLoop D ntm q`, which reject-runs. Mirror of `driverLoopBody_run`. -/
theorem driverLoopBody_reject_run (D : Nat) (ntm : EffNTM n) (q : Fin n) (L more : List Symbol)
    (c : Symbol) (cs : List Symbol) (tout : Tape)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero :: more)
    (hleaf : RunToReject (qLeafLoop D ntm q)
        ⟨List.replicate q.val Symbol.one ++ L, Symbol.zero, more⟩ tout) :
    RunToReject (driverLoopBody D ntm) ⟨L, c, cs⟩ tout := by
  have hlt : q.val < (List.finRange n).length := by
    simp only [List.length_finRange]; exact q.isLt
  refine loopDispatchB_descends_reject D ntm q q.val (List.finRange n) L more c cs tout
    (by simp only [List.length_finRange]; exact q.isLt) hcells ?_
  have he : ((List.finRange n).drop q.val).headD q = q := by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hlt]
    simp [List.getElem_finRange]
  rw [he]; exact hleaf

/-- **The reject step (cfgTape form): the loop HALT-REJECTS.** From `cfgTape q lc σ rc Kc cert`
    whose `i`-th choice resolves to `halted reject`, the body descends to the reject leaf
    `rejectTMn 0` and halt-rejects; `loop_with_exit` passes the reject through
    (`loop_iterate_reject`). Move-INDEPENDENT — the reject leaf ignores `tr.move` (no apply,
    no q'-write), so unlike the accept step there is no per-move split. -/
theorem driverLoop_reject_tape (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (lc rc more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) (hrcm : ∀ s ∈ rc, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.reject) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTape headAt; rw [hcs]; rfl
  have hn : 0 < n := by omega
  have hpre : ∀ s ∈ List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc,
      s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  have hsimstep := simStepQ_reject_applies D ntm q σ i rc
    ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc).reverse
      ++ Symbol.zero :: (List.replicate q.val Symbol.one ++ [Symbol.blank])) more Kc hiD hrcb hns
  have hqleafq := qLeafQ_reject_run D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
    (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more)) _ hpre hsimstep
  have hleaf := qLeafLoop_reject_run D ntm q _ _ hqleafq
  have hbody := driverLoopBody_reject_run D ntm q [Symbol.blank] _ c cs _
    (hcs.symm.trans hsplit) hleaf
  obtain ⟨M, hM⟩ := loop_iterate_reject (driverLoopBody D ntm) Symbol.mark
    ⟨[Symbol.blank], c, cs⟩ _ hbody hc
    (driverLoopBody_no_revisit D ntm hn ⟨[Symbol.blank], c, cs⟩)
  exact ⟨M, _, by rw [hin]; exact hM⟩

/-- **The unified reject step (cfgTapeOf form): the loop HALT-REJECTS.** From `cfgTapeOf q t
    Kc cert` whose `i`-th choice resolves to `halted reject`, the loop halt-rejects — for
    every move (no move-split, no edge hypotheses: the reject leaf neither moves nor writes). -/
theorem driverLoop_reject (D : Nat) (ntm : EffNTM n) (q : Fin n) (t : Tape) (i : Nat)
    (more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hns : (((ntm.choices q t.head).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.reject) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q t Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  unfold cfgTapeOf
  exact driverLoop_reject_tape D ntm q t.head i (t.left.reverse.flatMap code)
    (t.right.flatMap code) more Kc hn2 hiD
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
    hns

/-- **Reject analog of `choiceStep_accept_imp`.** A step from a running config that lands in
    `halted reject` makes the bridge transition's next-state `halted reject`. Unlike the
    accept case, the `none` (out-of-range index) branch is NOT a contradiction — it also
    yields `halted reject`, and there `(drop i).headD rejectTr = rejectTr` whose next-state
    is `halted reject` by definition. -/
theorem choiceStep_reject_imp (ntm : EffNTM n) (c : Config n) (i : Nat) (q : Fin n)
    (hq : c.state = MachineState.running q)
    (hc' : (ntm.choiceStep c i).state = MachineState.halted HaltState.reject) :
    (((ntm.choices q c.tape.read).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.reject := by
  cases hidx : (ntm.choices q c.tape.read)[i]? with
  | none =>
    have hge : (ntm.choices q c.tape.read).length ≤ i := List.getElem?_eq_none_iff.mp hidx
    rw [List.drop_eq_nil_of_le hge]
    rfl
  | some tr =>
    obtain ⟨hlt, htr⟩ := List.getElem?_eq_some_iff.mp hidx
    rw [EffNTM.choiceStep_running_some ntm c i hq hidx] at hc'
    rw [show ((ntm.choices q c.tape.read).drop i).headD rejectTr = tr from by
      rw [← List.getElem_cons_drop hlt]; exact htr]
    exact hc'

/-- **The verifier REJECTS a rejecting choice sequence.** Given a running prefix `is`
    followed by a final choice `lastIdx` that makes the whole run `halt reject`, the driver
    loop carries the verifier encoding to a HALT-REJECT. Combines `driverLoop_runMany`
    (prefix) with `driverLoop_reject` (last step, `hns` from `choiceStep_reject_imp`). The
    reject companion of `driverLoop_accepts`; needs no edge hypothesis (the reject leaf
    neither moves nor writes). -/
theorem driverLoop_rejects (D : Nat) (ntm : EffNTM n) (is : List Nat) (lastIdx : Nat)
    (c : Config n) (q qf : Fin n) (Kc : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hq : c.state = MachineState.running q)
    (hrun : ∀ k, k ≤ is.length →
      ∃ qk, (ntm.runChoices c (is.take k)).state = MachineState.running qk)
    (hqf : (ntm.runChoices c is).state = MachineState.running qf)
    (hiD : ∀ i ∈ is, i < D) (hlast : lastIdx < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hreject : (ntm.runChoices c (is ++ [lastIdx])).state = MachineState.halted HaltState.reject) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym (is ++ [lastIdx]) ++ more)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  obtain ⟨M1, qf', h1, hstate1, _⟩ := driverLoop_runMany D ntm is c q Kc
    (encSym [lastIdx] ++ more) hq hrun hiD hpadL hpadR
  have hqfeq : qf' = qf := MachineState.running.inj (hstate1.symm.trans hqf)
  subst hqfeq
  have hcs : (ntm.choiceStep (ntm.runChoices c is) lastIdx).state
      = MachineState.halted HaltState.reject := by
    have h := hreject; rw [EffNTM.runChoices_append] at h; exact h
  have hreject' := choiceStep_reject_imp ntm (ntm.runChoices c is) lastIdx qf' hstate1 hcs
  obtain ⟨M2, tout, h2⟩ := driverLoop_reject D ntm qf' (ntm.runChoices c is).tape lastIdx more
    (Kc + sumPlus is) hn2 hlast hreject'
  refine ⟨M1 + M2, tout, ?_⟩
  rw [show encSym (is ++ [lastIdx]) ++ more = encSym is ++ (encSym [lastIdx] ++ more) from by
    rw [encSym_append, List.append_assoc]]
  rw [steps_add, h1, show encSym [lastIdx] ++ more
      = List.replicate lastIdx Symbol.one ++ Symbol.zero :: more from by
    rw [encSym_singleton]; simp]
  exact h2

-- ============================================================================
-- Determinism core (sub-piece 3c): a deterministic TM reaches at most one halt
-- ============================================================================

/-- **Reject persistence.** Once `M` halt-rejects (at step `K`), it stays halt-rejected. -/
theorem steps_reject_mono {m : Nat} (M : TM m) (c : Config m) {K B : Nat} (hKB : K ≤ B)
    (h : (steps M c K).state = MachineState.halted HaltState.reject) :
    (steps M c B).state = MachineState.halted HaltState.reject := by
  obtain ⟨d, rfl⟩ : ∃ d, B = K + d := ⟨B - K, by omega⟩
  rw [steps_add, steps_halted_fixed M (steps M c K) ⟨HaltState.reject, h⟩ d, h]

/-- **Determinism exclusivity.** A deterministic TM cannot reach BOTH `halted accept` and
    `halted reject` from the same configuration: a halted config is a fixed point, so at any
    step past both halt times the state would have to be both — a contradiction. The crux of
    the soundness wrap-up: it converts the reject/exhaustion cases into "the loop does not
    accept", so a loop halt-accept forces the ntm-accept case. -/
theorem steps_accept_reject_excl {m : Nat} (M : TM m) (c : Config m) {K K' : Nat}
    (hacc : (steps M c K).state = MachineState.halted HaltState.accept)
    (hrej : (steps M c K').state = MachineState.halted HaltState.reject) : False := by
  have hB1 : (steps M c (K + K')).state = MachineState.halted HaltState.accept :=
    steps_accept_mono M c (Nat.le_add_right K K') hacc
  have hB2 : (steps M c (K + K')).state = MachineState.halted HaltState.reject :=
    steps_reject_mono M c (Nat.le_add_left K' K) hrej
  rw [hB1] at hB2; injection hB2 with h; exact absurd h (by decide)

/-- **The loop does not accept once it rejects.** Specialisation of `steps_accept_reject_excl`
    to the driver loop: if the loop halt-rejects (from `driverLoop_rejects` / `_exhausts`),
    then no step count makes it halt-accept. -/
theorem driverLoop_not_accept_of_reject (D : Nat) (ntm : EffNTM n) (tin : Tape)
    {Mr : Nat} {tr : Tape}
    (hrej : steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, tin⟩ Mr
      = ⟨MachineState.halted HaltState.reject, tr⟩) :
    ∀ (Ma : Nat) (ta : Tape),
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, tin⟩ Ma
        ≠ ⟨MachineState.halted HaltState.accept, ta⟩ := by
  intro Ma ta hacc
  exact steps_accept_reject_excl (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    ⟨MachineState.running (driverLoopBody D ntm).start, tin⟩
    (congrArg Config.state hacc) (congrArg Config.state hrej)

-- ============================================================================
-- runChoices analysis (machine-free): running-prefix + first-reject decomposition
-- ============================================================================

/-- **Running prefix.** If replaying `is` ends running, every prefix `is.take k` is running
    too (replay is sticky at halts: a halted prefix would make the whole run halted). Supplies
    `driverLoop_{accepts,rejects}`'s `hrun` from a single end-state fact. -/
theorem runChoices_running_prefix (ntm : EffNTM n) (c : Config n) (is : List Nat) (qf : Fin n)
    (hqf : (ntm.runChoices c is).state = MachineState.running qf) :
    ∀ k, k ≤ is.length →
      ∃ qk, (ntm.runChoices c (is.take k)).state = MachineState.running qk := by
  intro k _
  rcases hstate : (ntm.runChoices c (is.take k)).state with q' | h
  · exact ⟨q', rfl⟩
  · exfalso
    have hsplit : is = is.take k ++ is.drop k := (List.take_append_drop k is).symm
    rw [hsplit, EffNTM.runChoices_append, EffNTM.runChoices_halted ntm _ _ hstate, hstate] at hqf
    exact absurd hqf (by simp)

/-- **First-reject decomposition.** If replaying `is` from a running config ends `halted
    reject`, split `is = pre ++ lastIdx :: suf` where `pre` keeps the run running (ending in
    some `qf`) and the next step `lastIdx` makes it `halted reject`. Feeds `driverLoop_rejects`
    (the `lastIdx` step) and, with `runChoices_running_prefix`, its `hrun`. -/
theorem runChoices_first_reject (ntm : EffNTM n) :
    ∀ (c : Config n) (q : Fin n) (is : List Nat),
      c.state = MachineState.running q →
      (ntm.runChoices c is).state = MachineState.halted HaltState.reject →
      ∃ (pre : List Nat) (lastIdx : Nat) (suf : List Nat) (qf : Fin n),
        is = pre ++ lastIdx :: suf ∧
        (ntm.runChoices c pre).state = MachineState.running qf ∧
        (ntm.runChoices c (pre ++ [lastIdx])).state = MachineState.halted HaltState.reject := by
  intro c q is
  induction is generalizing c q with
  | nil =>
      intro hq hrej
      rw [EffNTM.runChoices_nil, hq] at hrej
      exact absurd hrej (by simp)
  | cons i is' ih =>
      intro hq hrej
      rw [EffNTM.runChoices_cons] at hrej
      rcases hcs : (ntm.choiceStep c i).state with q1 | h
      · obtain ⟨pre, lastIdx, suf, qf, hpre_eq, hqf, hlast⟩ := ih (ntm.choiceStep c i) q1 hcs hrej
        refine ⟨i :: pre, lastIdx, suf, qf, by rw [hpre_eq]; rfl, ?_, ?_⟩
        · rw [EffNTM.runChoices_cons]; exact hqf
        · rw [List.cons_append, EffNTM.runChoices_cons]; exact hlast
      · cases h with
        | accept =>
            exfalso
            rw [EffNTM.runChoices_halted ntm _ _ hcs, hcs] at hrej
            exact absurd hrej (by simp)
        | reject =>
            exact ⟨[], i, is', q, rfl, by rw [EffNTM.runChoices_nil]; exact hq,
              by rw [List.nil_append, EffNTM.runChoices_cons, EffNTM.runChoices_nil]; exact hcs⟩

/-- **The loop rejects whenever the full replay rejects.** If replaying the whole choice
    sequence `is` from a running `c` ends `halted reject`, the driver loop halt-rejects on the
    full-`is` verifier tape. Combines `runChoices_first_reject` (split off the running prefix +
    rejecting step) with `driverLoop_rejects`, absorbing the suffix `encSym suf` into `more`. -/
theorem driverLoop_rejects_of_run (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hrej : (ntm.runChoices c is).state = MachineState.halted HaltState.reject) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  obtain ⟨pre, lastIdx, suf, qf, his_eq, hqf, hlast⟩ :=
    runChoices_first_reject ntm c q is hq hrej
  have hrun := runChoices_running_prefix ntm c pre qf hqf
  have hpreD : ∀ i ∈ pre, i < D :=
    fun i hi => hiD i (by rw [his_eq]; exact List.mem_append_left _ hi)
  have hlastD : lastIdx < D :=
    hiD lastIdx (by rw [his_eq]; exact List.mem_append_right _ (List.mem_cons_self ..))
  have hprelen : pre.length ≤ is.length := by
    rw [his_eq, List.length_append, List.length_cons]; omega
  have hpadL' : pre.length ≤ c.tape.left.length := Nat.le_trans hprelen hpadL
  have hpadR' : pre.length ≤ c.tape.right.length := Nat.le_trans hprelen hpadR
  obtain ⟨M, tout, h⟩ := driverLoop_rejects D ntm pre lastIdx c q qf Kc
    (encSym suf ++ more) hn2 hq hrun hqf hpreD hlastD hpadL' hpadR' hlast
  refine ⟨M, tout, ?_⟩
  rw [show encSym is ++ more = encSym (pre ++ [lastIdx]) ++ (encSym suf ++ more) from by
    rw [his_eq]
    simp only [encSym, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]]
  exact h

/-- **Loop soundness (modulo the exhaustion case).** The determinism wrap-up (sub-piece 3c):
    if the driver loop halt-ACCEPTS on the full-`is` verifier tape, then replaying `is` ends
    `halted accept` — i.e. the ntm accepts. Case on `(runChoices c is).state`:
    - `halted accept`: that IS the conclusion;
    - `halted reject`: `driverLoop_rejects_of_run` makes the loop halt-reject, contradicting
      halt-accept by determinism (`driverLoop_not_accept_of_reject`);
    - `running qf` (cert exhausted, ntm still running): the supplied `hexhaust` makes the loop
      halt-reject, again contradicting by determinism.
    `hexhaust` is the ONLY remaining input — discharged by the cert-end-sentinel gadget
    (`driverLoop_exhausts`, sub-piece 3b). Everything else here is proved. -/
theorem loop_sound_of_exhaust (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hexhaust : ∀ qf, (ntm.runChoices c is).state = MachineState.running qf →
      ∃ Mr tr, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ Mr
        = ⟨MachineState.halted HaltState.reject, tr⟩)
    {Ma : Nat} {ta : Tape}
    (hacc : steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ Ma
      = ⟨MachineState.halted HaltState.accept, ta⟩) :
    (ntm.runChoices c is).state = MachineState.halted HaltState.accept := by
  rcases hst : (ntm.runChoices c is).state with qf | h
  · obtain ⟨Mr, tr, hrej⟩ := hexhaust qf hst
    exact absurd hacc (driverLoop_not_accept_of_reject D ntm _ hrej Ma ta)
  · cases h with
    | accept => rfl
    | reject =>
        obtain ⟨Mr, tr, hrej⟩ :=
          driverLoop_rejects_of_run D ntm is c q Kc more hn2 hq hiD hpadL hpadR hst
        exact absurd hacc (driverLoop_not_accept_of_reject D ntm _ hrej Ma ta)

-- ============================================================================
-- Sub-piece 3b: cert-EXHAUSTION ⟹ reject, via a trailing `[one]` sentinel.
--
-- KEY (no new alphabet symbol needed): append a lone `one` after the choices.
-- On exhaustion the index-reader lands on this `one`, `resolveApplyFQ` recurses
-- once (erase→moveRight) onto the implicit `blank`, and `dispatch_by_bit` on
-- `blank` halt-REJECTS. So an exhausted cert provably rejects.
-- ============================================================================

/-- `resolveApplyFQ` reading a `blank` index cell halt-REJECTS: `D = 0` is `rejectTMn 0`;
    `D = D'+1` is a `dispatch_by_bit` whose blank-branch is the defensive halt-reject. -/
theorem resolveApplyFQ_blank_reject (D : Nat) (cl : List (Transition n)) (L rest : List Symbol) :
    RunToReject (resolveApplyFQ D cl) ⟨L, Symbol.blank, rest⟩ ⟨L, Symbol.blank, rest⟩ := by
  cases D with
  | zero => exact rejectTMn_runReject _
  | succ D' =>
      refine RunToReject.ofStep (resolveApplyFQ (D' + 1) cl) ?_
      show step (dispatch_by_bit (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
          (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
          ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, rest⟩⟩ = _
      exact step_dispatch_by_bit_blank _ _ ⟨L, Symbol.blank, rest⟩ rfl

/-- **Sentinel reject.** `resolveApplyFQ (D'+1)` reading the cert-end sentinel `one` (last
    cell) halt-REJECTS: dispatch on `one` recurses (`writeAndHalt blank right` lands on the
    implicit `blank`), and `resolveApplyFQ D'` on that `blank` rejects. -/
theorem resolveApplyFQ_one_reject (D' : Nat) (cl : List (Transition n)) (L : List Symbol) :
    RunToReject (resolveApplyFQ (D' + 1) cl) ⟨L, Symbol.one, []⟩
      ⟨Symbol.blank :: L, Symbol.blank, []⟩ := by
  show RunToReject (dispatch_by_bit (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
      (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
      ⟨L, Symbol.one, []⟩ _
  refine dispatch_one_runR _ _ _ _ rfl ?_
  have hw : RunTo (writeAndHalt Symbol.blank Direction.right) ⟨L, Symbol.one, []⟩
      ⟨Symbol.blank :: L, Symbol.blank, []⟩ := by
    refine RunTo.ofStep (writeAndHalt Symbol.blank Direction.right) ?_
    have h := step_writeAndHalt Symbol.blank Direction.right ⟨L, Symbol.one, []⟩
    rw [show applyMove ((⟨L, Symbol.one, []⟩ : Tape).write Symbol.blank) Direction.right
        = (⟨Symbol.blank :: L, Symbol.blank, []⟩ : Tape) from by
      simp [Tape.write, applyMove, Tape.moveRight]] at h
    exact h
  exact RunToReject.seqAR hw (resolveApplyFQ_blank_reject D' cl.tail (Symbol.blank :: L) [])

/-- **`simStepCLQ` exhaustion reject.** When the cert region is just the sentinel `[one]`
    (all real indices consumed into the separator), `markToChoicesSkip` lands on the `one`
    and `resolveApplyFQ` reject-runs via `resolveApplyFQ_one_reject`. Needs `D = D'+1 ≥ 1`. -/
theorem simStepCLQ_exhaust_reject (D' : Nat) (cl : List (Transition n)) (σ : Symbol)
    (rightCodes markLeft : List Symbol) (Kc : Nat)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank) :
    RunToReject (simStepCLQ (D' + 1) cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank ++ [Symbol.one]⟩
      ⟨Symbol.blank :: (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse
          ++ (code σ).reverse ++ Symbol.mark :: markLeft), Symbol.blank, []⟩ := by
  have ha : (code2 σ).1 ≠ Symbol.blank := by cases σ <;> decide
  have hb : (code2 σ).2 ≠ Symbol.blank := by cases σ <;> decide
  have hcode : code σ ++ rightCodes = (code2 σ).1 :: (code2 σ).2 :: rightCodes := by
    rw [code_eq_code2]; rfl
  have hrev : (code σ).reverse = [(code2 σ).2, (code2 σ).1] := by cases σ <;> rfl
  have hmtc := markToChoicesSkip_run (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc
    Symbol.one [] ha hb hrcb (by decide)
  have hra := resolveApplyFQ_one_reject D' cl
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft)
  unfold simStepCLQ
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ [Symbol.one]
        = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ Symbol.one :: [] from by rw [hcode]]
  rw [← hrev] at hmtc
  exact RunToReject.seqAR hmtc hra

/-- **Exhaustion step (cfgTape form): the loop HALT-REJECTS.** When the cert region is the
    lone sentinel `[one]` (all real indices consumed), the body descends to it and reject-runs
    (`simStepCLQ_exhaust_reject`); `loop_iterate_reject` passes the reject through. Needs
    `0 < D`. Mirror of `driverLoop_reject_tape` with cert `[one]`. -/
theorem driverLoop_exhaust_tape (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (lc rc : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ rc Kc [Symbol.one]⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q lc σ rc Kc [Symbol.one]
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++ [Symbol.one])) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ rc Kc [Symbol.one] ≠ [] by rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTape q lc σ rc Kc [Symbol.one] = ⟨[Symbol.blank], c, cs⟩ := by
    unfold cfgTape headAt; rw [hcs]; rfl
  have hn : 0 < n := by omega
  have hpre : ∀ s ∈ List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc,
      s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  have hsc := simStepCLQ_exhaust_reject D' (ntm.choices q σ) σ rc
    ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc).reverse
      ++ Symbol.zero :: (List.replicate q.val Symbol.one ++ [Symbol.blank])) Kc hrcb
  have hsimstep := simStepQ_reject_run (D' + 1) ntm q σ rc
    ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc).reverse
      ++ Symbol.zero :: (List.replicate q.val Symbol.one ++ [Symbol.blank])) [Symbol.one] Kc _ hsc
  have hqleafq := qLeafQ_reject_run (D' + 1) ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
    (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++ [Symbol.one]) _ hpre hsimstep
  have hleaf := qLeafLoop_reject_run (D' + 1) ntm q _ _ hqleafq
  have hbody := driverLoopBody_reject_run (D' + 1) ntm q [Symbol.blank] _ c cs _
    (hcs.symm.trans hsplit) hleaf
  obtain ⟨M, hM⟩ := loop_iterate_reject (driverLoopBody (D' + 1) ntm) Symbol.mark
    ⟨[Symbol.blank], c, cs⟩ _ hbody hc
    (driverLoopBody_no_revisit (D' + 1) ntm hn ⟨[Symbol.blank], c, cs⟩)
  exact ⟨M, _, by rw [hin]; exact hM⟩

/-- **Unified exhaustion step (cfgTapeOf form).** From `cfgTapeOf q t Kc [one]` (cert region =
    sentinel) the loop halt-rejects, for any tape `t`. -/
theorem driverLoop_exhaust (D : Nat) (ntm : EffNTM n) (q : Fin n) (t : Tape) (Kc : Nat)
    (hn2 : 2 ≤ n) (hD : 0 < D) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q t Kc [Symbol.one]⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  unfold cfgTapeOf
  exact driverLoop_exhaust_tape D ntm q t.head (t.left.reverse.flatMap code)
    (t.right.flatMap code) Kc hn2 hD
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))

/-- **The loop rejects an exhausted cert.** If replaying `is` keeps the ntm running (ends in
    `qf`), then on the verifier tape whose cert region is `encSym is ++ [one]` (the choices
    followed by the cert-end sentinel) the loop runs the whole prefix (`driverLoop_runMany`)
    and then halt-rejects on the sentinel (`driverLoop_exhaust`). Discharges
    `loop_sound_of_exhaust`'s `hexhaust`. -/
theorem driverLoop_exhausts_of_run (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q qf : Fin n) (Kc : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hqf : (ntm.runChoices c is).state = MachineState.running qf) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ [Symbol.one])⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  have hrun := runChoices_running_prefix ntm c is qf hqf
  obtain ⟨M1, qf', h1, _, _⟩ := driverLoop_runMany D ntm is c q Kc [Symbol.one]
    hq hrun hiD hpadL hpadR
  obtain ⟨M2, tout, h2⟩ := driverLoop_exhaust D ntm qf' (ntm.runChoices c is).tape
    (Kc + sumPlus is) hn2 hD
  exact ⟨M1 + M2, tout, by rw [steps_add, h1]; exact h2⟩

/-- **LOOP-LEVEL SOUNDNESS (sub-pieces 3a + 3b + 3c, fully discharged).** On the verifier tape
    whose cert region is `encSym is ++ [one]` (choices + cert-end sentinel), if the driver loop
    halt-ACCEPTS then replaying `is` ends `halted accept` — i.e. the ntm accepts. No deferred
    hypotheses: the exhaustion case is discharged by `driverLoop_exhausts_of_run` (the sentinel
    gadget). The converse of `driverLoop_accepts`, completing the verifier iff at loop level. -/
theorem loop_soundness (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    {Ma : Nat} {ta : Tape}
    (hacc : steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ [Symbol.one])⟩ Ma
      = ⟨MachineState.halted HaltState.accept, ta⟩) :
    (ntm.runChoices c is).state = MachineState.halted HaltState.accept := by
  refine loop_sound_of_exhaust D ntm is c q Kc [Symbol.one] hn2 hq hiD hpadL hpadR ?_ hacc
  intro qf hqf
  exact driverLoop_exhausts_of_run D ntm is c q qf Kc hn2 hD hq hiD hpadL hpadR hqf

-- ============================================================================
-- Shared wiring (a): TAPE-PADDING invariance for runChoices.
--
-- Blank cells at the far ends of a tape are transparent: `TapeEquiv` (pointwise
-- equality with blanks past the end, from Tape.lean) is preserved by every
-- `choiceStep`, and the run's STATE is identical. So an ntm run can be carried
-- out on a tape padded with `≥ |is|` blanks per side (to satisfy the loop's
-- `hpadL/hpadR`) without changing acceptance.
-- ============================================================================

theorem getAt_zero_headD (l : List Symbol) : Tape.getAt l 0 = l.headD Symbol.blank := by
  cases l <;> rfl

theorem getAt_tail (l : List Symbol) (m : Nat) : Tape.getAt l.tail m = Tape.getAt l (m + 1) := by
  cases l <;> rfl

theorem ListEquiv_cons {a a' : Symbol} {l l' : List Symbol} (ha : a = a')
    (h : Tape.ListEquiv l l') : Tape.ListEquiv (a :: l) (a' :: l') := by
  intro m; cases m with
  | zero => exact ha
  | succ k => exact h k

theorem ListEquiv_tail {l l' : List Symbol} (h : Tape.ListEquiv l l') :
    Tape.ListEquiv l.tail l'.tail := by
  intro m; rw [getAt_tail, getAt_tail]; exact h (m + 1)

theorem ListEquiv_headD {l l' : List Symbol} (h : Tape.ListEquiv l l') :
    l.headD Symbol.blank = l'.headD Symbol.blank := by
  rw [← getAt_zero_headD, ← getAt_zero_headD]; exact h 0

theorem moveRight_eq (t : Tape) :
    t.moveRight = ⟨t.head :: t.left, t.right.headD Symbol.blank, t.right.tail⟩ := by
  obtain ⟨L, hd, R⟩ := t; cases R <;> rfl

theorem moveLeft_eq (t : Tape) :
    t.moveLeft = ⟨t.left.tail, t.left.headD Symbol.blank, t.head :: t.right⟩ := by
  obtain ⟨L, hd, R⟩ := t; cases L <;> rfl

theorem moveRight_tapeEquiv {t t' : Tape} (h : Tape.TapeEquiv t t') :
    Tape.TapeEquiv t.moveRight t'.moveRight := by
  obtain ⟨hh, hl, hr⟩ := h
  rw [moveRight_eq, moveRight_eq]
  exact ⟨ListEquiv_headD hr, ListEquiv_cons hh hl, ListEquiv_tail hr⟩

theorem moveLeft_tapeEquiv {t t' : Tape} (h : Tape.TapeEquiv t t') :
    Tape.TapeEquiv t.moveLeft t'.moveLeft := by
  obtain ⟨hh, hl, hr⟩ := h
  rw [moveLeft_eq, moveLeft_eq]
  exact ⟨ListEquiv_headD hl, ListEquiv_tail hl, ListEquiv_cons hh hr⟩

theorem applyMove_tapeEquiv {t t' : Tape} (h : Tape.TapeEquiv t t') (d : Direction) :
    Tape.TapeEquiv (applyMove t d) (applyMove t' d) := by
  cases d with
  | stay => exact h
  | right => exact moveRight_tapeEquiv h
  | left => exact moveLeft_tapeEquiv h

theorem write_tapeEquiv {t t' : Tape} (h : Tape.TapeEquiv t t') (w : Symbol) :
    Tape.TapeEquiv (t.write w) (t'.write w) := ⟨rfl, h.2.1, h.2.2⟩

/-- `choiceStep` preserves equal-state-and-`TapeEquiv`: same read ⟹ same transition ⟹ same
    next state, and the resulting tapes stay `TapeEquiv`. -/
theorem choiceStep_tapeEquiv (ntm : EffNTM n) (c c' : Config n) (i : Nat)
    (hs : c.state = c'.state) (ht : Tape.TapeEquiv c.tape c'.tape) :
    (ntm.choiceStep c i).state = (ntm.choiceStep c' i).state
    ∧ Tape.TapeEquiv (ntm.choiceStep c i).tape (ntm.choiceStep c' i).tape := by
  have hread : c.tape.read = c'.tape.read := ht.1
  cases hcst : c.state with
  | halted hs2 =>
      have hc'st : c'.state = MachineState.halted hs2 := hs ▸ hcst
      rw [EffNTM.choiceStep_halted ntm c i hcst, EffNTM.choiceStep_halted ntm c' i hc'st]
      exact ⟨hs, ht⟩
  | running q =>
      have hc'st : c'.state = MachineState.running q := hs ▸ hcst
      cases hidx : (ntm.choices q c.tape.read)[i]? with
      | none =>
          have hidx' : (ntm.choices q c'.tape.read)[i]? = none := by rw [← hread]; exact hidx
          rw [EffNTM.choiceStep_running_none ntm c i hcst hidx,
              EffNTM.choiceStep_running_none ntm c' i hc'st hidx']
          exact ⟨rfl, ht⟩
      | some tr =>
          have hidx' : (ntm.choices q c'.tape.read)[i]? = some tr := by rw [← hread]; exact hidx
          rw [EffNTM.choiceStep_running_some ntm c i hcst hidx,
              EffNTM.choiceStep_running_some ntm c' i hc'st hidx']
          exact ⟨rfl, applyMove_tapeEquiv (write_tapeEquiv ht tr.write) tr.move⟩

/-- **Run invariance under `TapeEquiv`.** Replaying `is` from configs with equal state and
    `TapeEquiv` tapes gives equal end-state (and `TapeEquiv` end-tapes). -/
theorem runChoices_tapeEquiv (ntm : EffNTM n) :
    ∀ (is : List Nat) (c c' : Config n), c.state = c'.state → Tape.TapeEquiv c.tape c'.tape →
      (ntm.runChoices c is).state = (ntm.runChoices c' is).state
      ∧ Tape.TapeEquiv (ntm.runChoices c is).tape (ntm.runChoices c' is).tape := by
  intro is
  induction is with
  | nil => intro c c' hs ht; exact ⟨hs, ht⟩
  | cons i is' ih =>
      intro c c' hs ht
      rw [EffNTM.runChoices_cons, EffNTM.runChoices_cons]
      have hstep := choiceStep_tapeEquiv ntm c c' i hs ht
      exact ih _ _ hstep.1 hstep.2

/-- Pad a tape with `P` blanks on each end. `TapeEquiv` to the original (blanks past the end
    are transparent), but with both sides of length `≥ P`. (Reuses the existing
    `listEquiv_append_blanks` from NTMCombinators.) -/
def padTape (t : Tape) (P : Nat) : Tape :=
  ⟨t.left ++ List.replicate P Symbol.blank, t.head, t.right ++ List.replicate P Symbol.blank⟩

theorem tapeEquiv_padTape (t : Tape) (P : Nat) : Tape.TapeEquiv t (padTape t P) :=
  ⟨rfl, (listEquiv_append_blanks t.left P).symm, (listEquiv_append_blanks t.right P).symm⟩

@[simp] theorem padTape_left_length (t : Tape) (P : Nat) :
    (padTape t P).left.length = t.left.length + P := by
  simp [padTape]

@[simp] theorem padTape_right_length (t : Tape) (P : Nat) :
    (padTape t P).right.length = t.right.length + P := by
  simp [padTape]

/-- **Padding preserves the run's end-state.** Replaying `is` on a padded tape reaches the
    same state as on the original — so an ntm run can be carried out on a tape with `≥ |is|`
    blanks per side (discharging the loop's `hpadL/hpadR`) without changing acceptance. -/
theorem runChoices_state_padTape (ntm : EffNTM n) (st : MachineState n) (t : Tape) (P : Nat)
    (is : List Nat) :
    (ntm.runChoices ⟨st, padTape t P⟩ is).state = (ntm.runChoices ⟨st, t⟩ is).state :=
  ((runChoices_tapeEquiv ntm is ⟨st, t⟩ ⟨st, padTape t P⟩ rfl (tapeEquiv_padTape t P)).1).symm

/-- **First-accept decomposition** (accept-analog of `runChoices_first_reject`). If replaying
    `cs` from a running config ends `halted accept`, split `cs = pre ++ lastIdx :: suf` where
    `pre` keeps the run running (ending in `qf`) and the next step `lastIdx` accepts. Feeds
    `driverLoop_accepts` (its `is`/`lastIdx`); the `∈ cs` facts give the index bounds. -/
theorem runChoices_first_accept (ntm : EffNTM n) :
    ∀ (c : Config n) (q : Fin n) (cs : List Nat),
      c.state = MachineState.running q →
      (ntm.runChoices c cs).state = MachineState.halted HaltState.accept →
      ∃ (pre : List Nat) (lastIdx : Nat) (suf : List Nat) (qf : Fin n),
        cs = pre ++ lastIdx :: suf ∧
        (ntm.runChoices c pre).state = MachineState.running qf ∧
        (ntm.runChoices c (pre ++ [lastIdx])).state = MachineState.halted HaltState.accept := by
  intro c q cs
  induction cs generalizing c q with
  | nil =>
      intro hq hacc
      rw [EffNTM.runChoices_nil, hq] at hacc
      exact absurd hacc (by simp)
  | cons i cs' ih =>
      intro hq hacc
      rw [EffNTM.runChoices_cons] at hacc
      rcases hcs : (ntm.choiceStep c i).state with q1 | h
      · obtain ⟨pre, lastIdx, suf, qf, hpre_eq, hqf, hlast⟩ := ih (ntm.choiceStep c i) q1 hcs hacc
        refine ⟨i :: pre, lastIdx, suf, qf, by rw [hpre_eq]; rfl, ?_, ?_⟩
        · rw [EffNTM.runChoices_cons]; exact hqf
        · rw [List.cons_append, EffNTM.runChoices_cons]; exact hlast
      · cases h with
        | reject =>
            exfalso
            rw [EffNTM.runChoices_halted ntm _ _ hcs, hcs] at hacc
            exact absurd hacc (by simp)
        | accept =>
            exact ⟨[], i, cs', q, rfl, by rw [EffNTM.runChoices_nil]; exact hq,
              by rw [List.nil_append, EffNTM.runChoices_cons, EffNTM.runChoices_nil]; exact hcs⟩

/-- **Loop-accept ⟹ ntm accepts (machine-free bridge).** If the driver loop halt-ACCEPTS on the
    verifier tape for the padded initial config (`padTape (initTape input) P`, `P ≥ |is|`) with
    cert region `encSym is ++ [one]`, then `nAccepts_eff ntm input`. Chains `loop_soundness`
    (loop-accept ⟹ replay ends accept) ∘ `runChoices_state_padTape` (drop the padding) ∘
    `runChoices_accept_iff_reach` (an accepting choice sequence ⟹ `nAccepts_eff`). This is the
    full soundness from the loop up to the abstract NP-acceptance, modulo the on-tape decode/
    setup chain that produces this loop configuration from `initTape (encodeSD input cert)`. -/
theorem loop_accept_imp_nAccepts (D : Nat) (ntm : EffNTM n) (input : BitString) (is : List Nat)
    (P Kc : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hiD : ∀ i ∈ is, i < D) (hP : is.length ≤ P)
    {Ma : Nat} {ta : Tape}
    (hacc : steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf ntm.start (padTape (initTape input) P) Kc (encSym is ++ [Symbol.one])⟩ Ma
      = ⟨MachineState.halted HaltState.accept, ta⟩) :
    nAccepts_eff ntm input := by
  have hpadL : is.length ≤ (padTape (initTape input) P).left.length := by
    rw [padTape_left_length]; omega
  have hpadR : is.length ≤ (padTape (initTape input) P).right.length := by
    rw [padTape_right_length]; omega
  have hstate := loop_soundness D ntm is
    ⟨MachineState.running ntm.start, padTape (initTape input) P⟩ ntm.start Kc hn2 hD rfl
    hiD hpadL hpadR hacc
  rw [runChoices_state_padTape] at hstate
  exact (runChoices_accept_iff_reach ntm input).mp ⟨is, hstate⟩

/-- Replaying `cs` shrinks the left side by at most `|cs|` (each step ≤ 1, by
    `choiceStep_left_length_ge`). Gives the edge hypothesis `hEL` for the last accept step. -/
theorem runChoices_left_length_ge (ntm : EffNTM n) :
    ∀ (cs : List Nat) (c : Config n),
      c.tape.left.length - cs.length ≤ (ntm.runChoices c cs).tape.left.length := by
  intro cs
  induction cs with
  | nil => intro c; simp
  | cons i is' ih =>
      intro c
      rw [EffNTM.runChoices_cons]
      have h1 := choiceStep_left_length_ge ntm c i
      have h2 := ih (ntm.choiceStep c i)
      simp only [List.length_cons]; omega

/-- Replaying `cs` shrinks the right side by at most `|cs|`. -/
theorem runChoices_right_length_ge (ntm : EffNTM n) :
    ∀ (cs : List Nat) (c : Config n),
      c.tape.right.length - cs.length ≤ (ntm.runChoices c cs).tape.right.length := by
  intro cs
  induction cs with
  | nil => intro c; simp
  | cons i is' ih =>
      intro c
      rw [EffNTM.runChoices_cons]
      have h1 := choiceStep_right_length_ge ntm c i
      have h2 := ih (ntm.choiceStep c i)
      simp only [List.length_cons]; omega

/-- **The loop accepts whenever the full replay accepts.** Forward companion of
    `driverLoop_rejects_of_run`: if replaying `is` from `c` ends `halted accept`, the loop
    halt-ACCEPTS on the full-`is` tape. `runChoices_first_accept` splits off the running prefix +
    accepting step; the left-move edge hypothesis is discharged via `runChoices_left_length_ge`
    (the prefix is shorter than `is`, so a tape padded `≥ |is|` keeps the left side nonempty). -/
theorem driverLoop_accepts_of_run (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hacc : (ntm.runChoices c is).state = MachineState.halted HaltState.accept) :
    ∃ M ta, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ M
      = ⟨MachineState.halted HaltState.accept, ta⟩ := by
  obtain ⟨pre, lastIdx, suf, qf, his_eq, hqf, hlast⟩ :=
    runChoices_first_accept ntm c q is hq hacc
  have hrun := runChoices_running_prefix ntm c pre qf hqf
  have hpreD : ∀ i ∈ pre, i < D :=
    fun i hi => hiD i (by rw [his_eq]; exact List.mem_append_left _ hi)
  have hlastD : lastIdx < D :=
    hiD lastIdx (by rw [his_eq]; exact List.mem_append_right _ (List.mem_cons_self ..))
  have hprelt : pre.length < is.length := by
    rw [his_eq, List.length_append, List.length_cons]; omega
  have hpadL' : pre.length ≤ c.tape.left.length := by omega
  have hpadR' : pre.length ≤ c.tape.right.length := by omega
  have hEL : (((ntm.choices qf (ntm.runChoices c pre).tape.head).drop lastIdx).headD rejectTr).move
      = Direction.left → (ntm.runChoices c pre).tape.left ≠ [] := by
    intro _ hnil
    have hge := runChoices_left_length_ge ntm pre c
    rw [hnil, List.length_nil] at hge
    omega
  obtain ⟨M, ta, h⟩ := driverLoop_accepts D ntm pre lastIdx c q qf Kc
    (encSym suf ++ more) hn2 hq hrun hqf hpreD hlastD hpadL' hpadR' hlast hEL
  refine ⟨M, ta, ?_⟩
  rw [show encSym is ++ more = encSym (pre ++ [lastIdx]) ++ (encSym suf ++ more) from by
    rw [his_eq]
    simp only [encSym, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]]
  exact h

/-- **ntm accepts ⟹ loop-accept (forward/completeness bridge).** If replaying `is` from
    `initConfig ntm input` ends `halted accept` (indices `< D`, `|is| ≤ P`), the driver loop
    halt-ACCEPTS on the padded init config with cert region `encSym is ++ more`. The mirror of
    `loop_accept_imp_nAccepts`: `runChoices_state_padTape` lifts the accept onto the padded tape
    (which satisfies `hpadL/hpadR`), then `driverLoop_accepts_of_run` fires. -/
theorem nAccepts_imp_loop_accept (D : Nat) (ntm : EffNTM n) (input : BitString) (is : List Nat)
    (P Kc : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hiD : ∀ i ∈ is, i < D) (hP : is.length ≤ P)
    (hacc_init : (ntm.runChoices (EffNTM.initConfig ntm input) is).state
      = MachineState.halted HaltState.accept) :
    ∃ M ta, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf ntm.start (padTape (initTape input) P) Kc (encSym is ++ more)⟩ M
      = ⟨MachineState.halted HaltState.accept, ta⟩ := by
  have hpadL : is.length ≤ (padTape (initTape input) P).left.length := by
    rw [padTape_left_length]; omega
  have hpadR : is.length ≤ (padTape (initTape input) P).right.length := by
    rw [padTape_right_length]; omega
  have hacc : (ntm.runChoices ⟨MachineState.running ntm.start, padTape (initTape input) P⟩ is).state
      = MachineState.halted HaltState.accept := by
    rw [runChoices_state_padTape]; exact hacc_init
  exact driverLoop_accepts_of_run D ntm is
    ⟨MachineState.running ntm.start, padTape (initTape input) P⟩ ntm.start Kc more hn2 rfl
    hiD hpadL hpadR hacc

-- ============================================================================
-- Cert-encoding correspondence: the bit cert maps to the symbol cert.
-- ============================================================================

/-- One unary block: `(encodeNat i).map bitToSymbol = 1^i 0` (the `encSym` block). -/
theorem encodeNat_map_bitToSymbol (i : Nat) :
    (encodeNat i).map bitToSymbol = List.replicate i Symbol.one ++ [Symbol.zero] := by
  unfold encodeNat
  rw [List.map_append, List.map_replicate]
  rfl

/-- **`encodeChoiceSeq` maps to `encSym`.** The bit-level certificate codec and the on-tape
    symbol codec agree under `bitToSymbol` (`true↦one`, `false↦zero`). -/
theorem encodeChoiceSeq_map_bitToSymbol (is : List Nat) :
    (encodeChoiceSeq is).map bitToSymbol = encSym is := by
  induction is with
  | nil => rfl
  | cons i is' ih =>
      show ((i :: is').flatMap encodeNat).map bitToSymbol = encSym (i :: is')
      rw [List.flatMap_cons, List.map_append, encodeNat_map_bitToSymbol]
      show List.replicate i Symbol.one ++ [Symbol.zero]
            ++ (encodeChoiceSeq is').map bitToSymbol
          = (List.replicate i Symbol.one ++ [Symbol.zero]) ++ encSym is'
      rw [ih]

/-- **Forward cert format.** Building the bit certificate as `encodeChoiceSeq is ++ [true]`
    (choices + the cert-end sentinel bit), its on-tape symbol image is exactly the loop's
    expected cert region `encSym is ++ [one]`. -/
theorem cert_map_bitToSymbol (is : List Nat) :
    (encodeChoiceSeq is ++ [true]).map bitToSymbol = encSym is ++ [Symbol.one] := by
  rw [List.map_append, encodeChoiceSeq_map_bitToSymbol]; rfl

-- ============================================================================
-- Decode → setup chain: initTape (encodeSD input cert) ⟶ cfgTapeOf (no padding).
-- ============================================================================

/-- **`markedDecode · setupQ` produces the loop start layout.** From the real initial verifier
    tape `initTape (encodeSD (b::bs) cert)`, decode (`decodeToLayout`) then setup (`setupQ_run`)
    reach `cfgTapeOf ntm.start (initTape (b::bs)) 0 (cert.map bitToSymbol)` — the unpadded loop
    start config, with the on-tape cert region `cert.map bitToSymbol`. (Padding `initTape` →
    `padTape …` and threading the `[one]` sentinel into the cert are the remaining gadget steps.) -/
theorem decodeSetup_run (ntm : EffNTM n) (b : Bit) (bs cert : BitString) :
    RunTo (seq markedDecode (setupQ ntm.start))
      (initTape (encodeSD (b :: bs) cert))
      (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol)) := by
  have hsetup := setupQ_run (n := n) ntm.start [] ((bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol) (bitToSymbol b) (by simp)
  have hlayout : layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)
      = ⟨([] : List Symbol).reverse, Symbol.mark,
          code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code
            ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩ := by
    unfold layoutTape2; simp [initTape]
  have hcfg : cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol)
      = cfgTape ntm.start [] (bitToSymbol b) ((bs.map bitToSymbol).flatMap code) 0
          (cert.map bitToSymbol) := by
    unfold cfgTapeOf; simp [initTape]
  rw [hcfg]
  refine RunTo.seq (decodeToLayout b bs cert) ?_
  rw [hlayout]
  exact hsetup

-- ============================================================================
-- seq accept-decomposition (soundness analog of seq_accepts_of_chain):
-- peel a RunTo prefix off an accepting `seq` run.
-- ============================================================================

/-- **`seq` accept-decomposition.** If `seq M₁ M₂` (from `t`) reaches `halted accept` at some
    step, and `M₁` runs-to-accept reaching `tmid` (handing control to `M₂`), then `M₂` (fresh on
    `tmid`) reaches `halted accept`. The deterministic prefix `M₁` is running until it redirects,
    so the whole-machine accept must occur in the `M₂` phase. Lets the verifier's accepting run be
    peeled `markedDecode`/`setupQ`/`padGadget` at a time down to the loop. -/
theorem seq_accept_decompose {nn mm : Nat} (M₁ : TM nn) (M₂ : TM mm) (t tmid : Tape)
    (hM1 : RunTo M₁ t tmid)
    {K : Nat}
    (hacc : (steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ K).state
      = MachineState.halted HaltState.accept) :
    ∃ k', (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ k').state
      = MachineState.halted HaltState.accept := by
  obtain ⟨N, hN, hNrun⟩ := hM1
  -- `t`-config of seq equals the left-lifted M₁ start config.
  have hstart : (⟨MachineState.running (seq M₁ M₂).start, t⟩ : Config (nn + mm))
      = ⟨liftStateLeft mm (⟨MachineState.running M₁.start, t⟩ : Config nn).state,
          (⟨MachineState.running M₁.start, t⟩ : Config nn).tape⟩ := rfl
  -- Before step N, seq tracks M₁ (running), so the accept can't be there: K ≥ N.
  have hKge : N ≤ K := by
    rcases Nat.lt_or_ge K N with hlt | hge
    · exfalso
      obtain ⟨q, hq⟩ := hNrun K hlt
      rw [hstart, steps_seq_left_match M₁ M₂ ⟨MachineState.running M₁.start, t⟩ K
        (fun i hi => hNrun i (Nat.lt_of_le_of_lt hi hlt))] at hacc
      rw [hq] at hacc
      simp [liftStateLeft] at hacc
    · exact hge
  obtain ⟨N', hNeq⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hN; exact absurd (congrArg Config.state hN) (by simp)
    | succ j => exact ⟨j, rfl⟩
  obtain ⟨k', rfl⟩ : ∃ k', K = N + k' := ⟨K - N, by omega⟩
  -- At step N the seq has redirected into M₂'s start on `tmid`.
  have hredirect : steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ N
      = ⟨MachineState.running (liftFinRight nn M₂.start), tmid⟩ := by
    have h := steps_seq_redirect_config M₁ M₂ ⟨MachineState.running M₁.start, t⟩ tmid N'
      (fun i hi => hNrun i (by omega)) (hNeq ▸ congrArg Config.state hN) (hNeq ▸ congrArg Config.tape hN)
    rw [hNeq, hstart]; exact h
  rw [steps_add, hredirect,
      show (⟨MachineState.running (liftFinRight nn M₂.start), tmid⟩ : Config (nn + mm))
        = ⟨liftStateRight nn (MachineState.running M₂.start : MachineState mm), tmid⟩ from rfl,
      steps_seq_right_match M₁ M₂ ⟨MachineState.running M₂.start, tmid⟩ k'] at hacc
  refine ⟨k', ?_⟩
  cases hst : (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ k').state with
  | running q => rw [hst] at hacc; simp [liftStateRight] at hacc
  | halted hs => cases hs with
    | accept => rfl
    | reject => rw [hst] at hacc; simp [liftStateRight] at hacc

/-- A config whose state is `halted accept` equals `⟨halted accept, c.tape⟩` (structure eta). -/
theorem config_state_accept (c : Config n) (h : c.state = MachineState.halted HaltState.accept) :
    c = ⟨MachineState.halted HaltState.accept, c.tape⟩ := by
  obtain ⟨s, tp⟩ := c; rw [show s = MachineState.halted HaltState.accept from h]

/-- **Verifier soundness, modulo the padding gadget.** For the verifier
    `seq (markedDecode · setupQ) (pad · loop)`, if it reaches `halted accept` on
    `initTape (encodeSD (b::bs) cert)` — where `pad` is ANY machine carrying the unpadded loop
    config to the padded one (`cfgTapeOf … (initTape (b::bs)) → … (padTape (initTape (b::bs)) P)`)
    and the on-tape cert is the choices+sentinel (`cert.map bitToSymbol = encSym is ++ [one]`) —
    then `nAccepts_eff ntm (b::bs)`. Composes `decodeSetup_run` and `hpad` (peeled off by
    `seq_accept_decompose`) with `loop_accept_imp_nAccepts`. The ONLY missing input is `pad` +
    `hpad` (the cert-tape padding gadget, sub-item a). The full soundness chain, end to end. -/
theorem verifier_sound_of_pad (D : Nat) (ntm : EffNTM n) (b : Bit) (bs cert : BitString)
    (is : List Nat) (P : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    {npad : Nat} (pad : TM npad)
    (hiD : ∀ i ∈ is, i < D) (hP : is.length ≤ P)
    (hcert : cert.map bitToSymbol = encSym is ++ [Symbol.one])
    (hpad : RunTo pad
        (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol))
        (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol)))
    {K : Nat}
    (hacc : (steps (seq (seq markedDecode (setupQ ntm.start))
          (seq pad (loop_with_exit (driverLoopBody D ntm) Symbol.mark)))
        ⟨MachineState.running (seq (seq markedDecode (setupQ ntm.start))
            (seq pad (loop_with_exit (driverLoopBody D ntm) Symbol.mark))).start,
          initTape (encodeSD (b :: bs) cert)⟩ K).state
      = MachineState.halted HaltState.accept) :
    nAccepts_eff ntm (b :: bs) := by
  -- Peel decode·setup.
  obtain ⟨k1, hk1⟩ := seq_accept_decompose (seq markedDecode (setupQ ntm.start))
    (seq pad (loop_with_exit (driverLoopBody D ntm) Symbol.mark))
    (initTape (encodeSD (b :: bs) cert))
    (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol))
    (decodeSetup_run ntm b bs cert) hacc
  -- Peel the padding gadget.
  obtain ⟨k2, hk2⟩ := seq_accept_decompose pad
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol))
    hpad hk1
  -- The loop reaches accept from the padded config; bridge to nAccepts_eff.
  rw [hcert] at hk2
  exact loop_accept_imp_nAccepts D ntm (b :: bs) is P 0 hn2 hD hiD hP (config_state_accept _ hk2)

/-- **`seq` accept-composition (forward).** If `M₁` runs-to-accept reaching `tmid` and `M₂`
    (fresh on `tmid`) reaches `halted accept` at some step, then `seq M₁ M₂` reaches `halted
    accept`. (`steps_seq_chain_tape'`; the forward companion of `seq_accept_decompose`.) -/
theorem seq_accept_compose {nn mm : Nat} (M₁ : TM nn) (M₂ : TM mm) (t tmid : Tape)
    (hM1 : RunTo M₁ t tmid) {k : Nat}
    (hk : (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ k).state
      = MachineState.halted HaltState.accept) :
    ∃ K, (steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ K).state
      = MachineState.halted HaltState.accept := by
  obtain ⟨N, hN, hNrun⟩ := hM1
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hN; exact absurd (congrArg Config.state hN) (by simp)
    | succ j => exact ⟨j, rfl⟩
  refine ⟨j + 1 + k, ?_⟩
  rw [steps_seq_chain_tape' M₁ M₂ t tmid
    (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ k).tape j k
    (fun i hi => hNrun i (by omega)) (congrArg Config.state hN) (congrArg Config.tape hN) hk rfl]

/-- **Verifier completeness, modulo the padding gadget.** Forward companion of
    `verifier_sound_of_pad`: if replaying `is` from `initConfig ntm (b::bs)` accepts (indices
    `< D`, `|is| ≤ P`) and the cert is the choices+sentinel (`cert.map bitToSymbol = encSym is ++
    [one]`), then the verifier `seq (markedDecode · setupQ) (pad · loop)` halt-ACCEPTS on
    `initTape (encodeSD (b::bs) cert)`. Composes `decodeSetup_run` · `hpad` (forward, via
    `seq_accept_compose`) with `nAccepts_imp_loop_accept`. -/
theorem verifier_complete_of_pad (D : Nat) (ntm : EffNTM n) (b : Bit) (bs cert : BitString)
    (is : List Nat) (P : Nat) (hn2 : 2 ≤ n)
    {npad : Nat} (pad : TM npad)
    (hiD : ∀ i ∈ is, i < D) (hP : is.length ≤ P)
    (hcert : cert.map bitToSymbol = encSym is ++ [Symbol.one])
    (hpad : RunTo pad
        (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol))
        (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol)))
    (hacc_init : (ntm.runChoices (EffNTM.initConfig ntm (b :: bs)) is).state
      = MachineState.halted HaltState.accept) :
    ∃ K, (steps (seq (seq markedDecode (setupQ ntm.start))
          (seq pad (loop_with_exit (driverLoopBody D ntm) Symbol.mark)))
        ⟨MachineState.running (seq (seq markedDecode (setupQ ntm.start))
            (seq pad (loop_with_exit (driverLoopBody D ntm) Symbol.mark))).start,
          initTape (encodeSD (b :: bs) cert)⟩ K).state
      = MachineState.halted HaltState.accept := by
  obtain ⟨M, ta, hloop⟩ := nAccepts_imp_loop_accept D ntm (b :: bs) is P 0 [Symbol.one]
    hn2 hiD hP hacc_init
  -- The loop accepts from the padded config (cert region = `cert.map bitToSymbol`, via hcert).
  have hloopState : (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
      ⟨MachineState.running (driverLoopBody D ntm).start,
        cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol)⟩ M).state
      = MachineState.halted HaltState.accept := by
    rw [hcert]; exact congrArg Config.state hloop
  -- Inner: `pad · loop` accepts from the unpadded config.
  obtain ⟨kinner, hkinner⟩ := seq_accept_compose pad
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol))
    hpad (k := M) hloopState
  -- Outer: `(markedDecode · setupQ) · (pad · loop)` accepts from `initTape (encodeSD …)`.
  exact seq_accept_compose (seq markedDecode (setupQ ntm.start))
    (seq pad (loop_with_exit (driverLoopBody D ntm) Symbol.mark))
    (initTape (encodeSD (b :: bs) cert))
    (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol))
    (decodeSetup_run ntm b bs cert) (k := kinner) hkinner

/-- **Generalized sentinel reject.** `resolveApplyFQ D cl` reading a run of `s` trailing `one`s
    (with nothing after) halt-REJECTS, for ANY `D`: each `one` recurses (decrementing `D`), and
    the run terminates in reject either by hitting the implicit `blank` (`resolveApplyFQ_*_reject`)
    or by exhausting `D` to the base `rejectTMn 0`. Needed for adversarial certs, whose decoded
    choice region ends in an arbitrary number of trailing `one`s. -/
theorem resolveApplyFQ_reject_ones (D : Nat) (cl : List (Transition n)) (s : Nat) (L : List Symbol) :
    ∃ tout, RunToReject (resolveApplyFQ D cl) ⟨L, Symbol.one, List.replicate s Symbol.one⟩ tout := by
  induction D generalizing cl s L with
  | zero => exact ⟨_, rejectTMn_runReject _⟩
  | succ D' ih =>
      cases s with
      | zero => exact ⟨_, resolveApplyFQ_one_reject D' cl L⟩
      | succ s' =>
          obtain ⟨tout, ht⟩ := ih cl.tail s' (Symbol.blank :: L)
          refine ⟨tout, ?_⟩
          show RunToReject (dispatch_by_bit
              (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
              ⟨L, Symbol.one, List.replicate (s' + 1) Symbol.one⟩ tout
          refine dispatch_one_runR _ _ _ _ rfl ?_
          have hw : RunTo (writeAndHalt Symbol.blank Direction.right)
              ⟨L, Symbol.one, List.replicate (s' + 1) Symbol.one⟩
              ⟨Symbol.blank :: L, Symbol.one, List.replicate s' Symbol.one⟩ := by
            refine RunTo.ofStep _ ?_
            have h := step_writeAndHalt Symbol.blank Direction.right
              ⟨L, Symbol.one, List.replicate (s' + 1) Symbol.one⟩
            rw [show applyMove ((⟨L, Symbol.one, List.replicate (s' + 1) Symbol.one⟩ : Tape).write
                  Symbol.blank) Direction.right
                = (⟨Symbol.blank :: L, Symbol.one, List.replicate s' Symbol.one⟩ : Tape) from by
              rw [List.replicate_succ]; simp [Tape.write, applyMove, Tape.moveRight]] at h
            exact h
          exact RunToReject.seqAR hw ht

/-- **Large-index reject.** Reading `1^(D'+1) ++ X` (head `one` then `D'` more ones,
    then ANY suffix `X`), `resolveApplyFQ (D'+1)` consumes all `D'+1` ones, bottoms out
    at `resolveApplyFQ 0 = rejectTMn`, and halt-REJECTS on `X` (regardless of `X`). This
    is the case an adversarial cert with a decoded index `≥ D` triggers — the loop
    rejects before reaching the index's `0` terminator. -/
theorem resolveApplyFQ_bottom_reject (D' : Nat) (cl : List (Transition n)) (X L : List Symbol) :
    ∃ tout, RunToReject (resolveApplyFQ (D' + 1) cl)
      ⟨L, Symbol.one, List.replicate D' Symbol.one ++ X⟩ tout := by
  induction D' generalizing cl X L with
  | zero =>
      refine ⟨⟨Symbol.blank :: L, X.headD Symbol.blank, X.tail⟩, ?_⟩
      show RunToReject (dispatch_by_bit
          (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
          (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ 0 cl.tail)))
          ⟨L, Symbol.one, List.replicate 0 Symbol.one ++ X⟩ _
      refine dispatch_one_runR _ _ _ _ rfl ?_
      have hw : RunTo (writeAndHalt Symbol.blank Direction.right)
          ⟨L, Symbol.one, List.replicate 0 Symbol.one ++ X⟩
          ⟨Symbol.blank :: L, X.headD Symbol.blank, X.tail⟩ := by
        refine RunTo.ofStep _ ?_
        have h := step_writeAndHalt Symbol.blank Direction.right
          ⟨L, Symbol.one, List.replicate 0 Symbol.one ++ X⟩
        rw [show applyMove ((⟨L, Symbol.one, List.replicate 0 Symbol.one ++ X⟩ : Tape).write
              Symbol.blank) Direction.right
            = (⟨Symbol.blank :: L, X.headD Symbol.blank, X.tail⟩ : Tape) from by
          cases X <;> simp [Tape.write, applyMove, Tape.moveRight]] at h
        exact h
      exact RunToReject.seqAR hw (rejectTMn_runReject _)
  | succ d ih =>
      obtain ⟨tout, ht⟩ := ih cl.tail X (Symbol.blank :: L)
      refine ⟨tout, ?_⟩
      show RunToReject (dispatch_by_bit
          (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
          (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ (d + 1) cl.tail)))
          ⟨L, Symbol.one, List.replicate (d + 1) Symbol.one ++ X⟩ tout
      refine dispatch_one_runR _ _ _ _ rfl ?_
      have hw : RunTo (writeAndHalt Symbol.blank Direction.right)
          ⟨L, Symbol.one, List.replicate (d + 1) Symbol.one ++ X⟩
          ⟨Symbol.blank :: L, Symbol.one, List.replicate d Symbol.one ++ X⟩ := by
        refine RunTo.ofStep _ ?_
        have h := step_writeAndHalt Symbol.blank Direction.right
          ⟨L, Symbol.one, List.replicate (d + 1) Symbol.one ++ X⟩
        rw [show applyMove ((⟨L, Symbol.one, List.replicate (d + 1) Symbol.one ++ X⟩ : Tape).write
              Symbol.blank) Direction.right
            = (⟨Symbol.blank :: L, Symbol.one, List.replicate d Symbol.one ++ X⟩ : Tape) from by
          rw [List.replicate_succ]; simp [Tape.write, applyMove, Tape.moveRight]] at h
        exact h
      exact RunToReject.seqAR hw ht

/-- **`simStepCLQ` bottom reject.** Reading a choice block of `≥ D` ones (`1^(D'+1) ++ X`),
    the step navigates to the choices then `resolveApplyFQ_bottom_reject` halt-REJECTS. The
    large-index analog of `simStepCLQ_reject_run`. -/
theorem simStepCLQ_bottom_reject (D' : Nat) (cl : List (Transition n)) (σ : Symbol)
    (rightCodes markLeft X : List Symbol) (Kc : Nat)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank) :
    ∃ tout, RunToReject (simStepCLQ (D' + 1) cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate (D' + 1) Symbol.one ++ X)⟩ tout := by
  have ha : (code2 σ).1 ≠ Symbol.blank := by cases σ <;> decide
  have hb : (code2 σ).2 ≠ Symbol.blank := by cases σ <;> decide
  have hcode : code σ ++ rightCodes = (code2 σ).1 :: (code2 σ).2 :: rightCodes := by
    rw [code_eq_code2]; rfl
  have hrev : (code σ).reverse = [(code2 σ).2, (code2 σ).1] := by cases σ <;> rfl
  have hmtc := markToChoicesSkip_run (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc
    Symbol.one (List.replicate D' Symbol.one ++ X) ha hb hrcb (by decide)
  obtain ⟨tout, hbot⟩ := resolveApplyFQ_bottom_reject D' cl X
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft)
  refine ⟨tout, ?_⟩
  unfold simStepCLQ
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate (D' + 1) Symbol.one ++ X)
      = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ Symbol.one :: (List.replicate D' Symbol.one ++ X) from by
    rw [hcode, show List.replicate (D' + 1) Symbol.one ++ X
          = Symbol.one :: (List.replicate D' Symbol.one ++ X) from by rw [List.replicate_succ]; rfl]]
  rw [← hrev] at hmtc
  exact RunToReject.seqAR hmtc hbot

/-- **`simStepQ` bottom reject** (via the parametric `simStepQ_reject_run`). -/
theorem simStepQ_bottom_reject (D' : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (rightCodes markLeft X : List Symbol) (Kc : Nat)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank) :
    ∃ tout, RunToReject (simStepQ (D' + 1) ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate (D' + 1) Symbol.one ++ X)⟩ tout := by
  obtain ⟨tout, hsc⟩ := simStepCLQ_bottom_reject D' (ntm.choices q σ) σ rightCodes markLeft X Kc hrcb
  exact ⟨tout, simStepQ_reject_run (D' + 1) ntm q σ rightCodes markLeft
    (List.replicate (D' + 1) Symbol.one ++ X) Kc tout hsc⟩

/-- **The bottom reject step (cfgTape form): the loop HALT-REJECTS on a `≥ D` index.** From
    `cfgTape q lc σ rc Kc (1^(D'+1) ++ X)` (a choice block of `≥ D` ones), the body descends to
    the reject leaf and halt-rejects. Large-index analog of `driverLoop_reject_tape`. -/
theorem driverLoop_reject_tape_bottom (D' : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (lc rc X : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody (D' + 1) ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody (D' + 1) ntm).start,
          cfgTape q lc σ rc Kc (List.replicate (D' + 1) Symbol.one ++ X)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q lc σ rc Kc (List.replicate (D' + 1) Symbol.one ++ X)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate (D' + 1) Symbol.one ++ X))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ rc Kc (List.replicate (D' + 1) Symbol.one ++ X) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTape q lc σ rc Kc (List.replicate (D' + 1) Symbol.one ++ X)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTape headAt; rw [hcs]; rfl
  have hn : 0 < n := by omega
  have hpre : ∀ s ∈ List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc,
      s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  obtain ⟨tout0, hsimstep⟩ := simStepQ_bottom_reject D' ntm q σ rc
    ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc).reverse
      ++ Symbol.zero :: (List.replicate q.val Symbol.one ++ [Symbol.blank])) X Kc hrcb
  have hqleafq := qLeafQ_reject_run (D' + 1) ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
    (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate (D' + 1) Symbol.one ++ X)) _ hpre hsimstep
  have hleaf := qLeafLoop_reject_run (D' + 1) ntm q _ _ hqleafq
  have hbody := driverLoopBody_reject_run (D' + 1) ntm q [Symbol.blank] _ c cs _
    (hcs.symm.trans hsplit) hleaf
  obtain ⟨M, hM⟩ := loop_iterate_reject (driverLoopBody (D' + 1) ntm) Symbol.mark
    ⟨[Symbol.blank], c, cs⟩ _ hbody hc
    (driverLoopBody_no_revisit (D' + 1) ntm hn ⟨[Symbol.blank], c, cs⟩)
  exact ⟨M, _, by rw [hin]; exact hM⟩

/-- **The bottom reject step (cfgTapeOf form).** Large-index analog of `driverLoop_reject`. -/
theorem driverLoop_reject_bottom (D' : Nat) (ntm : EffNTM n) (q : Fin n) (t : Tape)
    (X : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody (D' + 1) ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody (D' + 1) ntm).start,
          cfgTapeOf q t Kc (List.replicate (D' + 1) Symbol.one ++ X)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  unfold cfgTapeOf
  exact driverLoop_reject_tape_bottom D' ntm q t.head (t.left.reverse.flatMap code)
    (t.right.flatMap code) X Kc hn2
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))

/-- **A running `choiceStep` has a valid (in-bounds) index `< fanout`.** If `choiceStep M c i`
    is running, then `i < |choices q (read)| ≤ fanout` (an out-of-bounds index would reject). -/
theorem choiceStep_running_lt_fanout (M : EffNTM n) (c : Config n) (i : Nat) (q qi : Fin n)
    (hq : c.state = MachineState.running q)
    (hci : (M.choiceStep c i).state = MachineState.running qi) :
    i < M.fanout := by
  cases hidx : (M.choices q c.tape.read)[i]? with
  | none =>
      exfalso
      rw [EffNTM.choiceStep_running_none M c i hq hidx] at hci
      simp at hci
  | some tr =>
      have hlt : i < (M.choices q c.tape.read).length := by
        rw [List.getElem?_eq_some_iff] at hidx; exact hidx.1
      exact Nat.lt_of_lt_of_le hlt (EffNTM.choices_length_le M q _)

/-- **A running prefix has all indices `< fanout`.** If every prefix `is.take k` of `is` runs,
    then every index in `is` is `< M.fanout` (each consumed index keeps the run going, hence is
    a valid in-bounds choice). Supplies `driverLoop_runMany`'s `hiD` from the running structure
    alone — the key to dropping the global index bound in the backward direction. -/
theorem runChoices_indices_lt_fanout (M : EffNTM n) :
    ∀ (c : Config n) (q : Fin n) (is : List Nat),
      c.state = MachineState.running q →
      (∀ k, k ≤ is.length → ∃ qk, (M.runChoices c (is.take k)).state = MachineState.running qk) →
      ∀ i ∈ is, i < M.fanout := by
  intro c q is
  induction is generalizing c q with
  | nil => intro _ _ i hi; simp at hi
  | cons i0 rest ih =>
      intro hq hrun i hi
      -- the first step runs
      obtain ⟨q1, hq1⟩ := hrun 1 (by simp)
      have hstep1 : (M.choiceStep c i0).state = MachineState.running q1 := by
        have : (i0 :: rest).take 1 = [i0] := rfl
        rw [this] at hq1; simpa using hq1
      rcases List.mem_cons.1 hi with rfl | hmem
      · exact choiceStep_running_lt_fanout M c i q q1 hq hstep1
      · -- recurse into `rest` from `choiceStep c i0`
        refine ih (M.choiceStep c i0) q1 hstep1 ?_ i hmem
        intro k hk
        obtain ⟨qk, hqk⟩ := hrun (k + 1) (by simp only [List.length_cons]; omega)
        have hkt : (i0 :: rest).take (k + 1) = i0 :: rest.take k := rfl
        rw [hkt] at hqk
        exact ⟨qk, by simpa using hqk⟩

/-- **Reject-of-run, NO global index bound (adversarial cert).** If replaying `is` from a
    running config ends `halted reject`, the driver loop on `encSym is ++ more` halt-REJECTS —
    for ANY `is` (indices unbounded). Splits at the first reject `is = pre ++ lastIdx :: suf`:
    the prefix `pre` keeps running so its indices are `< fanout ≤ D` (`runChoices_indices_lt_
    fanout`), and the rejecting `lastIdx` is handled by `driverLoop_reject` if `< D` or by
    `driverLoop_reject_bottom` if `≥ D`. Drops the `hiD` of `driverLoop_rejects_of_run`. -/
theorem driverLoop_rejects_of_run_gen (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc : Nat) (more : List Symbol) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hDf : ntm.fanout ≤ D)
    (hq : c.state = MachineState.running q)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hrej : (ntm.runChoices c is).state = MachineState.halted HaltState.reject) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  obtain ⟨pre, lastIdx, suf, qf, his_eq, hqf, hlast⟩ :=
    runChoices_first_reject ntm c q is hq hrej
  have hrun := runChoices_running_prefix ntm c pre qf hqf
  have hpreD : ∀ i ∈ pre, i < D :=
    fun i hi => Nat.lt_of_lt_of_le (runChoices_indices_lt_fanout ntm c q pre hq hrun i hi) hDf
  have hprelen : pre.length ≤ is.length := by
    rw [his_eq, List.length_append, List.length_cons]; omega
  have hpadL' : pre.length ≤ c.tape.left.length := Nat.le_trans hprelen hpadL
  have hpadR' : pre.length ≤ c.tape.right.length := Nat.le_trans hprelen hpadR
  -- common cert-region identity
  have hcert : encSym is ++ more = encSym pre ++ (List.replicate lastIdx Symbol.one
      ++ Symbol.zero :: (encSym suf ++ more)) := by
    rw [his_eq, encSym_append, encSym_cons]; simp [List.append_assoc]
  rcases Nat.lt_or_ge lastIdx D with hlt | hge
  · -- lastIdx < D: the existing reject step
    have hreject_pl : (ntm.runChoices c (pre ++ [lastIdx])).state
        = MachineState.halted HaltState.reject := hlast
    obtain ⟨M, tout, h⟩ := driverLoop_rejects D ntm pre lastIdx c q qf Kc
      (encSym suf ++ more) hn2 hq hrun hqf hpreD hlt hpadL' hpadR' hreject_pl
    refine ⟨M, tout, ?_⟩
    rw [show encSym is ++ more = encSym (pre ++ [lastIdx]) ++ (encSym suf ++ more) from by
      rw [hcert, encSym_append, encSym_singleton]; simp [List.append_assoc]]
    exact h
  · -- lastIdx ≥ D: bottom reject after the running prefix
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    obtain ⟨M1, qf', h1, hstate1, _⟩ := driverLoop_runMany (D' + 1) ntm pre c q Kc
      (List.replicate lastIdx Symbol.one ++ Symbol.zero :: (encSym suf ++ more))
      hq hrun hpreD hpadL' hpadR'
    have hqfeq : qf' = qf := MachineState.running.inj (hstate1.symm.trans hqf)
    subst hqfeq
    -- the parked cert region is `1^lastIdx 0 …` = `1^(D'+1) ++ X`
    have hsum : (D' + 1) + (lastIdx - (D' + 1)) = lastIdx := Nat.add_sub_cancel' hge
    have hX : List.replicate lastIdx Symbol.one ++ Symbol.zero :: (encSym suf ++ more)
        = List.replicate (D' + 1) Symbol.one
          ++ (List.replicate (lastIdx - (D' + 1)) Symbol.one
              ++ Symbol.zero :: (encSym suf ++ more)) := by
      rw [show List.replicate lastIdx Symbol.one
            = List.replicate (D' + 1) Symbol.one ++ List.replicate (lastIdx - (D' + 1)) Symbol.one
            from by rw [replicate_append_replicate, hsum], List.append_assoc]
    obtain ⟨M2, tout, h2⟩ := driverLoop_reject_bottom D' ntm qf' (ntm.runChoices c pre).tape
      (List.replicate (lastIdx - (D' + 1)) Symbol.one ++ Symbol.zero :: (encSym suf ++ more))
      (Kc + sumPlus pre) hn2
    refine ⟨M1 + M2, tout, ?_⟩
    rw [hcert, steps_add, h1, hX]
    exact h2
-- ============================================================================

/-- **Decode-trailing (accumulator form).** For any cert and accumulator `acc`,
    `1^acc ++ cert.map bitToSymbol = encSym (decodeAux cert acc) ++ 1^t` for some `t`: the unary
    blocks `decodeAux` emits re-encode to `encSym`, and the un-terminated final run (the `acc`
    carried in, plus trailing `true`s) is exactly the leftover `1^t`. -/
theorem decodeAux_map_bitToSymbol : ∀ (cert : BitString) (acc : Nat),
    ∃ t, List.replicate acc Symbol.one ++ cert.map bitToSymbol
      = encSym (decodeAux cert acc) ++ List.replicate t Symbol.one := by
  intro cert
  induction cert with
  | nil => intro acc; exact ⟨acc, by simp [decodeAux, encSym]⟩
  | cons hd rest ih =>
      intro acc
      cases hd with
      | true =>
          obtain ⟨t, ht⟩ := ih (acc + 1)
          refine ⟨t, ?_⟩
          show List.replicate acc Symbol.one ++ (bitToSymbol true :: rest.map bitToSymbol)
            = encSym (decodeAux rest (acc + 1)) ++ List.replicate t Symbol.one
          rw [show bitToSymbol true = Symbol.one from rfl,
              show List.replicate acc Symbol.one ++ (Symbol.one :: rest.map bitToSymbol)
                = List.replicate (acc + 1) Symbol.one ++ rest.map bitToSymbol from by
                rw [List.replicate_succ']; simp [List.append_assoc]]
          exact ht
      | false =>
          obtain ⟨t, ht⟩ := ih 0
          simp only [List.replicate_zero, List.nil_append] at ht
          refine ⟨t, ?_⟩
          have he : encSym (acc :: decodeAux rest 0)
              = List.replicate acc Symbol.one ++ Symbol.zero :: encSym (decodeAux rest 0) := by
            unfold encSym; rw [List.flatMap_cons]; simp
          show List.replicate acc Symbol.one ++ (bitToSymbol false :: rest.map bitToSymbol)
            = encSym (acc :: decodeAux rest 0) ++ List.replicate t Symbol.one
          rw [he, show bitToSymbol false = Symbol.zero from rfl, ht]
          simp [List.append_assoc]

/-- **Decode-trailing.** An arbitrary certificate's on-tape symbol image is the re-encoded
    decoded choice sequence followed by a run of `t` trailing `one`s. So the loop, on any cert,
    processes `is = decodeChoiceSeq cert` and then meets `1^t` — handled by the exhaustion
    machinery (`resolveApplyFQ_reject_ones`). Anchors adversarial-cert soundness. -/
theorem decode_trailing (cert : BitString) :
    ∃ t, cert.map bitToSymbol = encSym (decodeChoiceSeq cert) ++ List.replicate t Symbol.one := by
  obtain ⟨t, ht⟩ := decodeAux_map_bitToSymbol cert 0
  simp only [List.replicate_zero, List.nil_append] at ht
  exact ⟨t, ht⟩

/-- **`simStepCLQ` exhaustion reject (run of ones).** Generalises `simStepCLQ_exhaust_reject` from
    the single sentinel `[one]` to a run `replicate (s+1) one`: `markToChoicesSkip` lands on the
    first `one`, then `resolveApplyFQ_reject_ones` rejects. -/
theorem simStepCLQ_exhaust_reject_ones (D' : Nat) (cl : List (Transition n)) (σ : Symbol)
    (rightCodes markLeft : List Symbol) (Kc s : Nat)
    (hrcb : ∀ x ∈ rightCodes, x ≠ Symbol.blank) :
    ∃ tout, RunToReject (simStepCLQ (D' + 1) cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate (s + 1) Symbol.one⟩ tout := by
  have ha : (code2 σ).1 ≠ Symbol.blank := by cases σ <;> decide
  have hb : (code2 σ).2 ≠ Symbol.blank := by cases σ <;> decide
  have hcode : code σ ++ rightCodes = (code2 σ).1 :: (code2 σ).2 :: rightCodes := by
    rw [code_eq_code2]; rfl
  have hrev : (code σ).reverse = [(code2 σ).2, (code2 σ).1] := by cases σ <;> rfl
  have hmtc := markToChoicesSkip_run (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc
    Symbol.one (List.replicate s Symbol.one) ha hb hrcb (by decide)
  obtain ⟨tout, hra⟩ := resolveApplyFQ_reject_ones (D' + 1) cl s
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft)
  refine ⟨tout, ?_⟩
  unfold simStepCLQ
  rw [show List.replicate (s + 1) Symbol.one = Symbol.one :: List.replicate s Symbol.one
      from List.replicate_succ, hcode]
  rw [← hrev] at hmtc
  exact RunToReject.seqAR hmtc hra

/-- **Generalized exhaustion step (cfgTape form, run of ones).** Like `driverLoop_exhaust_tape`
    but the cert region is `replicate (s+1) one` (≥ 1 trailing ones, e.g. an appended sentinel
    plus an adversarial trailing run): the loop halt-REJECTS. -/
theorem driverLoop_exhaust_ones_tape (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (lc rc : List Symbol) (Kc s : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hlcb : ∀ x ∈ lc, x ≠ Symbol.blank) (hlcm : ∀ x ∈ lc, x ≠ Symbol.mark)
    (hrcb : ∀ x ∈ rc, x ≠ Symbol.blank) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ rc Kc (List.replicate (s + 1) Symbol.one)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q lc σ rc Kc (List.replicate (s + 1) Symbol.one)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate (s + 1) Symbol.one)) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ rc Kc (List.replicate (s + 1) Symbol.one) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTape q lc σ rc Kc (List.replicate (s + 1) Symbol.one) = ⟨[Symbol.blank], c, cs⟩ := by
    unfold cfgTape headAt; rw [hcs]; rfl
  have hn : 0 < n := by omega
  have hpre : ∀ x ∈ List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc,
      x ≠ Symbol.mark := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm x h2
  obtain ⟨tout0, hsc⟩ := simStepCLQ_exhaust_reject_ones D' (ntm.choices q σ) σ rc
    ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc).reverse
      ++ Symbol.zero :: (List.replicate q.val Symbol.one ++ [Symbol.blank])) Kc s hrcb
  have hsimstep := simStepQ_reject_run (D' + 1) ntm q σ rc
    ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc).reverse
      ++ Symbol.zero :: (List.replicate q.val Symbol.one ++ [Symbol.blank]))
    (List.replicate (s + 1) Symbol.one) Kc _ hsc
  have hqleafq := qLeafQ_reject_run (D' + 1) ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
    (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate (s + 1) Symbol.one)
    _ hpre hsimstep
  have hleaf := qLeafLoop_reject_run (D' + 1) ntm q _ _ hqleafq
  have hbody := driverLoopBody_reject_run (D' + 1) ntm q [Symbol.blank] _ c cs _
    (hcs.symm.trans hsplit) hleaf
  obtain ⟨M, hM⟩ := loop_iterate_reject (driverLoopBody (D' + 1) ntm) Symbol.mark
    ⟨[Symbol.blank], c, cs⟩ _ hbody hc
    (driverLoopBody_no_revisit (D' + 1) ntm hn ⟨[Symbol.blank], c, cs⟩)
  exact ⟨M, _, by rw [hin]; exact hM⟩

/-- **Unified generalized exhaustion (cfgTapeOf form).** From `cfgTapeOf q t Kc (replicate (s+1)
    one)` the loop halt-rejects, for any tape. -/
theorem driverLoop_exhaust_ones (D : Nat) (ntm : EffNTM n) (q : Fin n) (t : Tape) (Kc s : Nat)
    (hn2 : 2 ≤ n) (hD : 0 < D) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q t Kc (List.replicate (s + 1) Symbol.one)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  unfold cfgTapeOf
  exact driverLoop_exhaust_ones_tape D ntm q t.head (t.left.reverse.flatMap code)
    (t.right.flatMap code) Kc s hn2 hD
    (fun x hx h => flatMap_code_ne_blank _ (h ▸ hx))
    (fun x hx h => flatMap_code_ne_mark _ (h ▸ hx))
    (fun x hx h => flatMap_code_ne_blank _ (h ▸ hx))

/-- **Exhaustion run (run of ones).** Like `driverLoop_exhausts_of_run` but the cert region is
    `encSym is ++ replicate (s+1) one`: after the running prefix, the loop meets `≥1` trailing
    ones and halt-REJECTS (`driverLoop_exhaust_ones`). -/
theorem driverLoop_exhausts_ones_of_run (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q qf : Fin n) (Kc s : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hqf : (ntm.runChoices c is).state = MachineState.running qf) :
    ∃ M tout, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ List.replicate (s + 1) Symbol.one)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  have hrun := runChoices_running_prefix ntm c is qf hqf
  obtain ⟨M1, qf', h1, _, _⟩ := driverLoop_runMany D ntm is c q Kc
    (List.replicate (s + 1) Symbol.one) hq hrun hiD hpadL hpadR
  obtain ⟨M2, tout, h2⟩ := driverLoop_exhaust_ones D ntm qf' (ntm.runChoices c is).tape
    (Kc + sumPlus is) s hn2 hD
  exact ⟨M1 + M2, tout, by rw [steps_add, h1]; exact h2⟩

/-- **LOOP-LEVEL SOUNDNESS for ARBITRARY cert regions.** On the verifier tape whose cert region
    is `encSym is ++ replicate (s+1) one` — the form an arbitrary certificate takes after decode
    (`decode_trailing`) once a cert-end sentinel is appended (so `≥1` trailing ones) — loop
    halt-ACCEPT ⟹ replaying `is` ends `halted accept`. The adversarial-cert generalization of
    `loop_soundness`; combines `loop_sound_of_exhaust` with `driverLoop_exhausts_ones_of_run`. -/
theorem loop_soundness_ones (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc s : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    {Ma : Nat} {ta : Tape}
    (hacc : steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ List.replicate (s + 1) Symbol.one)⟩ Ma
      = ⟨MachineState.halted HaltState.accept, ta⟩) :
    (ntm.runChoices c is).state = MachineState.halted HaltState.accept := by
  refine loop_sound_of_exhaust D ntm is c q Kc (List.replicate (s + 1) Symbol.one)
    hn2 hq hiD hpadL hpadR ?_ hacc
  intro qf hqf
  exact driverLoop_exhausts_ones_of_run D ntm is c q qf Kc s hn2 hD hq hiD hpadL hpadR hqf

/-- **ADVERSARIAL-CERT soundness bridge.** For an ARBITRARY certificate `cert`, if the driver
    loop halt-ACCEPTS on the padded init config whose cert region is the sentinel-appended cert
    image `cert.map bitToSymbol ++ [one]`, then `nAccepts_eff ntm input`. The appended sentinel
    guarantees `≥1` trailing ones (`decode_trailing` gives `cert.map = encSym is ++ 1^t`, so with
    the sentinel `= encSym is ++ 1^(t+1)`), so the exhaustion case provably rejects regardless of
    how the adversary shaped `cert`. Chains `loop_soundness_ones` ∘ `runChoices_state_padTape` ∘
    `runChoices_accept_iff_reach`, with `is = decodeChoiceSeq cert`. The real backward direction
    for arbitrary certs (the O1-soundness guarantee), modulo the on-tape decode/setup/pad/append. -/
theorem loop_accept_imp_nAccepts_arbitrary (D : Nat) (ntm : EffNTM n) (input cert : BitString)
    (P Kc : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hiD : ∀ i ∈ decodeChoiceSeq cert, i < D) (hP : (decodeChoiceSeq cert).length ≤ P)
    {Ma : Nat} {ta : Tape}
    (hacc : steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf ntm.start (padTape (initTape input) P) Kc
            (cert.map bitToSymbol ++ [Symbol.one])⟩ Ma
      = ⟨MachineState.halted HaltState.accept, ta⟩) :
    nAccepts_eff ntm input := by
  obtain ⟨t, ht⟩ := decode_trailing cert
  rw [show cert.map bitToSymbol ++ [Symbol.one]
        = encSym (decodeChoiceSeq cert) ++ List.replicate (t + 1) Symbol.one from by
    rw [ht, List.append_assoc, ← List.replicate_succ']] at hacc
  have hpadL : (decodeChoiceSeq cert).length ≤ (padTape (initTape input) P).left.length := by
    rw [padTape_left_length]; omega
  have hpadR : (decodeChoiceSeq cert).length ≤ (padTape (initTape input) P).right.length := by
    rw [padTape_right_length]; omega
  have hstate := loop_soundness_ones D ntm (decodeChoiceSeq cert)
    ⟨MachineState.running ntm.start, padTape (initTape input) P⟩ ntm.start Kc t hn2 hD rfl
    hiD hpadL hpadR hacc
  rw [runChoices_state_padTape] at hstate
  exact (runChoices_accept_iff_reach ntm input).mp ⟨decodeChoiceSeq cert, hstate⟩

/-- `loop_sound_of_exhaust` with NO global index bound (uses `driverLoop_rejects_of_run_gen`
    for the reject case). `hDf : ntm.fanout ≤ D` replaces `hiD`. -/
theorem loop_sound_of_exhaust_gen (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc : Nat) (more : List Symbol) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hDf : ntm.fanout ≤ D)
    (hq : c.state = MachineState.running q)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hexhaust : ∀ qf, (ntm.runChoices c is).state = MachineState.running qf →
      ∃ Mr tr, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ Mr
        = ⟨MachineState.halted HaltState.reject, tr⟩)
    {Ma : Nat} {ta : Tape}
    (hacc : steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ Ma
      = ⟨MachineState.halted HaltState.accept, ta⟩) :
    (ntm.runChoices c is).state = MachineState.halted HaltState.accept := by
  rcases hst : (ntm.runChoices c is).state with qf | h
  · obtain ⟨Mr, tr, hrej⟩ := hexhaust qf hst
    exact absurd hacc (driverLoop_not_accept_of_reject D ntm _ hrej Ma ta)
  · cases h with
    | accept => rfl
    | reject =>
        obtain ⟨Mr, tr, hrej⟩ := driverLoop_rejects_of_run_gen D ntm is c q Kc more
          hn2 hD hDf hq hpadL hpadR hst
        exact absurd hacc (driverLoop_not_accept_of_reject D ntm _ hrej Ma ta)

/-- `loop_soundness_ones` with NO global index bound (the exhaustion case supplies `hiD` from
    the running structure via `runChoices_indices_lt_fanout`). -/
theorem loop_soundness_ones_gen (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc s : Nat) (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D)
    (hq : c.state = MachineState.running q)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    {Ma : Nat} {ta : Tape}
    (hacc : steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ List.replicate (s + 1) Symbol.one)⟩ Ma
      = ⟨MachineState.halted HaltState.accept, ta⟩) :
    (ntm.runChoices c is).state = MachineState.halted HaltState.accept := by
  refine loop_sound_of_exhaust_gen D ntm is c q Kc (List.replicate (s + 1) Symbol.one)
    hn2 hD hDf hq hpadL hpadR ?_ hacc
  intro qf hqf
  have hrun_all := runChoices_running_prefix ntm c is qf hqf
  have hiD : ∀ i ∈ is, i < D :=
    fun i hi => Nat.lt_of_lt_of_le (runChoices_indices_lt_fanout ntm c q is hq hrun_all i hi) hDf
  exact driverLoop_exhausts_ones_of_run D ntm is c q qf Kc s hn2 hD hq hiD hpadL hpadR hqf

/-- **ADVERSARIAL-CERT soundness, NO index bound.** Like `loop_accept_imp_nAccepts_arbitrary`
    but with `hDf : ntm.fanout ≤ D` instead of `hiD` — handles certs whose decoded indices may
    exceed `D` (the loop rejects on the first such index via `driverLoop_reject_bottom`). -/
theorem loop_accept_imp_nAccepts_gen (D : Nat) (ntm : EffNTM n) (input cert : BitString)
    (P Kc : Nat) (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D)
    (hP : (decodeChoiceSeq cert).length ≤ P)
    {Ma : Nat} {ta : Tape}
    (hacc : steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf ntm.start (padTape (initTape input) P) Kc
            (cert.map bitToSymbol ++ [Symbol.one])⟩ Ma
      = ⟨MachineState.halted HaltState.accept, ta⟩) :
    nAccepts_eff ntm input := by
  obtain ⟨t, ht⟩ := decode_trailing cert
  rw [show cert.map bitToSymbol ++ [Symbol.one]
        = encSym (decodeChoiceSeq cert) ++ List.replicate (t + 1) Symbol.one from by
    rw [ht, List.append_assoc, ← List.replicate_succ']] at hacc
  have hpadL : (decodeChoiceSeq cert).length ≤ (padTape (initTape input) P).left.length := by
    rw [padTape_left_length]; omega
  have hpadR : (decodeChoiceSeq cert).length ≤ (padTape (initTape input) P).right.length := by
    rw [padTape_right_length]; omega
  have hstate := loop_soundness_ones_gen D ntm (decodeChoiceSeq cert)
    ⟨MachineState.running ntm.start, padTape (initTape input) P⟩ ntm.start Kc t hn2 hD hDf rfl
    hpadL hpadR hacc
  rw [runChoices_state_padTape] at hstate
  exact (runChoices_accept_iff_reach ntm input).mp ⟨decodeChoiceSeq cert, hstate⟩

-- ============================================================================
-- The sentinel-append gadget: write a `one` at the end of the cert region.
-- ============================================================================

/-- **Append a cert-end sentinel `one`.** From the marked layout `⟨L, mark, codes ++ blank::blank
    ::rest⟩` (head on the mark, `codes`/`rest` the ntm-cell codes and the cert symbols, all
    `zero`/`one`), walk to the end of the cert region, write a `one`, and return to the mark —
    yielding `⟨L, mark, codes ++ blank::blank::(rest ++ [one])⟩`. The fixed-composition gadget
    (no counter) that guarantees `≥1` trailing one for any cert, feeding the adversarial-cert
    exhaustion (`loop_accept_imp_nAccepts_arbitrary`). -/
def appendSentinel :=
  seq walkRightToBlank (seq moveRightOnce (seq moveRightOnce
    (seq walkRightToBlank (seq (writeAndHalt Symbol.one Direction.stay) walkLeftToMark))))

theorem appendSentinel_run (L codes rest : List Symbol)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hrestb : ∀ s ∈ rest, s ≠ Symbol.blank) (hrestm : ∀ s ∈ rest, s ≠ Symbol.mark) :
    RunTo appendSentinel ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: rest⟩
      ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.one])⟩ := by
  have s1 : RunTo walkRightToBlank ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: rest⟩
      ⟨codes.reverse ++ Symbol.mark :: L, Symbol.blank, Symbol.blank :: rest⟩ :=
    walkRightToBlank_interior_run L codes (Symbol.blank :: rest) Symbol.mark (by decide) hcodesb
  have s2 : RunTo moveRightOnce ⟨codes.reverse ++ Symbol.mark :: L, Symbol.blank, Symbol.blank :: rest⟩
      ⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩ := by
    have h := RunTo.ofStep moveRightOnce
      (step_moveRightOnce ⟨codes.reverse ++ Symbol.mark :: L, Symbol.blank, Symbol.blank :: rest⟩)
    rwa [show (⟨codes.reverse ++ Symbol.mark :: L, Symbol.blank, Symbol.blank :: rest⟩ : Tape).moveRight
        = ⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩ from by
      simp [Tape.moveRight]] at h
  have s3 : RunTo moveRightOnce ⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩
      ⟨Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
        rest.headD Symbol.blank, rest.tail⟩ := by
    have h := RunTo.ofStep moveRightOnce
      (step_moveRightOnce ⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩)
    rwa [show (⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩ : Tape).moveRight
        = ⟨Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
            rest.headD Symbol.blank, rest.tail⟩ from by
      cases rest <;> simp [Tape.moveRight]] at h
  have s4 : RunTo walkRightToBlank
      ⟨Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
        rest.headD Symbol.blank, rest.tail⟩
      ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
        Symbol.blank, []⟩ := by
    cases rest with
    | nil =>
        simp only [List.headD_nil, List.tail_nil, List.reverse_nil, List.nil_append]
        exact RunTo.ofStep walkRightToBlank (step_walkRightToBlank_blank _ rfl)
    | cons r rs =>
        have hr : r ≠ Symbol.blank := hrestb r (by simp)
        have hrs : ∀ s ∈ rs, s ≠ Symbol.blank := fun s hs => hrestb s (by simp [hs])
        have h := walkRightToBlank_run_gen
          (Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L) rs r hr hrs
        simp only [List.headD_cons, List.tail_cons]
        rwa [show rs.reverse ++ [r] ++ (Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L)
            = (r :: rs).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L from by
          simp [List.reverse_cons, List.append_assoc]] at h
  have s5 : RunTo (writeAndHalt Symbol.one Direction.stay)
      ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, []⟩
      ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.one, []⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, []⟩)
    rwa [show applyMove ((⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
            Symbol.blank, []⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.one, []⟩
      from by simp [Tape.write, applyMove]] at h
  have hpre : ∀ s ∈ rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse, s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact hrestm s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · rcases List.mem_cons.1 h2 with rfl | h3
        · decide
        · exact hcodesm s (List.mem_reverse.1 h3)
  have s6 : RunTo walkLeftToMark
      ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.one, []⟩
      ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.one])⟩ := by
    have h := walkLeftToMark_run (rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse) []
      Symbol.one L (by decide) hpre
    rw [show (rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse) ++ Symbol.mark :: L
          = rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L from by
        simp [List.append_assoc],
        show (rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse).reverse ++ Symbol.one :: []
          = codes ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.one]) from by
        simp [List.reverse_append, List.append_assoc]] at h
    exact h
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 s6))))

/-- **`markedDecode · appendSentinel · setupQ` produces the sentinel'd loop start layout.**
    From `initTape (encodeSD (b::bs) cert)`: decode → marked layout, append the cert-end sentinel
    `one`, then setup → `cfgTapeOf ntm.start (initTape (b::bs)) 0 (cert.map bitToSymbol ++ [one])`.
    The cert region now carries the sentinel for ANY cert — exactly `loop_accept_imp_nAccepts_
    arbitrary`'s precondition. Only the padding gadget (`initTape → padTape`) now remains. -/
theorem decodeAppendSetup_run (ntm : EffNTM n) (b : Bit) (bs cert : BitString) :
    RunTo (seq markedDecode (seq appendSentinel (setupQ ntm.start)))
      (initTape (encodeSD (b :: bs) cert))
      (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol ++ [Symbol.one])) := by
  have hcodesb : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.blank := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_blank _ (heq ▸ h)
    · exact flatMap_code_ne_blank _ (heq ▸ h)
  have hcodesm : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.mark := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_mark _ (heq ▸ h)
    · exact flatMap_code_ne_mark _ (heq ▸ h)
  have hrestb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hrestm : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  -- layoutTape2 in `⟨[], mark, codes ++ blank::blank::X⟩` form, for any cert region X.
  have hlay : ∀ (X : List Symbol), layoutTape2 (initTape (b :: bs)) X
      = ⟨[], Symbol.mark, (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
          ++ Symbol.blank :: Symbol.blank :: X⟩ := by
    intro X; unfold layoutTape2; simp [initTape, List.append_assoc]
  have happend : RunTo appendSentinel (layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol))
      (layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.one])) := by
    rw [hlay, hlay]
    exact appendSentinel_run [] (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
      (cert.map bitToSymbol) hcodesb hcodesm hrestb hrestm
  have hsetup := setupQ_run (n := n) ntm.start [] ((bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol ++ [Symbol.one]) (bitToSymbol b) (by simp)
  have hlayout' : layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.one])
      = ⟨([] : List Symbol).reverse, Symbol.mark,
          code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code
            ++ Symbol.blank :: Symbol.blank :: (cert.map bitToSymbol ++ [Symbol.one])⟩ := by
    unfold layoutTape2; simp [initTape]
  have hcfg : cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol ++ [Symbol.one])
      = cfgTape ntm.start [] (bitToSymbol b) ((bs.map bitToSymbol).flatMap code) 0
          (cert.map bitToSymbol ++ [Symbol.one]) := by
    unfold cfgTapeOf; simp [initTape]
  rw [hcfg]
  refine RunTo.seq (decodeToLayout b bs cert) (RunTo.seq happend ?_)
  rw [hlayout']
  exact hsetup

/-- **Adversarial-cert verifier soundness, modulo the padding gadget.** For the verifier
    `seq (markedDecode · appendSentinel · setupQ) (pad · loop)`, if it halt-accepts on
    `initTape (encodeSD (b::bs) cert)` for an ARBITRARY `cert` (with `pad` carrying the unpadded
    sentinel'd loop config to the padded one, and the decoded indices `< D`, `≤ P`), then
    `nAccepts_eff ntm (b::bs)`. The `appendSentinel` stage guarantees the cert region ends in a
    `one`, so `loop_accept_imp_nAccepts_arbitrary` applies regardless of how the adversary shaped
    `cert`. The REAL O1-soundness backward direction at verifier level — only `pad` is abstracted. -/
theorem verifier_sound_of_pad_arbitrary (D : Nat) (ntm : EffNTM n) (b : Bit) (bs cert : BitString)
    (P : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    {npad : Nat} (pad : TM npad)
    (hiD : ∀ i ∈ decodeChoiceSeq cert, i < D) (hP : (decodeChoiceSeq cert).length ≤ P)
    (hpad : RunTo pad
        (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol ++ [Symbol.one]))
        (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol ++ [Symbol.one])))
    {K : Nat}
    (hacc : (steps (seq (seq markedDecode (seq appendSentinel (setupQ ntm.start)))
          (seq pad (loop_with_exit (driverLoopBody D ntm) Symbol.mark)))
        ⟨MachineState.running (seq (seq markedDecode (seq appendSentinel (setupQ ntm.start)))
            (seq pad (loop_with_exit (driverLoopBody D ntm) Symbol.mark))).start,
          initTape (encodeSD (b :: bs) cert)⟩ K).state
      = MachineState.halted HaltState.accept) :
    nAccepts_eff ntm (b :: bs) := by
  obtain ⟨k1, hk1⟩ := seq_accept_decompose (seq markedDecode (seq appendSentinel (setupQ ntm.start)))
    (seq pad (loop_with_exit (driverLoopBody D ntm) Symbol.mark))
    (initTape (encodeSD (b :: bs) cert))
    (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol ++ [Symbol.one]))
    (decodeAppendSetup_run ntm b bs cert) hacc
  obtain ⟨k2, hk2⟩ := seq_accept_decompose pad
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (cfgTapeOf ntm.start (initTape (b :: bs)) 0 (cert.map bitToSymbol ++ [Symbol.one]))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol ++ [Symbol.one]))
    hpad hk1
  exact loop_accept_imp_nAccepts_arbitrary D ntm (b :: bs) cert P 0 hn2 hD hiD hP
    (config_state_accept _ hk2)

-- ============================================================================
-- The padding gadget — LEFT pad: write `P` code-blank cells (`[zero,one]`) into
-- the empty left side, ending with the head back on the mark.
-- ============================================================================

/-- Write one `code blank = [zero,one]` cell-pair to the left (into blank space), advancing the
    head two cells left: `⟨[], h, R⟩ ↦ ⟨[], zero, one :: h :: R⟩`. The atomic left-pad step. -/
def padLeftStep :=
  seq moveLeftOnce (seq (writeAndHalt Symbol.one Direction.stay)
    (seq moveLeftOnce (writeAndHalt Symbol.zero Direction.stay)))

theorem padLeftStep_run (h : Symbol) (R : List Symbol) :
    RunTo padLeftStep ⟨[], h, R⟩ ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ := by
  have sa : RunTo moveLeftOnce ⟨[], h, R⟩ ⟨[], Symbol.blank, h :: R⟩ := by
    have hh := RunTo.ofStep moveLeftOnce (step_moveLeftOnce ⟨[], h, R⟩)
    rwa [show (⟨[], h, R⟩ : Tape).moveLeft = ⟨[], Symbol.blank, h :: R⟩ from by simp [Tape.moveLeft]] at hh
  have sb : RunTo (writeAndHalt Symbol.one Direction.stay) ⟨[], Symbol.blank, h :: R⟩
      ⟨[], Symbol.one, h :: R⟩ := by
    have hh := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay ⟨[], Symbol.blank, h :: R⟩)
    rwa [show applyMove ((⟨[], Symbol.blank, h :: R⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨[], Symbol.one, h :: R⟩ from by simp [Tape.write, applyMove]] at hh
  have sc : RunTo moveLeftOnce ⟨[], Symbol.one, h :: R⟩ ⟨[], Symbol.blank, Symbol.one :: h :: R⟩ := by
    have hh := RunTo.ofStep moveLeftOnce (step_moveLeftOnce ⟨[], Symbol.one, h :: R⟩)
    rwa [show (⟨[], Symbol.one, h :: R⟩ : Tape).moveLeft = ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
      from by simp [Tape.moveLeft]] at hh
  have sd : RunTo (writeAndHalt Symbol.zero Direction.stay) ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
      ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ := by
    have hh := RunTo.ofStep (writeAndHalt Symbol.zero Direction.stay)
      (step_writeAndHalt Symbol.zero Direction.stay ⟨[], Symbol.blank, Symbol.one :: h :: R⟩)
    rwa [show applyMove ((⟨[], Symbol.blank, Symbol.one :: h :: R⟩ : Tape).write Symbol.zero) Direction.stay
        = ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ from by simp [Tape.write, applyMove]] at hh
  exact RunTo.seq sa (RunTo.seq sb (RunTo.seq sc sd))

/-- The `P`-fold left-pad writer's resulting tape (recursive spec). -/
def padResult : Nat → Symbol → List Symbol → Tape
  | 0,     h, R => ⟨[], h, R⟩
  | P + 1, h, R => padResult P Symbol.zero (Symbol.one :: h :: R)

/-- Size of `writeNPairs`. -/
def wnpSize : Nat → Nat
  | 0     => 1
  | P + 1 => (1 + (1 + (1 + 1))) + wnpSize P

/-- Write `P` code-blank cell-pairs leftward (no return). -/
def writeNPairs : (P : Nat) → TM (wnpSize P)
  | 0     => idTMn 0
  | P + 1 => seq padLeftStep (writeNPairs P)

theorem writeNPairs_run : ∀ (P : Nat) (h : Symbol) (R : List Symbol),
    RunTo (writeNPairs P) ⟨[], h, R⟩ (padResult P h R)
  | 0,     h, R => by exact idTMn_run 0 _
  | P + 1, h, R => by
      show RunTo (seq padLeftStep (writeNPairs P)) ⟨[], h, R⟩ (padResult (P + 1) h R)
      exact RunTo.seq (padLeftStep_run h R) (writeNPairs_run P Symbol.zero (Symbol.one :: h :: R))

/-- The left-pad cells: `P` copies of `code blank = [zero,one]`. -/
def padCodesL (P : Nat) : List Symbol := (List.replicate P Symbol.blank).flatMap code

theorem padCodesL_succ (P : Nat) :
    padCodesL (P + 1) = Symbol.zero :: Symbol.one :: padCodesL P := by
  unfold padCodesL; rw [List.replicate_succ, List.flatMap_cons]; rfl

/-- `padCodesL P` is `[zero,one]^P`, so appending another `[zero,one]` commutes. -/
theorem padCodesL_comm (P : Nat) :
    padCodesL P ++ [Symbol.zero, Symbol.one] = Symbol.zero :: Symbol.one :: padCodesL P := by
  induction P with
  | zero => rfl
  | succ P ih => rw [padCodesL_succ]; simp only [List.cons_append]; rw [ih]

/-- **`writeNPairs` lays down `padCodesL P`.** `padResult P h R` is the head-on-first-pad-cell
    layout `padCodesL P ++ h :: R` (left empty). -/
theorem padResult_eq : ∀ (P : Nat) (h : Symbol) (R : List Symbol),
    padResult P h R
      = ⟨[], (padCodesL P ++ h :: R).headD Symbol.blank, (padCodesL P ++ h :: R).tail⟩
  | 0,     h, R => by simp [padResult, padCodesL]
  | P + 1, h, R => by
      show padResult P Symbol.zero (Symbol.one :: h :: R) = _
      rw [padResult_eq P Symbol.zero (Symbol.one :: h :: R)]
      congr 2 <;>
      · rw [show padCodesL P ++ Symbol.zero :: Symbol.one :: h :: R
              = (padCodesL P ++ [Symbol.zero, Symbol.one]) ++ h :: R from by simp,
            padCodesL_comm, padCodesL_succ]

/-- **Left pad gadget.** Write `P` code-blank cells to the left of the mark, returning the head
    to the mark: `⟨[], mark, R⟩ ↦ ⟨(padCodesL P).reverse, mark, R⟩`. (`writeNPairs P` then
    `walkRightToMark`.) -/
def padLeftCodes (P : Nat) := seq (writeNPairs P) walkRightToMark

theorem padLeftCodes_run (P : Nat) (R : List Symbol) :
    RunTo (padLeftCodes P) ⟨[], Symbol.mark, R⟩ ⟨(padCodesL P).reverse, Symbol.mark, R⟩ := by
  have hw : RunTo (writeNPairs P) ⟨[], Symbol.mark, R⟩
      ⟨[], (padCodesL P ++ Symbol.mark :: R).headD Symbol.blank,
          (padCodesL P ++ Symbol.mark :: R).tail⟩ := by
    rw [← padResult_eq]; exact writeNPairs_run P Symbol.mark R
  refine RunTo.seq hw ?_
  cases hpc : padCodesL P with
  | nil =>
      simp only [hpc, List.nil_append, List.headD_cons, List.tail_cons, List.reverse_nil]
      exact RunTo.ofStep walkRightToMark (step_walkRightToMark_mark _ rfl)
  | cons c cs =>
      have hmem_c : c ∈ padCodesL P := hpc ▸ List.mem_cons_self
      have hc : c ≠ Symbol.mark := fun heq => flatMap_code_ne_mark _ (heq ▸ hmem_c)
      have hcs : ∀ s ∈ cs, s ≠ Symbol.mark :=
        fun s hs heq => flatMap_code_ne_mark _ (heq ▸ (hpc ▸ List.mem_cons_of_mem c hs))
      simp only [hpc, List.cons_append, List.headD_cons, List.tail_cons]
      have h := walkRightToMark_run [] cs c R hc hcs
      rw [show cs.reverse ++ c :: [] = (c :: cs).reverse from by simp] at h
      exact h

-- ============================================================================
-- The padding gadget — RIGHT pad core: `bubbleTM` ripple-insert carry-TM.
-- The 4 states are the carried symbol; carrying `mark` (cert-end sentinel) halts.
-- ============================================================================

/-- Encode a `Symbol` as one of 4 carry-states. -/
def symIdx : Symbol → Fin 4
  | Symbol.zero  => ⟨0, by omega⟩
  | Symbol.one   => ⟨1, by omega⟩
  | Symbol.blank => ⟨2, by omega⟩
  | Symbol.mark  => ⟨3, by omega⟩

/-- Decode a carry-state to the carried `Symbol`. -/
def idxSym (q : Fin 4) : Symbol :=
  match q.val with
  | 0 => Symbol.zero
  | 1 => Symbol.one
  | 2 => Symbol.blank
  | _ => Symbol.mark

@[simp] theorem idxSym_symIdx (s : Symbol) : idxSym (symIdx s) = s := by cases s <;> rfl

/-- Ripple-insert TM: the 4 states are the carried symbol. Carrying `mark` ⇒ re-deposit + halt;
    else write the carried symbol, move right, carry the read one. -/
def bubbleTM : TM 4 where
  start := ⟨0, by omega⟩
  transition q x :=
    if idxSym q = Symbol.mark then
      { nextState := MachineState.halted HaltState.accept, write := Symbol.mark, move := Direction.stay }
    else
      { nextState := MachineState.running (symIdx x), write := idxSym q, move := Direction.right }

theorem step_bubbleTM_ripple (c x : Symbol) (hc : c ≠ Symbol.mark) (t : Tape) (hx : t.head = x) :
    step bubbleTM ⟨MachineState.running (symIdx c), t⟩
      = ⟨MachineState.running (symIdx x), applyMove (t.write c) Direction.right⟩ := by
  unfold step bubbleTM
  simp only [Tape.read, hx, idxSym_symIdx, if_neg hc]

theorem step_bubbleTM_halt (t : Tape) :
    step bubbleTM ⟨MachineState.running (symIdx Symbol.mark), t⟩
      = ⟨MachineState.halted HaltState.accept, t.write Symbol.mark⟩ := by
  unfold step bubbleTM
  simp only [Tape.read, idxSym_symIdx, if_pos rfl]
  show (⟨MachineState.halted HaltState.accept, applyMove (t.write Symbol.mark) Direction.stay⟩ : Config 4) = _
  rfl

/-- **`bubbleTM` ripple run (raw steps, from carry-state `c`).** Inserts `c` at the front of the
    non-mark cell-list `w`, shifts `w` right one cell, re-deposits the cert-end `mark`. -/
theorem bubbleTM_run : ∀ (w : List Symbol) (c : Symbol) (L : List Symbol),
    c ≠ Symbol.mark → (∀ s ∈ w, s ≠ Symbol.mark) →
    ∃ N, steps bubbleTM
        ⟨MachineState.running (symIdx c),
          ⟨L, (w ++ [Symbol.mark]).headD Symbol.blank, (w ++ [Symbol.mark]).tail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨w.reverse ++ c :: L, Symbol.mark, []⟩⟩
    ∧ ∀ i < N, ∃ q, (steps bubbleTM
        ⟨MachineState.running (symIdx c),
          ⟨L, (w ++ [Symbol.mark]).headD Symbol.blank, (w ++ [Symbol.mark]).tail⟩⟩ i).state
        = MachineState.running q
  | [], c, L, hc, _ => by
      simp only [List.nil_append, List.headD_cons, List.tail_cons]
      refine ⟨2, ?_, ?_⟩
      · rw [show (2 : Nat) = 1 + 1 from rfl, steps_add,
          show steps bubbleTM ⟨MachineState.running (symIdx c), ⟨L, Symbol.mark, []⟩⟩ 1
            = ⟨MachineState.running (symIdx Symbol.mark),
                applyMove ((⟨L, Symbol.mark, []⟩ : Tape).write c) Direction.right⟩ from
          step_bubbleTM_ripple c Symbol.mark hc ⟨L, Symbol.mark, []⟩ rfl,
          show applyMove ((⟨L, Symbol.mark, []⟩ : Tape).write c) Direction.right
            = (⟨c :: L, Symbol.blank, []⟩ : Tape) from by simp [Tape.write, applyMove, Tape.moveRight],
          steps_succ, steps_zero, step_bubbleTM_halt ⟨c :: L, Symbol.blank, []⟩]
        simp [Tape.write]
      · intro i hi
        match i with
        | 0 => exact ⟨symIdx c, rfl⟩
        | 1 =>
            refine ⟨symIdx Symbol.mark, ?_⟩
            rw [show steps bubbleTM ⟨MachineState.running (symIdx c), ⟨L, Symbol.mark, []⟩⟩ 1
              = ⟨MachineState.running (symIdx Symbol.mark), _⟩ from
              step_bubbleTM_ripple c Symbol.mark hc ⟨L, Symbol.mark, []⟩ rfl]
  | a :: w', c, L, hc, hw => by
      simp only [List.cons_append, List.headD_cons, List.tail_cons]
      have ha : a ≠ Symbol.mark := hw a (by simp)
      have hw' : ∀ s ∈ w', s ≠ Symbol.mark := fun s hs => hw s (by simp [hs])
      obtain ⟨N, hN, hpre⟩ := bubbleTM_run w' a (c :: L) ha hw'
      have hstep1 : steps bubbleTM
          ⟨MachineState.running (symIdx c), ⟨L, a, w' ++ [Symbol.mark]⟩⟩ 1
          = ⟨MachineState.running (symIdx a),
              ⟨c :: L, (w' ++ [Symbol.mark]).headD Symbol.blank, (w' ++ [Symbol.mark]).tail⟩⟩ := by
        rw [show steps bubbleTM ⟨MachineState.running (symIdx c), ⟨L, a, w' ++ [Symbol.mark]⟩⟩ 1
            = ⟨MachineState.running (symIdx a),
                applyMove ((⟨L, a, w' ++ [Symbol.mark]⟩ : Tape).write c) Direction.right⟩ from
          step_bubbleTM_ripple c a hc ⟨L, a, w' ++ [Symbol.mark]⟩ rfl]
        congr 1
        cases hh : w' ++ [Symbol.mark] with
        | nil => simp at hh
        | cons z zs => simp [Tape.write, applyMove, Tape.moveRight, hh]
      refine ⟨N + 1, ?_, ?_⟩
      · rw [show N + 1 = 1 + N from by omega, steps_add, hstep1, hN]
        show (⟨MachineState.halted HaltState.accept, ⟨w'.reverse ++ a :: c :: L, Symbol.mark, []⟩⟩ : Config 4) = _
        simp [List.reverse_cons, List.append_assoc]
      · intro i hi
        match i with
        | 0 => exact ⟨symIdx c, rfl⟩
        | j + 1 =>
            rw [show j + 1 = 1 + j from by omega, steps_add, hstep1]
            exact hpre j (by omega)

/-- `bubbleTM` with start state carrying `v` — for `seq`-composable `RunTo`. Same transition,
    so its `steps` agree with `bubbleTM`'s. -/
def bubbleInsertSym (v : Symbol) : TM 4 := { start := symIdx v, transition := bubbleTM.transition }

theorem step_bubbleInsertSym (v : Symbol) (c : Config 4) :
    step (bubbleInsertSym v) c = step bubbleTM c := rfl

theorem steps_bubbleInsertSym (v : Symbol) (cfg : Config 4) (k : Nat) :
    steps (bubbleInsertSym v) cfg k = steps bubbleTM cfg k := by
  induction k generalizing cfg with
  | zero => rfl
  | succ k ih => rw [steps_succ, steps_succ, ih, step_bubbleInsertSym]

/-- **Ripple-insert as a `RunTo`** (composable with navigation). Insert `v` at the front of the
    non-mark cell-list `w`, shifting `w` right and re-depositing the cert-end `mark`. -/
theorem bubbleInsertSym_run (v : Symbol) (w L : List Symbol)
    (hv : v ≠ Symbol.mark) (hw : ∀ s ∈ w, s ≠ Symbol.mark) :
    RunTo (bubbleInsertSym v)
      ⟨L, (w ++ [Symbol.mark]).headD Symbol.blank, (w ++ [Symbol.mark]).tail⟩
      ⟨w.reverse ++ v :: L, Symbol.mark, []⟩ := by
  obtain ⟨N, hN, hpre⟩ := bubbleTM_run w v L hv hw
  refine ⟨N, ?_, ?_⟩
  · rw [show (bubbleInsertSym v).start = symIdx v from rfl, steps_bubbleInsertSym]; exact hN
  · intro i hi
    rw [show (bubbleInsertSym v).start = symIdx v from rfl, steps_bubbleInsertSym]
    exact hpre i hi

/-- **Return to the flag.** From the head on a `mark` (the cert-end sentinel) with a non-mark
    block `X` then the flag `mark :: flagLeft` to its left, step off and walk left to the flag:
    `⟨X ++ mark :: flagLeft, mark, []⟩ ↦ ⟨flagLeft, mark, X.reverse ++ [mark]⟩`. -/
def returnToMark := seq moveLeftOnce walkLeftToMark

theorem returnToMark_run (X flagLeft : List Symbol) (hX : ∀ s ∈ X, s ≠ Symbol.mark) (hXne : X ≠ []) :
    RunTo returnToMark ⟨X ++ Symbol.mark :: flagLeft, Symbol.mark, []⟩
      ⟨flagLeft, Symbol.mark, X.reverse ++ [Symbol.mark]⟩ := by
  obtain ⟨s0, srest, rfl⟩ := List.exists_cons_of_ne_nil hXne
  have hs0 : s0 ≠ Symbol.mark := hX s0 (by simp)
  have hsrest : ∀ s ∈ srest, s ≠ Symbol.mark := fun s hs => hX s (by simp [hs])
  have m1 : RunTo moveLeftOnce ⟨(s0 :: srest) ++ Symbol.mark :: flagLeft, Symbol.mark, []⟩
      ⟨srest ++ Symbol.mark :: flagLeft, s0, [Symbol.mark]⟩ := by
    have h := RunTo.ofStep moveLeftOnce
      (step_moveLeftOnce ⟨(s0 :: srest) ++ Symbol.mark :: flagLeft, Symbol.mark, []⟩)
    rwa [show (⟨(s0 :: srest) ++ Symbol.mark :: flagLeft, Symbol.mark, []⟩ : Tape).moveLeft
        = ⟨srest ++ Symbol.mark :: flagLeft, s0, [Symbol.mark]⟩ from by simp [Tape.moveLeft]] at h
  have w := walkLeftToMark_run srest [Symbol.mark] s0 flagLeft hs0 hsrest
  refine RunTo.seq m1 ?_
  rwa [show srest.reverse ++ s0 :: [Symbol.mark] = (s0 :: srest).reverse ++ [Symbol.mark] from by
    simp [List.reverse_cons]] at w

/-- **One pad-symbol insert (loop body).** From the flag, with code-prefix `pre` (non-blank,
    non-mark), the separator `blank::blank`, the cert `rest` (non-blank, non-mark), and the
    cert-end `mark` sentinel: navigate to the separator (insert point), ripple-insert `v` there,
    and return to the flag — appending `v` to the code-prefix (right before the separator).
    `⟨flagLeft, mark, pre ++ blank::blank::(rest++[mark])⟩ ↦ ⟨flagLeft, mark, pre ++ v::blank::blank::(rest++[mark])⟩`. -/
def padInsertStep (v : Symbol) := seq walkRightToBlank (seq (bubbleInsertSym v) returnToMark)

theorem padInsertStep_run (v : Symbol) (flagLeft pre rest : List Symbol)
    (hv : v ≠ Symbol.mark)
    (hpreb : ∀ s ∈ pre, s ≠ Symbol.blank) (hprem : ∀ s ∈ pre, s ≠ Symbol.mark)
    (hrestm : ∀ s ∈ rest, s ≠ Symbol.mark) :
    RunTo (padInsertStep v)
      ⟨flagLeft, Symbol.mark, pre ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩
      ⟨flagLeft, Symbol.mark, pre ++ v :: Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩ := by
  have s1 : RunTo walkRightToBlank
      ⟨flagLeft, Symbol.mark, pre ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩
      ⟨pre.reverse ++ Symbol.mark :: flagLeft, Symbol.blank, Symbol.blank :: (rest ++ [Symbol.mark])⟩ :=
    walkRightToBlank_interior_run flagLeft pre (Symbol.blank :: (rest ++ [Symbol.mark])) Symbol.mark
      (by decide) hpreb
  have hw : ∀ s ∈ Symbol.blank :: Symbol.blank :: rest, s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | h1
    · decide
    · rcases List.mem_cons.1 h1 with rfl | h2
      · decide
      · exact hrestm s h2
  have s2 := bubbleInsertSym_run v (Symbol.blank :: Symbol.blank :: rest)
    (pre.reverse ++ Symbol.mark :: flagLeft) hv hw
  -- normalise s2's headD/tail input to match s1's output
  rw [show (Symbol.blank :: Symbol.blank :: rest ++ [Symbol.mark]).headD Symbol.blank = Symbol.blank from rfl,
      show (Symbol.blank :: Symbol.blank :: rest ++ [Symbol.mark]).tail = Symbol.blank :: (rest ++ [Symbol.mark]) from rfl] at s2
  -- s3: return to flag. X = (blank::blank::rest).reverse ++ v :: pre.reverse
  have hXm : ∀ s ∈ (Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse, s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact hw s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with rfl | h2
      · exact hv
      · exact hprem s (List.mem_reverse.1 h2)
  have hXne : (Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse ≠ [] := by
    simp [List.reverse_cons]
  have s3 := returnToMark_run ((Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse)
    flagLeft hXm hXne
  -- align s2's output left with s3's input left
  rw [show (Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: (pre.reverse ++ Symbol.mark :: flagLeft)
        = ((Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse) ++ Symbol.mark :: flagLeft
      from by simp [List.append_assoc]] at s2
  -- align s3's output right with the target
  rw [show ((Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse).reverse ++ [Symbol.mark]
        = pre ++ v :: Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark]) from by
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]] at s3
  exact RunTo.seq s1 (RunTo.seq s2 s3)

/-- Size of `padRightPairs`. -/
def prSize : Nat → Nat
  | 0     => 1
  | P + 1 => 7 + (7 + prSize P)

/-- **The right-pad insert loop.** `P` iterations, each inserting a `[zero,one]` pair before the
    separator — appending `padCodesL P` to the code-prefix. -/
def padRightPairs : (P : Nat) → TM (prSize P)
  | 0     => idTMn 0
  | P + 1 => seq (padInsertStep Symbol.zero) (seq (padInsertStep Symbol.one) (padRightPairs P))

theorem padRightPairs_run : ∀ (P : Nat) (flagLeft pre rest : List Symbol),
    (∀ s ∈ pre, s ≠ Symbol.blank) → (∀ s ∈ pre, s ≠ Symbol.mark) → (∀ s ∈ rest, s ≠ Symbol.mark) →
    RunTo (padRightPairs P)
      ⟨flagLeft, Symbol.mark, pre ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩
      ⟨flagLeft, Symbol.mark, (pre ++ padCodesL P) ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩
  | 0, flagLeft, pre, rest, _, _, _ => by
      show RunTo (idTMn 0) _ _
      rw [show pre ++ padCodesL 0 = pre from by simp [padCodesL]]
      exact idTMn_run 0 _
  | P + 1, flagLeft, pre, rest, hpreb, hprem, hrestm => by
      have hpreb0 : ∀ s ∈ pre ++ [Symbol.zero], s ≠ Symbol.blank := by
        intro s hs; rcases List.mem_append.1 hs with h | h
        · exact hpreb s h
        · rw [List.mem_singleton] at h; subst h; decide
      have hprem0 : ∀ s ∈ pre ++ [Symbol.zero], s ≠ Symbol.mark := by
        intro s hs; rcases List.mem_append.1 hs with h | h
        · exact hprem s h
        · rw [List.mem_singleton] at h; subst h; decide
      have hpreb1 : ∀ s ∈ pre ++ [Symbol.zero] ++ [Symbol.one], s ≠ Symbol.blank := by
        intro s hs; rcases List.mem_append.1 hs with h | h
        · exact hpreb0 s h
        · rw [List.mem_singleton] at h; subst h; decide
      have hprem1 : ∀ s ∈ pre ++ [Symbol.zero] ++ [Symbol.one], s ≠ Symbol.mark := by
        intro s hs; rcases List.mem_append.1 hs with h | h
        · exact hprem0 s h
        · rw [List.mem_singleton] at h; subst h; decide
      have h0 := padInsertStep_run Symbol.zero flagLeft pre rest (by decide) hpreb hprem hrestm
      have h1 := padInsertStep_run Symbol.one flagLeft (pre ++ [Symbol.zero]) rest (by decide)
        hpreb0 hprem0 hrestm
      have hrec := padRightPairs_run P flagLeft (pre ++ [Symbol.zero] ++ [Symbol.one]) rest
        hpreb1 hprem1 hrestm
      rw [show pre ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])
            = (pre ++ [Symbol.zero]) ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark]) from by
          simp] at h0
      rw [show (pre ++ [Symbol.zero]) ++ Symbol.one :: Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])
            = (pre ++ [Symbol.zero] ++ [Symbol.one]) ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])
          from by simp] at h1
      rw [show pre ++ [Symbol.zero] ++ [Symbol.one] ++ padCodesL P = pre ++ padCodesL (P + 1) from by
          rw [padCodesL_succ]; simp] at hrec
      show RunTo (seq (padInsertStep Symbol.zero) (seq (padInsertStep Symbol.one) (padRightPairs P))) _ _
      exact RunTo.seq h0 (RunTo.seq h1 hrec)

/-- **Place the cert-end `mark` sentinel.** Mirror of `appendSentinel` but writes a `mark` at the
    cert end and returns to the flag via `returnToMark` (so the just-written mark isn't mistaken
    for the flag). `⟨L, mark, codes ++ blank::blank::rest⟩ ↦ ⟨L, mark, codes ++ blank::blank::(rest++[mark])⟩`. -/
def placeSentinel :=
  seq walkRightToBlank (seq moveRightOnce (seq moveRightOnce
    (seq walkRightToBlank (seq (writeAndHalt Symbol.mark Direction.stay) returnToMark))))

theorem placeSentinel_run (L codes rest : List Symbol)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hrestb : ∀ s ∈ rest, s ≠ Symbol.blank) (hrestm : ∀ s ∈ rest, s ≠ Symbol.mark) :
    RunTo placeSentinel ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: rest⟩
      ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩ := by
  have s1 : RunTo walkRightToBlank ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: rest⟩
      ⟨codes.reverse ++ Symbol.mark :: L, Symbol.blank, Symbol.blank :: rest⟩ :=
    walkRightToBlank_interior_run L codes (Symbol.blank :: rest) Symbol.mark (by decide) hcodesb
  have s2 : RunTo moveRightOnce ⟨codes.reverse ++ Symbol.mark :: L, Symbol.blank, Symbol.blank :: rest⟩
      ⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩ := by
    have h := RunTo.ofStep moveRightOnce
      (step_moveRightOnce ⟨codes.reverse ++ Symbol.mark :: L, Symbol.blank, Symbol.blank :: rest⟩)
    rwa [show (⟨codes.reverse ++ Symbol.mark :: L, Symbol.blank, Symbol.blank :: rest⟩ : Tape).moveRight
        = ⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩ from by
      simp [Tape.moveRight]] at h
  have s3 : RunTo moveRightOnce ⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩
      ⟨Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
        rest.headD Symbol.blank, rest.tail⟩ := by
    have h := RunTo.ofStep moveRightOnce
      (step_moveRightOnce ⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩)
    rwa [show (⟨Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, rest⟩ : Tape).moveRight
        = ⟨Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
            rest.headD Symbol.blank, rest.tail⟩ from by
      cases rest <;> simp [Tape.moveRight]] at h
  have s4 : RunTo walkRightToBlank
      ⟨Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
        rest.headD Symbol.blank, rest.tail⟩
      ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
        Symbol.blank, []⟩ := by
    cases rest with
    | nil =>
        simp only [List.headD_nil, List.tail_nil, List.reverse_nil, List.nil_append]
        exact RunTo.ofStep walkRightToBlank (step_walkRightToBlank_blank _ rfl)
    | cons r rs =>
        have hr : r ≠ Symbol.blank := hrestb r (by simp)
        have hrs : ∀ s ∈ rs, s ≠ Symbol.blank := fun s hs => hrestb s (by simp [hs])
        have h := walkRightToBlank_run_gen
          (Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L) rs r hr hrs
        simp only [List.headD_cons, List.tail_cons]
        rwa [show rs.reverse ++ [r] ++ (Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L)
            = (r :: rs).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L from by
          simp [List.reverse_cons, List.append_assoc]] at h
  have s5 : RunTo (writeAndHalt Symbol.mark Direction.stay)
      ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, []⟩
      ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.mark, []⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.blank, []⟩)
    rwa [show applyMove ((⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L,
            Symbol.blank, []⟩ : Tape).write Symbol.mark) Direction.stay
        = ⟨rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L, Symbol.mark, []⟩
      from by simp [Tape.write, applyMove]] at h
  have hXm : ∀ s ∈ rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse, s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact hrestm s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · rcases List.mem_cons.1 h2 with rfl | h3
        · decide
        · exact hcodesm s (List.mem_reverse.1 h3)
  have s6 := returnToMark_run (rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse) L hXm
    (by simp [List.reverse_cons])
  rw [show (rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse) ++ Symbol.mark :: L
        = rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse ++ Symbol.mark :: L from by
      simp [List.append_assoc],
      show (rest.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse).reverse ++ [Symbol.mark]
        = codes ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark]) from by
      simp [List.reverse_append, List.append_assoc]] at s6
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 s6))))

/-- **General return-to-flag.** From any head `h` with a non-mark block `X` then the flag
    `mark :: flagLeft` to its left: step off and walk left to the flag, depositing `h` to the
    flag's right. `⟨X ++ mark::flagLeft, h, R⟩ ↦ ⟨flagLeft, mark, X.reverse ++ h :: R⟩`. -/
theorem returnToMarkGen (X flagLeft R : List Symbol) (h : Symbol)
    (hX : ∀ s ∈ X, s ≠ Symbol.mark) (hXne : X ≠ []) :
    RunTo returnToMark ⟨X ++ Symbol.mark :: flagLeft, h, R⟩
      ⟨flagLeft, Symbol.mark, X.reverse ++ h :: R⟩ := by
  obtain ⟨x0, xrest, rfl⟩ := List.exists_cons_of_ne_nil hXne
  have hx0 : x0 ≠ Symbol.mark := hX x0 (by simp)
  have hxrest : ∀ s ∈ xrest, s ≠ Symbol.mark := fun s hs => hX s (by simp [hs])
  have m1 : RunTo moveLeftOnce ⟨(x0 :: xrest) ++ Symbol.mark :: flagLeft, h, R⟩
      ⟨xrest ++ Symbol.mark :: flagLeft, x0, h :: R⟩ := by
    have hh := RunTo.ofStep moveLeftOnce
      (step_moveLeftOnce ⟨(x0 :: xrest) ++ Symbol.mark :: flagLeft, h, R⟩)
    rwa [show (⟨(x0 :: xrest) ++ Symbol.mark :: flagLeft, h, R⟩ : Tape).moveLeft
        = ⟨xrest ++ Symbol.mark :: flagLeft, x0, h :: R⟩ from by simp [Tape.moveLeft]] at hh
  have w := walkLeftToMark_run xrest (h :: R) x0 flagLeft hx0 hxrest
  refine RunTo.seq m1 ?_
  rwa [show xrest.reverse ++ x0 :: h :: R = (x0 :: xrest).reverse ++ h :: R from by
    simp [List.reverse_cons]] at w

/-- Move right off the flag and walk to the next `mark` (the cert-end sentinel). -/
def flagToNextMark := seq moveRightOnce walkRightToMark

theorem flagToNextMark_run (L mid R : List Symbol)
    (hmid : ∀ s ∈ mid, s ≠ Symbol.mark) (hmidne : mid ≠ []) :
    RunTo flagToNextMark ⟨L, Symbol.mark, mid ++ Symbol.mark :: R⟩
      ⟨mid.reverse ++ Symbol.mark :: L, Symbol.mark, R⟩ := by
  obtain ⟨m0, mrest, rfl⟩ := List.exists_cons_of_ne_nil hmidne
  have hm0 : m0 ≠ Symbol.mark := hmid m0 (by simp)
  have hmrest : ∀ s ∈ mrest, s ≠ Symbol.mark := fun s hs => hmid s (by simp [hs])
  have m1 : RunTo moveRightOnce ⟨L, Symbol.mark, (m0 :: mrest) ++ Symbol.mark :: R⟩
      ⟨Symbol.mark :: L, m0, mrest ++ Symbol.mark :: R⟩ := by
    have hh := RunTo.ofStep moveRightOnce
      (step_moveRightOnce ⟨L, Symbol.mark, (m0 :: mrest) ++ Symbol.mark :: R⟩)
    rwa [show (⟨L, Symbol.mark, (m0 :: mrest) ++ Symbol.mark :: R⟩ : Tape).moveRight
        = ⟨Symbol.mark :: L, m0, mrest ++ Symbol.mark :: R⟩ from by simp [Tape.moveRight]] at hh
  have w := walkRightToMark_run (Symbol.mark :: L) mrest m0 R hm0 hmrest
  refine RunTo.seq m1 ?_
  rwa [show mrest.reverse ++ m0 :: Symbol.mark :: L = (m0 :: mrest).reverse ++ Symbol.mark :: L from by
    simp [List.reverse_cons]] at w

/-- **Convert the cert-end `mark` sentinel to the `[one]` soundness sentinel.** Overwrites the
    pad-loop's `mark` terminator with `one` (so it doubles as the exhaustion sentinel — no
    trailing blank, no separate append). `⟨L, mark, codes ++ blank::blank::(rest++[mark])⟩ ↦
    ⟨L, mark, codes ++ blank::blank::(rest++[one])⟩`. -/
def sentinelToOne := seq flagToNextMark (seq (writeAndHalt Symbol.one Direction.stay) returnToMark)

theorem sentinelToOne_run (L codes rest : List Symbol)
    (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark) (hrestm : ∀ s ∈ rest, s ≠ Symbol.mark) :
    RunTo sentinelToOne ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩
      ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.one])⟩ := by
  have hmid : ∀ s ∈ codes ++ Symbol.blank :: Symbol.blank :: rest, s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact hcodesm s h
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · rcases List.mem_cons.1 h2 with rfl | h3
        · decide
        · exact hrestm s h3
  have s1 := flagToNextMark_run L (codes ++ Symbol.blank :: Symbol.blank :: rest) [] hmid (by simp)
  rw [show (codes ++ Symbol.blank :: Symbol.blank :: rest) ++ Symbol.mark :: []
        = codes ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark]) from by simp] at s1
  have s2 : RunTo (writeAndHalt Symbol.one Direction.stay)
      ⟨(codes ++ Symbol.blank :: Symbol.blank :: rest).reverse ++ Symbol.mark :: L, Symbol.mark, []⟩
      ⟨(codes ++ Symbol.blank :: Symbol.blank :: rest).reverse ++ Symbol.mark :: L, Symbol.one, []⟩ := by
    have hh := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        ⟨(codes ++ Symbol.blank :: Symbol.blank :: rest).reverse ++ Symbol.mark :: L, Symbol.mark, []⟩)
    rwa [show applyMove ((⟨(codes ++ Symbol.blank :: Symbol.blank :: rest).reverse ++ Symbol.mark :: L,
            Symbol.mark, []⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨(codes ++ Symbol.blank :: Symbol.blank :: rest).reverse ++ Symbol.mark :: L, Symbol.one, []⟩
      from by simp [Tape.write, applyMove]] at hh
  have hmidrev : ∀ s ∈ (codes ++ Symbol.blank :: Symbol.blank :: rest).reverse, s ≠ Symbol.mark :=
    fun s hs => hmid s (List.mem_reverse.1 hs)
  have s3 := returnToMarkGen (codes ++ Symbol.blank :: Symbol.blank :: rest).reverse L [] Symbol.one
    hmidrev (by simp)
  rw [show (codes ++ Symbol.blank :: Symbol.blank :: rest).reverse.reverse ++ Symbol.one :: []
        = codes ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.one]) from by simp] at s3
  exact RunTo.seq s1 (RunTo.seq s2 s3)

theorem padCodesL_ne_mark (P : Nat) : ∀ s ∈ padCodesL P, s ≠ Symbol.mark :=
  fun s hs heq => flatMap_code_ne_mark _ (heq ▸ hs)
theorem padCodesL_ne_blank (P : Nat) : ∀ s ∈ padCodesL P, s ≠ Symbol.blank :=
  fun s hs heq => flatMap_code_ne_blank _ (heq ▸ hs)

/-- **The right pad.** `placeSentinel · padRightPairs · sentinelToOne`: append `padCodesL P` to
    the code-prefix (right of the head), and leave a `[one]` cert-end sentinel.
    `⟨L, mark, codes ++ blank::blank::rest⟩ ↦ ⟨L, mark, (codes ++ padCodesL P) ++ blank::blank::(rest++[one])⟩`. -/
def padRight (P : Nat) := seq placeSentinel (seq (padRightPairs P) sentinelToOne)

theorem padRight_run (P : Nat) (L codes rest : List Symbol)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hrestb : ∀ s ∈ rest, s ≠ Symbol.blank) (hrestm : ∀ s ∈ rest, s ≠ Symbol.mark) :
    RunTo (padRight P) ⟨L, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: rest⟩
      ⟨L, Symbol.mark,
        (codes ++ padCodesL P) ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.one])⟩ := by
  have hcodes'm : ∀ s ∈ codes ++ padCodesL P, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesm s h
    · exact padCodesL_ne_mark P s h
  have s1 := placeSentinel_run L codes rest hcodesb hcodesm hrestb hrestm
  have s2 := padRightPairs_run P L codes rest hcodesb hcodesm hrestm
  have s3 := sentinelToOne_run L (codes ++ padCodesL P) rest hcodes'm hrestm
  exact RunTo.seq s1 (RunTo.seq s2 s3)

/-- **The full padding gadget** (on the marked layout, empty left = `initTape`): pad both sides
    with `padCodesL P` and fold in the `[one]` cert-end sentinel.
    `⟨[], mark, codes ++ blank::blank::rest⟩ ↦ ⟨(padCodesL P).reverse, mark, (codes ++ padCodesL P) ++ blank::blank::(rest++[one])⟩`. -/
def fullPad (P : Nat) := seq (padLeftCodes P) (padRight P)

theorem fullPad_run (P : Nat) (codes rest : List Symbol)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hrestb : ∀ s ∈ rest, s ≠ Symbol.blank) (hrestm : ∀ s ∈ rest, s ≠ Symbol.mark) :
    RunTo (fullPad P) ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: rest⟩
      ⟨(padCodesL P).reverse, Symbol.mark,
        (codes ++ padCodesL P) ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.one])⟩ :=
  RunTo.seq (padLeftCodes_run P (codes ++ Symbol.blank :: Symbol.blank :: rest))
    (padRight_run P (padCodesL P).reverse codes rest hcodesb hcodesm hrestb hrestm)

/-- **`markedDecode · fullPad · setupQ` produces the PADDED loop start config.** From
    `initTape (encodeSD (b::bs) cert)`: decode → marked layout, pad both sides (`fullPad`, folding
    in the `[one]` sentinel), setup → `cfgTapeOf ntm.start (padTape (initTape (b::bs)) P) 0
    (cert.map bitToSymbol ++ [one])` — exactly `loop_accept_imp_nAccepts_arbitrary` /
    `nAccepts_imp_loop_accept`'s loop start config. The full decode→pad→setup chain. -/
theorem decodeFullPadSetup_run (ntm : EffNTM n) (b : Bit) (bs cert : BitString) (P : Nat) :
    RunTo (seq markedDecode (seq (fullPad P) (setupQ ntm.start)))
      (initTape (encodeSD (b :: bs) cert))
      (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol ++ [Symbol.one])) := by
  have hcodesb : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.blank := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_blank _ (heq ▸ h)
    · exact flatMap_code_ne_blank _ (heq ▸ h)
  have hcodesm : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.mark := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_mark _ (heq ▸ h)
    · exact flatMap_code_ne_mark _ (heq ▸ h)
  have hrestb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hrestm : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  -- marked layout in `⟨[], mark, codes ++ blank::blank::cert⟩` form
  have hlay_in : layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)
      = ⟨[], Symbol.mark, (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
          ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩ := by
    unfold layoutTape2; simp [initTape, List.append_assoc]
  -- fullPad output = setupQ input layout
  have hpad := fullPad_run P (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol) hcodesb hcodesm hrestb hrestm
  have hsetup := setupQ_run (n := n) ntm.start (padCodesL P)
    ((bs.map bitToSymbol).flatMap code ++ padCodesL P) (cert.map bitToSymbol ++ [Symbol.one])
    (bitToSymbol b) (padCodesL_ne_blank P)
  -- cfgTapeOf (padTape) in cfgTape form
  have hcfg : cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol ++ [Symbol.one])
      = cfgTape ntm.start (padCodesL P) (bitToSymbol b)
          ((bs.map bitToSymbol).flatMap code ++ padCodesL P) 0 (cert.map bitToSymbol ++ [Symbol.one]) := by
    unfold cfgTapeOf padTape padCodesL; simp [initTape, List.flatMap_append, List.append_assoc]
  rw [show (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code) ++ padCodesL P
        = code (bitToSymbol b) ++ ((bs.map bitToSymbol).flatMap code ++ padCodesL P) from by
      simp [List.append_assoc]] at hpad
  rw [hcfg]
  exact RunTo.seq (decodeToLayout b bs cert) (RunTo.seq (hlay_in ▸ hpad) hsetup)

/-- **The verifier with a concrete fixed-`P` pad.** `(markedDecode · fullPad · setupQ) · loop`. -/
def verifierP (ntm : EffNTM n) (P D : Nat) :=
  seq (seq markedDecode (seq (fullPad P) (setupQ ntm.start)))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)

/-- **Adversarial-cert verifier soundness (pad discharged).** If `verifierP` halt-accepts on
    `initTape (encodeSD (b::bs) cert)` for ANY `cert` (pad amount `P ≥ |decodeChoiceSeq cert|`,
    decoded indices `< D`), then `nAccepts_eff ntm (b::bs)`. The `pad` abstraction of
    `verifier_sound_of_pad_arbitrary` is now discharged by the concrete `fullPad` /
    `decodeFullPadSetup_run`. -/
theorem verifierP_sound (D : Nat) (ntm : EffNTM n) (b : Bit) (bs cert : BitString) (P : Nat)
    (hn2 : 2 ≤ n) (hD : 0 < D)
    (hiD : ∀ i ∈ decodeChoiceSeq cert, i < D) (hP : (decodeChoiceSeq cert).length ≤ P)
    {K : Nat}
    (hacc : (steps (verifierP ntm P D)
        ⟨MachineState.running (verifierP ntm P D).start, initTape (encodeSD (b :: bs) cert)⟩ K).state
      = MachineState.halted HaltState.accept) :
    nAccepts_eff ntm (b :: bs) := by
  obtain ⟨k, hk⟩ := seq_accept_decompose (seq markedDecode (seq (fullPad P) (setupQ ntm.start)))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (initTape (encodeSD (b :: bs) cert))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (cert.map bitToSymbol ++ [Symbol.one]))
    (decodeFullPadSetup_run ntm b bs cert P) hacc
  exact loop_accept_imp_nAccepts_arbitrary D ntm (b :: bs) cert P 0 hn2 hD hiD hP
    (config_state_accept _ hk)

/-- **Verifier completeness (pad discharged).** If replaying `is` from `initConfig ntm (b::bs)`
    accepts (indices `< D`, `|is| ≤ P`), then `verifierP` halt-ACCEPTS on
    `initTape (encodeSD (b::bs) (encodeChoiceSeq is))` — the forward cert is just the choices
    (`fullPad` supplies the `[one]` sentinel). Composes `decodeFullPadSetup_run` (forward, via
    `seq_accept_compose`) with `nAccepts_imp_loop_accept`. -/
theorem verifierP_complete (D : Nat) (ntm : EffNTM n) (b : Bit) (bs : BitString) (is : List Nat)
    (P : Nat) (hn2 : 2 ≤ n)
    (hiD : ∀ i ∈ is, i < D) (hP : is.length ≤ P)
    (hacc_init : (ntm.runChoices (EffNTM.initConfig ntm (b :: bs)) is).state
      = MachineState.halted HaltState.accept) :
    ∃ K, (steps (verifierP ntm P D)
        ⟨MachineState.running (verifierP ntm P D).start,
          initTape (encodeSD (b :: bs) (encodeChoiceSeq is))⟩ K).state
      = MachineState.halted HaltState.accept := by
  obtain ⟨M, ta, hloop⟩ := nAccepts_imp_loop_accept D ntm (b :: bs) is P 0 [Symbol.one]
    hn2 hiD hP hacc_init
  have hchain := decodeFullPadSetup_run ntm b bs (encodeChoiceSeq is) P
  rw [show (encodeChoiceSeq is).map bitToSymbol ++ [Symbol.one] = encSym is ++ [Symbol.one] from by
    rw [encodeChoiceSeq_map_bitToSymbol]] at hchain
  exact seq_accept_compose (seq markedDecode (seq (fullPad P) (setupQ ntm.start)))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (initTape (encodeSD (b :: bs) (encodeChoiceSeq is)))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) P) 0 (encSym is ++ [Symbol.one]))
    hchain (congrArg Config.state hloop)

/-- `decodeAux` emits one index per `false`, so the decoded length is at most the bit length. -/
theorem decodeAux_length_le : ∀ (bits : BitString) (acc : Nat),
    (decodeAux bits acc).length ≤ bits.length
  | [], acc => by simp [decodeAux]
  | true :: rest, acc => by
      show (decodeAux rest (acc + 1)).length ≤ (true :: rest).length
      have := decodeAux_length_le rest (acc + 1)
      simp only [List.length_cons]; omega
  | false :: rest, acc => by
      show (acc :: decodeAux rest 0).length ≤ (false :: rest).length
      have := decodeAux_length_le rest 0
      simp only [List.length_cons]; omega

/-- **Decoded choice sequence is no longer than the certificate.** So padding by `|cert|`
    suffices (`|cert| ≥ |decodeChoiceSeq cert| = |is|`) — discharges the runtime pad's `P ≥ |is|`. -/
theorem decodeChoiceSeq_length_le (cert : BitString) :
    (decodeChoiceSeq cert).length ≤ cert.length :=
  decodeAux_length_le cert 0

-- ============================================================================
-- Runtime pad — RIGHT side: counter-driven pad loop (piece (1) of HANDOFF)
--
-- `padInsertLoop` pads the right side of the ntm tape by a *measured* amount read from
-- a unary tally (instead of the compile-time `padRightPairs P`). Mirror of the SMN
-- counter loops `innerCopy`/`slideMaster`: a `loop_with_exit` whose body consumes one
-- tally `one`, inserts one `code blank = [zero,one]` pad pair (two `padInsertStep`s) at
-- the flag, and walks left to the next tally `one`, exiting on the tally's `mark` delimiter.
-- ============================================================================

/-- The counter-pad loop body. Consume one tally `one` (→ blank), walk right to the flag
    `mark`, insert one `[zero,one]` pad pair (`padInsertStep zero` then `padInsertStep one`),
    step left, walk left to the next tally `one` (or the delimiter `mark`). -/
def padLoopBody :=
  seq (writeAndHalt Symbol.blank Direction.stay)
    (seq walkRightToMark
      (seq (padInsertStep Symbol.zero)
        (seq (padInsertStep Symbol.one)
          (seq moveLeftOnce walkLeftToNonblank))))

/-- The counter-pad loop: `loop_with_exit padLoopBody mark`. -/
def padInsertLoop := loop_with_exit padLoopBody Symbol.mark

/-- The pad-loop invariant. Head on the rightmost remaining tally `one`; `restL` = the cells
    left of it (more tally `one`s then the delimiter `mark` then `outerL`); `k` consumed tally
    cells (now blanks) sit between the head and the flag `mark`; `padCodesL k` pad pairs are
    already inserted between `codes` and the `blank::blank` separator. The cert region ends in
    a `[mark]` sentinel (so `padInsertStep`'s bubble-insert stops). -/
def padLoopInv (codes cert outerL : List Symbol) (J k : Nat) : Tape :=
  ⟨List.replicate J Symbol.one ++ Symbol.mark :: outerL, Symbol.one,
    List.replicate k Symbol.blank ++ Symbol.mark ::
      (codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩

/-- The pad-loop final tape: tally exhausted, head on the delimiter `mark`, `m` pad pairs
    inserted. The loop exits here (reads `mark`). -/
def padLoopFin (codes cert outerL : List Symbol) (m : Nat) : Tape :=
  ⟨outerL, Symbol.mark,
    List.replicate m Symbol.blank ++ Symbol.mark ::
      (codes ++ padCodesL m ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩

/-- **One pad-loop body iteration, generic in the final walk.** Steps A–E (consume, walk to
    flag, insert `[zero,one]`, step back) are shared; the caller supplies the final
    `walkLeftToNonblank` run `hF` (which differs for the inductive step vs. the exit). The
    `restL` argument abstracts the tally cells above the head. -/
theorem padLoopBody_drive (codes cert outerL restL : List Symbol) (k : Nat) (tF : Tape)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark)
    (hF : RunTo walkLeftToNonblank
        ⟨List.replicate k Symbol.blank ++ restL, Symbol.blank,
          Symbol.mark :: (codes ++ padCodesL (k + 1) ++
            Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩ tF) :
    RunTo padLoopBody
      ⟨restL, Symbol.one,
        List.replicate k Symbol.blank ++ Symbol.mark ::
          (codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩
      tF := by
  -- precondition lists for `padInsertStep`
  have hcrkb : ∀ s ∈ codes ++ padCodesL k, s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesb s h
    · exact padCodesL_ne_blank k s h
  have hcrkm : ∀ s ∈ codes ++ padCodesL k, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesm s h
    · exact padCodesL_ne_mark k s h
  have hcrk0b : ∀ s ∈ codes ++ padCodesL k ++ [Symbol.zero], s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcrkb s h
    · rw [List.mem_singleton] at h; rw [h]; decide
  have hcrk0m : ∀ s ∈ codes ++ padCodesL k ++ [Symbol.zero], s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcrkm s h
    · rw [List.mem_singleton] at h; rw [h]; decide
  have hblm : ∀ s ∈ List.replicate k Symbol.blank, s ≠ Symbol.mark := by
    intro s hs; rw [List.eq_of_mem_replicate hs]; decide
  -- `LB = replicate k blank ++ blank :: restL = blank :: (replicate k blank ++ restL)`
  have hLBeq : List.replicate k Symbol.blank ++ Symbol.blank :: restL
      = Symbol.blank :: (List.replicate k Symbol.blank ++ restL) := by
    have e1 : List.replicate k Symbol.blank ++ Symbol.blank :: restL
        = List.replicate (k + 1) Symbol.blank ++ restL := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have e2 : Symbol.blank :: (List.replicate k Symbol.blank ++ restL)
        = List.replicate (k + 1) Symbol.blank ++ restL := by
      rw [List.replicate_succ, List.cons_append]
    exact e1.trans e2.symm
  -- reshape: two inserts add one pad pair
  have hreshape : codes ++ padCodesL k ++
        Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])
      = codes ++ padCodesL (k + 1) ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]) := by
    have hstep : padCodesL k ++ [Symbol.zero, Symbol.one] = padCodesL (k + 1) :=
      (padCodesL_comm k).trans (padCodesL_succ k).symm
    rw [← hstep]; simp [List.append_assoc]
  -- step A: consume the tally `one` (→ blank)
  have hA : RunTo (writeAndHalt Symbol.blank Direction.stay)
      ⟨restL, Symbol.one,
        List.replicate k Symbol.blank ++ Symbol.mark ::
          (codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩
      ⟨restL, Symbol.blank,
        List.replicate k Symbol.blank ++ Symbol.mark ::
          (codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        ⟨restL, Symbol.one, List.replicate k Symbol.blank ++ Symbol.mark ::
          (codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩)
    rwa [show applyMove ((⟨restL, Symbol.one, List.replicate k Symbol.blank ++ Symbol.mark ::
          (codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩ : Tape).write
            Symbol.blank) Direction.stay
        = (⟨restL, Symbol.blank, List.replicate k Symbol.blank ++ Symbol.mark ::
          (codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩ : Tape)
        from by simp [Tape.write, applyMove]] at h
  -- step B: walk right to the flag `mark` over the consumed blanks
  have hB : RunTo walkRightToMark
      ⟨restL, Symbol.blank,
        List.replicate k Symbol.blank ++ Symbol.mark ::
          (codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩
      ⟨List.replicate k Symbol.blank ++ Symbol.blank :: restL, Symbol.mark,
        codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩ := by
    have h := walkRightToMark_run restL (List.replicate k Symbol.blank) Symbol.blank
      (codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))
      (by decide) hblm
    rwa [List.reverse_replicate] at h
  -- step C: insert `zero`
  have hC : RunTo (padInsertStep Symbol.zero)
      ⟨List.replicate k Symbol.blank ++ Symbol.blank :: restL, Symbol.mark,
        codes ++ padCodesL k ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩
      ⟨List.replicate k Symbol.blank ++ Symbol.blank :: restL, Symbol.mark,
        codes ++ padCodesL k ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩ :=
    padInsertStep_run Symbol.zero (List.replicate k Symbol.blank ++ Symbol.blank :: restL)
      (codes ++ padCodesL k) cert (by decide) hcrkb hcrkm hcertm
  -- step D: insert `one`
  have hD : RunTo (padInsertStep Symbol.one)
      ⟨List.replicate k Symbol.blank ++ Symbol.blank :: restL, Symbol.mark,
        codes ++ padCodesL k ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩
      ⟨List.replicate k Symbol.blank ++ Symbol.blank :: restL, Symbol.mark,
        codes ++ padCodesL k ++ Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩ := by
    have h := padInsertStep_run Symbol.one (List.replicate k Symbol.blank ++ Symbol.blank :: restL)
      (codes ++ padCodesL k ++ [Symbol.zero]) cert (by decide) hcrk0b hcrk0m hcertm
    rwa [show codes ++ padCodesL k ++ [Symbol.zero] ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])
          = codes ++ padCodesL k ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]) from by simp,
        show codes ++ padCodesL k ++ [Symbol.zero] ++ Symbol.one :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])
          = codes ++ padCodesL k ++ Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]) from by simp] at h
  -- step E: step left onto the consumed blank; reshape the right list
  have hE : RunTo moveLeftOnce
      ⟨List.replicate k Symbol.blank ++ Symbol.blank :: restL, Symbol.mark,
        codes ++ padCodesL k ++ Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩
      ⟨List.replicate k Symbol.blank ++ restL, Symbol.blank,
        Symbol.mark :: (codes ++ padCodesL (k + 1) ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩ := by
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨List.replicate k Symbol.blank ++ Symbol.blank :: restL, Symbol.mark,
        codes ++ padCodesL k ++ Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩)
    rwa [show (⟨List.replicate k Symbol.blank ++ Symbol.blank :: restL, Symbol.mark,
          codes ++ padCodesL k ++ Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩ : Tape).moveLeft
        = ⟨List.replicate k Symbol.blank ++ restL, Symbol.blank,
          Symbol.mark :: (codes ++ padCodesL (k + 1) ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]))⟩
        from by rw [hLBeq]; simp only [Tape.moveLeft]; rw [hreshape]] at h
  exact RunTo.seq hA (RunTo.seq hB (RunTo.seq hC (RunTo.seq hD (RunTo.seq hE hF))))

/-- The pad-loop invariant always has the head on a tally `one` (≠ the exit `mark`). -/
theorem padLoopInv_head_ne (codes cert outerL : List Symbol) (J k : Nat) :
    (padLoopInv codes cert outerL J k).head ≠ Symbol.mark := by
  show Symbol.one ≠ Symbol.mark; decide

/-- One pad-loop body iteration, **inductive step**: `J+1` tally `one`s remaining, `k` consumed
    → `J` remaining, `k+1` consumed (one more pad pair inserted). -/
theorem padLoopBody_step (codes cert outerL : List Symbol) (J k : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark) :
    RunTo padLoopBody (padLoopInv codes cert outerL (J + 1) k)
      (padLoopInv codes cert outerL J (k + 1)) := by
  have hF := walkLeftToNonblank_run
    (Symbol.mark :: (codes ++ padCodesL (k + 1) ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])))
    k Symbol.one (List.replicate J Symbol.one ++ Symbol.mark :: outerL) (by decide)
  rw [List.append_assoc] at hF
  exact padLoopBody_drive codes cert outerL (List.replicate (J + 1) Symbol.one ++ Symbol.mark :: outerL)
    k (padLoopInv codes cert outerL J (k + 1)) hcodesb hcodesm hcertm hF

/-- One pad-loop body iteration, **last (exit)**: the final tally `one` (`J = 0`) is consumed,
    head lands on the delimiter `mark` (the loop exits next). -/
theorem padLoopBody_last (codes cert outerL : List Symbol) (k : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark) :
    RunTo padLoopBody (padLoopInv codes cert outerL 0 k)
      (padLoopFin codes cert outerL (k + 1)) := by
  have hF := walkLeftToNonblank_run
    (Symbol.mark :: (codes ++ padCodesL (k + 1) ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])))
    k Symbol.mark outerL (by decide)
  rw [List.append_assoc] at hF
  exact padLoopBody_drive codes cert outerL (Symbol.mark :: outerL)
    k (padLoopFin codes cert outerL (k + 1)) hcodesb hcodesm hcertm hF

/-- The body, once started, never re-hits its start state reading `mark` (it starts with a
    `writeAndHalt blank`, so `seq_state_ne_start_after_one` applies). -/
theorem padLoopBody_noexit (t : Tape) (h_head : t.head ≠ Symbol.mark) (i : Nat) :
    ¬((steps padLoopBody ⟨MachineState.running padLoopBody.start, t⟩ i).state
        = MachineState.running padLoopBody.start ∧
      (steps padLoopBody ⟨MachineState.running padLoopBody.start, t⟩ i).tape.read = Symbol.mark) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact seq_state_ne_start_after_one (writeAndHalt Symbol.blank Direction.stay)
        (seq walkRightToMark (seq (padInsertStep Symbol.zero)
          (seq (padInsertStep Symbol.one) (seq moveLeftOnce walkLeftToNonblank)))) t
        (congrArg Config.state (step_writeAndHalt Symbol.blank Direction.stay t)) k hstate

/-- `padLoopBody_step` packaged for `loop_with_exit` (halt at `N+1`, running for `i ≤ N`,
    never re-hits start reading `mark`). -/
theorem padLoopBody_running_step (codes cert outerL : List Symbol) (J k : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark) :
    ∃ N, steps padLoopBody
        ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL (J + 1) k⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, padLoopInv codes cert outerL J (k + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps padLoopBody
        ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL (J + 1) k⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps padLoopBody
        ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL (J + 1) k⟩ i).state
        = MachineState.running padLoopBody.start ∧
      (steps padLoopBody
        ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL (J + 1) k⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := padLoopBody_step codes cert outerL J k hcodesb hcodesm hcertm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => padLoopBody_noexit _ (padLoopInv_head_ne codes cert outerL (J + 1) k) i⟩

/-- `padLoopBody_last` packaged for `loop_with_exit`. -/
theorem padLoopBody_running_last (codes cert outerL : List Symbol) (k : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark) :
    ∃ N, steps padLoopBody
        ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL 0 k⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, padLoopFin codes cert outerL (k + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps padLoopBody
        ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL 0 k⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps padLoopBody
        ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL 0 k⟩ i).state
        = MachineState.running padLoopBody.start ∧
      (steps padLoopBody
        ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL 0 k⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := padLoopBody_last codes cert outerL k hcodesb hcodesm hcertm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => padLoopBody_noexit _ (padLoopInv_head_ne codes cert outerL 0 k) i⟩

/-- **The counter-pad loop runs to completion.** From `padLoopInv J k` (so `J + 1` tally `one`s
    remaining, `k` pad pairs already inserted) the loop consumes all `J + 1` ones, inserting
    `J + 1` more pad pairs, and exits on the delimiter `mark` — reaching `padLoopFin (k + J + 1)`.
    By induction on `J` (one body iteration per tally `one`). Mirror of SMN `slideMaster_run`. -/
theorem padInsertLoop_run (codes cert outerL : List Symbol) (J k : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark) :
    RunTo padInsertLoop (padLoopInv codes cert outerL J k)
      (padLoopFin codes cert outerL (k + J + 1)) := by
  show RunTo (loop_with_exit padLoopBody Symbol.mark) (padLoopInv codes cert outerL J k)
    (padLoopFin codes cert outerL (k + J + 1))
  induction J generalizing k with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padLoopBody_running_last codes cert outerL k hcodesb hcodesm hcertm
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit padLoopBody Symbol.mark)
            ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL 0 k⟩ ((N' + 1) + 1)
          = ⟨MachineState.halted HaltState.accept, padLoopFin codes cert outerL (k + 1)⟩
        rw [steps_add, loop_with_exit_runs_body_then_loops padLoopBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit padLoopBody Symbol.mark _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit padLoopBody Symbol.mark)
            ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL 0 k⟩ i).state
            = MachineState.running q
        exact loop_with_exit_running_single padLoopBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | succ J ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padLoopBody_running_step codes cert outerL J k hcodesb hcodesm hcertm
      obtain ⟨M, hMhalt, hMrun⟩ := ih (k + 1)
      have h_iter : steps (loop_with_exit padLoopBody Symbol.mark)
          ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL (J + 1) k⟩ (N' + 1)
          = ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL J (k + 1)⟩ := by
        rw [loop_with_exit_runs_body_then_loops padLoopBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + M, ?_, ?_⟩
      · show steps (loop_with_exit padLoopBody Symbol.mark)
            ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL (J + 1) k⟩ ((N' + 1) + M)
          = ⟨MachineState.halted HaltState.accept, padLoopFin codes cert outerL (k + (J + 1) + 1)⟩
        rw [show k + (J + 1) + 1 = (k + 1) + J + 1 from by omega, steps_add, h_iter]
        exact hMhalt
      · intro i hi
        show ∃ q, (steps (loop_with_exit padLoopBody Symbol.mark)
            ⟨MachineState.running padLoopBody.start, padLoopInv codes cert outerL (J + 1) k⟩ i).state
            = MachineState.running q
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · exact loop_with_exit_running_single padLoopBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          rw [steps_add, h_iter]; exact hMrun i' (by omega)

-- ============================================================================
-- measureCert — count the cert region into a unary tally, PRESERVING cert
--
-- Scan-relocate: use the cert-end `[mark]` sentinel as a moving cursor; relocate each cert
-- cell past it via `swapMarkLeft` (preserves the cell — no value carried in control), emitting
-- one tally `one` per cell (appended at the implicit-blank boundary via `walkRightToBlank_run_gen`).
-- Scanning right-to-left and prepending yields cert in ORIGINAL order right of the mark + `1^M`.
-- Mirror of the SMN counter loops / `padInsertLoop`.
-- ============================================================================

/-- One scan iteration: step onto the cursor mark, relocate the current cert cell past it
    (`swapMarkLeft`), append a tally `one` (walk to the implicit blank, write, walk back),
    step left to the next cert cell (or the separator `blank` → exit). -/
def measScanBody :=
  seq moveRightOnce
    (seq swapMarkLeft
      (seq walkRightToBlank
        (seq (writeAndHalt Symbol.one Direction.stay)
          (seq walkLeftToMark moveLeftOnce))))

/-- The scan loop: `loop_with_exit measScanBody blank` (the separator `blank` exits). -/
def measScanLoop := loop_with_exit measScanBody Symbol.blank

/-- Scan invariant: head on the current cert cell `cur` (`left'` = unscanned cert cells left of
    it, then `outerL` = separator+codes), the cursor `mark` to its right, `scanned` cert cells +
    `k` tally `one`s to the mark's right. -/
def measScanInv (outerL left' scanned : List Symbol) (cur : Symbol) (k : Nat) : Tape :=
  ⟨left' ++ outerL, cur, Symbol.mark :: (scanned ++ List.replicate k Symbol.one)⟩

/-- Scan final tape: cert fully relocated (in order) right of the mark, `m`-tally built, head on
    the separator `blank` (the loop exits here). -/
def measScanFin (outerTail scannedFull : List Symbol) (m : Nat) : Tape :=
  ⟨outerTail, Symbol.blank, Symbol.mark :: (scannedFull ++ List.replicate m Symbol.one)⟩

/-- One scan iteration, generic in the final step-left (`h6`): steps 1–5 (onto cursor, relocate,
    append tally tick) are shared; the caller supplies the `moveLeft`. -/
theorem measScanBody_drive (outerL left' scanned : List Symbol) (cur : Symbol) (k : Nat) (tF : Tape)
    (hcur_b : cur ≠ Symbol.blank) (hcur_m : cur ≠ Symbol.mark)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark)
    (h6 : RunTo moveLeftOnce
        ⟨left' ++ outerL, Symbol.mark, cur :: (scanned ++ List.replicate (k + 1) Symbol.one)⟩ tF) :
    RunTo measScanBody (measScanInv outerL left' scanned cur k) tF := by
  have hrb : ∀ s ∈ cur :: (scanned ++ List.replicate k Symbol.one), s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hcur_b
    · rcases List.mem_append.1 h with h' | h'
      · exact hsc_b s h'
      · rw [List.eq_of_mem_replicate h']; decide
  have hrm : ∀ s ∈ cur :: (scanned ++ List.replicate k Symbol.one), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hcur_m
    · rcases List.mem_append.1 h with h' | h'
      · exact hsc_m s h'
      · rw [List.eq_of_mem_replicate h']; decide
  -- step 1: onto the cursor mark
  have h1 : RunTo moveRightOnce
      (measScanInv outerL left' scanned cur k)
      ⟨cur :: (left' ++ outerL), Symbol.mark, scanned ++ List.replicate k Symbol.one⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce (measScanInv outerL left' scanned cur k))
    rwa [show (measScanInv outerL left' scanned cur k).moveRight
        = ⟨cur :: (left' ++ outerL), Symbol.mark, scanned ++ List.replicate k Symbol.one⟩
        from by simp [measScanInv, Tape.moveRight]] at h
  -- step 2: relocate `cur` past the cursor
  have h2 := swapMarkLeft_run (left' ++ outerL) (scanned ++ List.replicate k Symbol.one) cur
  -- step 3: walk to the implicit blank past `cur :: scanned :: tally` (reshape to `mark ::` form)
  have h3 : RunTo walkRightToBlank
      ⟨left' ++ outerL, Symbol.mark, cur :: (scanned ++ List.replicate k Symbol.one)⟩
      ⟨(cur :: (scanned ++ List.replicate k Symbol.one)).reverse ++ Symbol.mark :: (left' ++ outerL),
        Symbol.blank, []⟩ := by
    have h := walkRightToBlank_run_gen (left' ++ outerL)
      (cur :: (scanned ++ List.replicate k Symbol.one)) Symbol.mark (by decide) hrb
    rwa [List.append_assoc] at h
  -- step 4: write the tally `one`
  have h4 : RunTo (writeAndHalt Symbol.one Direction.stay)
      ⟨(cur :: (scanned ++ List.replicate k Symbol.one)).reverse ++ Symbol.mark :: (left' ++ outerL),
        Symbol.blank, []⟩
      ⟨(cur :: (scanned ++ List.replicate k Symbol.one)).reverse ++ Symbol.mark :: (left' ++ outerL),
        Symbol.one, []⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        ⟨(cur :: (scanned ++ List.replicate k Symbol.one)).reverse ++ Symbol.mark :: (left' ++ outerL),
          Symbol.blank, []⟩)
    rwa [show applyMove ((⟨(cur :: (scanned ++ List.replicate k Symbol.one)).reverse ++ Symbol.mark
            :: (left' ++ outerL), Symbol.blank, []⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨(cur :: (scanned ++ List.replicate k Symbol.one)).reverse ++ Symbol.mark :: (left' ++ outerL),
            Symbol.one, []⟩ from by simp [Tape.write, applyMove]] at h
  -- step 5: walk back to the cursor mark; the tally is now `k+1`
  have h5 : RunTo walkLeftToMark
      ⟨(cur :: (scanned ++ List.replicate k Symbol.one)).reverse ++ Symbol.mark :: (left' ++ outerL),
        Symbol.one, []⟩
      ⟨left' ++ outerL, Symbol.mark, cur :: (scanned ++ List.replicate (k + 1) Symbol.one)⟩ := by
    have hpm : ∀ s ∈ (cur :: (scanned ++ List.replicate k Symbol.one)).reverse, s ≠ Symbol.mark :=
      fun s hs => hrm s (List.mem_reverse.1 hs)
    have h := walkLeftToMark_run (cur :: (scanned ++ List.replicate k Symbol.one)).reverse []
      Symbol.one (left' ++ outerL) (by decide) hpm
    rwa [show (cur :: (scanned ++ List.replicate k Symbol.one)).reverse.reverse ++ Symbol.one :: []
        = cur :: (scanned ++ List.replicate (k + 1) Symbol.one) from by
      rw [List.reverse_reverse, List.cons_append, List.append_assoc, ← List.replicate_succ']] at h
  exact RunTo.seq h1 (RunTo.seq h2 (RunTo.seq h3 (RunTo.seq h4 (RunTo.seq h5 h6))))

/-- Scan step (more cert to the left): relocate `cur`, head moves to `nextCur`. -/
theorem measScanBody_step (outerL left'' scanned : List Symbol) (cur nextCur : Symbol) (k : Nat)
    (hcur_b : cur ≠ Symbol.blank) (hcur_m : cur ≠ Symbol.mark)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    RunTo measScanBody (measScanInv outerL (nextCur :: left'') scanned cur k)
      (measScanInv outerL left'' (cur :: scanned) nextCur (k + 1)) := by
  apply measScanBody_drive outerL (nextCur :: left'') scanned cur k _ hcur_b hcur_m hsc_b hsc_m
  have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
    ⟨(nextCur :: left'') ++ outerL, Symbol.mark, cur :: (scanned ++ List.replicate (k + 1) Symbol.one)⟩)
  rwa [show (⟨(nextCur :: left'') ++ outerL, Symbol.mark,
        cur :: (scanned ++ List.replicate (k + 1) Symbol.one)⟩ : Tape).moveLeft
      = measScanInv outerL left'' (cur :: scanned) nextCur (k + 1)
      from by simp [measScanInv, Tape.moveLeft]] at h

/-- Scan last (no more cert to the left): relocate the final `cur`, head lands on the separator
    `blank` (the loop exits). -/
theorem measScanBody_last (outerTail scanned : List Symbol) (cur : Symbol) (k : Nat)
    (hcur_b : cur ≠ Symbol.blank) (hcur_m : cur ≠ Symbol.mark)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    RunTo measScanBody (measScanInv (Symbol.blank :: outerTail) [] scanned cur k)
      (measScanFin outerTail (cur :: scanned) (k + 1)) := by
  apply measScanBody_drive (Symbol.blank :: outerTail) [] scanned cur k _ hcur_b hcur_m hsc_b hsc_m
  have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
    ⟨[] ++ (Symbol.blank :: outerTail), Symbol.mark,
      cur :: (scanned ++ List.replicate (k + 1) Symbol.one)⟩)
  rwa [show (⟨[] ++ (Symbol.blank :: outerTail), Symbol.mark,
        cur :: (scanned ++ List.replicate (k + 1) Symbol.one)⟩ : Tape).moveLeft
      = measScanFin outerTail (cur :: scanned) (k + 1)
      from by simp [measScanFin, Tape.moveLeft]] at h

/-- The scan body, once started, never re-hits its start reading `blank` (it starts with
    `moveRightOnce`, so `seq_state_ne_start_after_one` applies). -/
theorem measScanBody_noexit (t : Tape) (h_head : t.head ≠ Symbol.blank) (i : Nat) :
    ¬((steps measScanBody ⟨MachineState.running measScanBody.start, t⟩ i).state
        = MachineState.running measScanBody.start ∧
      (steps measScanBody ⟨MachineState.running measScanBody.start, t⟩ i).tape.read = Symbol.blank) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact seq_state_ne_start_after_one moveRightOnce
        (seq swapMarkLeft (seq walkRightToBlank
          (seq (writeAndHalt Symbol.one Direction.stay) (seq walkLeftToMark moveLeftOnce)))) t
        (congrArg Config.state (step_moveRightOnce t)) k hstate

/-- `measScanBody_step` packaged for `loop_with_exit`. -/
theorem measScanBody_running_step (outerL left'' scanned : List Symbol) (cur nextCur : Symbol) (k : Nat)
    (hcur_b : cur ≠ Symbol.blank) (hcur_m : cur ≠ Symbol.mark)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    ∃ N, steps measScanBody
        ⟨MachineState.running measScanBody.start, measScanInv outerL (nextCur :: left'') scanned cur k⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, measScanInv outerL left'' (cur :: scanned) nextCur (k + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps measScanBody
        ⟨MachineState.running measScanBody.start, measScanInv outerL (nextCur :: left'') scanned cur k⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps measScanBody
        ⟨MachineState.running measScanBody.start, measScanInv outerL (nextCur :: left'') scanned cur k⟩ i).state
        = MachineState.running measScanBody.start ∧
      (steps measScanBody
        ⟨MachineState.running measScanBody.start, measScanInv outerL (nextCur :: left'') scanned cur k⟩ i).tape.read
        = Symbol.blank)) := by
  obtain ⟨M, hM, hrunM⟩ := measScanBody_step outerL left'' scanned cur nextCur k hcur_b hcur_m hsc_b hsc_m
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => measScanBody_noexit _ hcur_b i⟩

/-- `measScanBody_last` packaged for `loop_with_exit`. -/
theorem measScanBody_running_last (outerTail scanned : List Symbol) (cur : Symbol) (k : Nat)
    (hcur_b : cur ≠ Symbol.blank) (hcur_m : cur ≠ Symbol.mark)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    ∃ N, steps measScanBody
        ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) [] scanned cur k⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, measScanFin outerTail (cur :: scanned) (k + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps measScanBody
        ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) [] scanned cur k⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps measScanBody
        ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) [] scanned cur k⟩ i).state
        = MachineState.running measScanBody.start ∧
      (steps measScanBody
        ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) [] scanned cur k⟩ i).tape.read
        = Symbol.blank)) := by
  obtain ⟨M, hM, hrunM⟩ := measScanBody_last outerTail scanned cur k hcur_b hcur_m hsc_b hsc_m
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => measScanBody_noexit _ hcur_b i⟩

/-- **The scan loop runs to completion.** From `measScanInv (blank::outerTail) u scanned cur k`
    (head on `cur`, `u` = unscanned cert cells to the left, `k` tally ones so far) the loop scans
    `cur` and all of `u` — relocating them (in original order) right of the mark and building the
    tally `1^(k+|u|+1)` — exiting on the separator `blank`. Induction on `u`. -/
theorem measScanLoop_run (outerTail : List Symbol) :
    ∀ (u scanned : List Symbol) (cur : Symbol) (k : Nat),
      cur ≠ Symbol.blank → cur ≠ Symbol.mark →
      (∀ s ∈ u, s ≠ Symbol.blank) → (∀ s ∈ u, s ≠ Symbol.mark) →
      (∀ s ∈ scanned, s ≠ Symbol.blank) → (∀ s ∈ scanned, s ≠ Symbol.mark) →
      RunTo measScanLoop (measScanInv (Symbol.blank :: outerTail) u scanned cur k)
        (measScanFin outerTail ((cur :: u).reverse ++ scanned) (k + u.length + 1)) := by
  intro u
  induction u with
  | nil =>
      intro scanned cur k hcb hcm _ _ hsb hsm
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := measScanBody_running_last outerTail scanned cur k hcb hcm hsb hsm
      show RunTo (loop_with_exit measScanBody Symbol.blank) _ _
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit measScanBody Symbol.blank)
            ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) [] scanned cur k⟩ ((N' + 1) + 1)
          = ⟨MachineState.halted HaltState.accept,
              measScanFin outerTail (cur :: scanned) (k + 1)⟩
        rw [steps_add, loop_with_exit_runs_body_then_loops measScanBody Symbol.blank _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit measScanBody Symbol.blank _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit measScanBody Symbol.blank)
            ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) [] scanned cur k⟩ i).state
            = MachineState.running q
        exact loop_with_exit_running_single measScanBody Symbol.blank _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | cons nc u' ih =>
      intro scanned cur k hcb hcm hub hum hsb hsm
      have hncb : nc ≠ Symbol.blank := hub nc (List.mem_cons_self ..)
      have hncm : nc ≠ Symbol.mark := hum nc (List.mem_cons_self ..)
      have hu'b : ∀ s ∈ u', s ≠ Symbol.blank := fun s hs => hub s (List.mem_cons_of_mem _ hs)
      have hu'm : ∀ s ∈ u', s ≠ Symbol.mark := fun s hs => hum s (List.mem_cons_of_mem _ hs)
      have hsb' : ∀ s ∈ cur :: scanned, s ≠ Symbol.blank := by
        intro s hs; rcases List.mem_cons.1 hs with h | h
        · rw [h]; exact hcb
        · exact hsb s h
      have hsm' : ∀ s ∈ cur :: scanned, s ≠ Symbol.mark := by
        intro s hs; rcases List.mem_cons.1 hs with h | h
        · rw [h]; exact hcm
        · exact hsm s h
      obtain ⟨N', hcfg, hrun, hnoexit⟩ :=
        measScanBody_running_step (Symbol.blank :: outerTail) u' scanned cur nc k hcb hcm hsb hsm
      obtain ⟨Mt, hMhalt, hMrun⟩ := ih (cur :: scanned) nc (k + 1) hncb hncm hu'b hu'm hsb' hsm'
      show RunTo (loop_with_exit measScanBody Symbol.blank) _ _
      have h_iter : steps (loop_with_exit measScanBody Symbol.blank)
          ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) (nc :: u') scanned cur k⟩ (N' + 1)
          = ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) u' (cur :: scanned) nc (k + 1)⟩ := by
        rw [loop_with_exit_runs_body_then_loops measScanBody Symbol.blank _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + Mt, ?_, ?_⟩
      · show steps (loop_with_exit measScanBody Symbol.blank)
            ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) (nc :: u') scanned cur k⟩ ((N' + 1) + Mt)
          = ⟨MachineState.halted HaltState.accept,
              measScanFin outerTail ((cur :: nc :: u').reverse ++ scanned) (k + (nc :: u').length + 1)⟩
        rw [show ((cur :: nc :: u').reverse ++ scanned) = (nc :: u').reverse ++ (cur :: scanned) from by
              simp [List.reverse_cons],
            show (k + (nc :: u').length + 1) = (k + 1) + u'.length + 1 from by
              simp [List.length_cons]; omega]
        rw [steps_add, h_iter]; exact hMhalt
      · intro i hi
        show ∃ q, (steps (loop_with_exit measScanBody Symbol.blank)
            ⟨MachineState.running measScanBody.start, measScanInv (Symbol.blank :: outerTail) (nc :: u') scanned cur k⟩ i).state
            = MachineState.running q
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · exact loop_with_exit_running_single measScanBody Symbol.blank _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          rw [steps_add, h_iter]; exact hMrun i' (by omega)

/-- **`measureCert`** = preamble · scan loop. Preamble: place the cert-end `[mark]` sentinel,
    then navigate the head from the flag to the last cert cell (`moveRight · walkRightToMark ·
    moveLeft`); then `measScanLoop` counts. From the marked-decode layout
    `⟨[], flag, codes ++ blank::blank::cert⟩` it produces `⟨blank :: (codes.reverse ++ [mark]),
    blank, mark :: (cert ++ 1^|cert|)⟩` — the cert preserved (right of a mark), tally `1^|cert|`
    to its right, head on the separator blank. -/
def measureCert :=
  seq placeSentinel (seq moveRightOnce (seq walkRightToMark (seq moveLeftOnce measScanLoop)))

theorem measureCert_run (c0 : Symbol) (cs cert : List Symbol) (hcert : cert ≠ [])
    (hc0b : c0 ≠ Symbol.blank) (hc0m : c0 ≠ Symbol.mark)
    (hcsb : ∀ s ∈ cs, s ≠ Symbol.blank) (hcsm : ∀ s ∈ cs, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark) :
    RunTo measureCert ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), Symbol.blank,
        Symbol.mark :: (cert ++ List.replicate cert.length Symbol.one)⟩ := by
  obtain ⟨cur, u, hcr⟩ : ∃ cur u, cert.reverse = cur :: u := by
    cases hrev : cert.reverse with
    | nil => simp at hrev; exact absurd hrev hcert
    | cons a l => exact ⟨a, l, rfl⟩
  have hcodesb : ∀ s ∈ c0 :: cs, s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hc0b
    · exact hcsb s h
  have hcodesm : ∀ s ∈ c0 :: cs, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hc0m
    · exact hcsm s h
  have hpre : ∀ s ∈ cs ++ Symbol.blank :: Symbol.blank :: cert, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcsm s h
    · rcases List.mem_cons.1 h with h' | h'
      · rw [h']; decide
      · rcases List.mem_cons.1 h' with h'' | h''
        · rw [h'']; decide
        · exact hcertm s h''
  have hcur_mem : cur ∈ cert := by rw [← List.mem_reverse, hcr]; exact List.mem_cons_self ..
  have hcur_b : cur ≠ Symbol.blank := hcertb cur hcur_mem
  have hcur_m : cur ≠ Symbol.mark := hcertm cur hcur_mem
  have hu_b : ∀ s ∈ u, s ≠ Symbol.blank :=
    fun s hs => hcertb s (by rw [← List.mem_reverse, hcr]; exact List.mem_cons_of_mem _ hs)
  have hu_m : ∀ s ∈ u, s ≠ Symbol.mark :=
    fun s hs => hcertm s (by rw [← List.mem_reverse, hcr]; exact List.mem_cons_of_mem _ hs)
  -- s1: place the sentinel
  have s1 := placeSentinel_run [] (c0 :: cs) cert hcodesb hcodesm hcertb hcertm
  -- s2: move right off the flag
  have s2 : RunTo moveRightOnce
      ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩
      ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩)
    rwa [show (⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩ : Tape).moveRight
        = ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩
        from by simp [Tape.moveRight, List.cons_append]] at h
  -- reshape of the walk-right output left list
  have hleft0 : (cs ++ Symbol.blank :: Symbol.blank :: cert).reverse ++ c0 :: [Symbol.mark]
      = cert.reverse ++ Symbol.blank :: Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]) := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  -- s3: walk right to the cert-end mark
  have s3 : RunTo walkRightToMark
      ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark])⟩
      ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]),
        Symbol.mark, []⟩ := by
    have h := walkRightToMark_run [Symbol.mark] (cs ++ Symbol.blank :: Symbol.blank :: cert) c0 [] hc0m hpre
    rw [show (cs ++ Symbol.blank :: Symbol.blank :: cert) ++ Symbol.mark :: []
          = cs ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.mark]) from by
        simp [List.append_assoc]] at h
    rwa [hleft0] at h
  -- s4: move left onto the last cert cell
  have s4 : RunTo moveLeftOnce
      ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]),
        Symbol.mark, []⟩
      ⟨u ++ Symbol.blank :: Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), cur, [Symbol.mark]⟩ := by
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), Symbol.mark, []⟩)
    rwa [show (⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]),
          Symbol.mark, []⟩ : Tape).moveLeft
        = ⟨u ++ Symbol.blank :: Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), cur, [Symbol.mark]⟩
        from by rw [hcr]; simp [Tape.moveLeft]] at h
  -- s5: the scan loop
  have hfin1 : (cur :: u).reverse ++ [] = cert := by
    rw [List.append_nil, ← hcr, List.reverse_reverse]
  have hfin2 : 0 + u.length + 1 = cert.length := by
    have hce : cert = (cur :: u).reverse := by rw [← hcr, List.reverse_reverse]
    rw [hce, List.length_reverse, List.length_cons]; omega
  have s5 := measScanLoop_run (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark])) u [] cur 0
    hcur_b hcur_m hu_b hu_m (by simp) (by simp)
  rw [hfin1, hfin2] at s5
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 s5)))

-- ============================================================================
-- Route B: in-place cert length-count (value-in-control via dispatch_by_bit)
--
-- Counts |cert| into a tally `1^M` appended after cert, leaving cert IN PLACE (no relocation,
-- no extra cursor mark in the output). Per cert cell: mark it, append a tally tick, walk back,
-- RESTORE it. The restore value is a CONSTANT in each dispatch branch (no state carried), so the
-- body is `dispatch_by_bit (tallyBranch zero) (tallyBranch one)`. Output is the clean marked
-- layout + tally, directly paddable (no cert-mark, unlike `measScanLoop`).
-- ============================================================================

/-- One value-branch of the tally body (`v` = the cell's value, restored after the tick).
    Mark the cell, walk right to the implicit blank, append a tally `one`, walk back to the mark,
    restore `v`, step left. -/
def tallyBranch (v : Symbol) :=
  seq (writeAndHalt Symbol.mark Direction.stay)
    (seq walkRightToBlank
      (seq (writeAndHalt Symbol.one Direction.stay)
        (seq walkLeftToMark
          (seq (writeAndHalt v Direction.stay) moveLeftOnce))))

/-- The tally body: dispatch on the cert cell (zero/one), restore that constant. -/
def tallyBody := dispatch_by_bit (tallyBranch Symbol.zero) (tallyBranch Symbol.one)

/-- The in-place tally loop (exits on the separator `blank`). -/
def tallyLoop := loop_with_exit tallyBody Symbol.blank

/-- Tally invariant: head on the current cert cell `cur`; `left'` = unscanned cert + separator +
    codes + flag (nearest first); `scanned` = already-counted cert cells, IN PLACE to the right;
    `k` tally `one`s after them. -/
def tallyInv (left' scanned : List Symbol) (cur : Symbol) (k : Nat) : Tape :=
  ⟨left', cur, scanned ++ List.replicate k Symbol.one⟩

/-- Tally final tape: cert fully counted (in place), tally `1^m` after it, head on the separator
    `blank`. -/
def tallyFin (left' scannedFull : List Symbol) (m : Nat) : Tape :=
  ⟨left', Symbol.blank, scannedFull ++ List.replicate m Symbol.one⟩

/-- One tally branch iteration, generic in the final step-left. -/
theorem tallyBranch_drive (v : Symbol) (left' scanned : List Symbol) (k : Nat) (tF : Tape)
    (hv_b : v ≠ Symbol.blank) (hv_m : v ≠ Symbol.mark)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark)
    (h6 : RunTo moveLeftOnce ⟨left', v, scanned ++ List.replicate (k + 1) Symbol.one⟩ tF) :
    RunTo (tallyBranch v) ⟨left', v, scanned ++ List.replicate k Symbol.one⟩ tF := by
  have hrb : ∀ s ∈ scanned ++ List.replicate k Symbol.one, s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hsc_b s h
    · rw [List.eq_of_mem_replicate h]; decide
  have hrm : ∀ s ∈ scanned ++ List.replicate k Symbol.one, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hsc_m s h
    · rw [List.eq_of_mem_replicate h]; decide
  -- step 1: mark the cell
  have h1 : RunTo (writeAndHalt Symbol.mark Direction.stay)
      ⟨left', v, scanned ++ List.replicate k Symbol.one⟩
      ⟨left', Symbol.mark, scanned ++ List.replicate k Symbol.one⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay ⟨left', v, scanned ++ List.replicate k Symbol.one⟩)
    rwa [show applyMove ((⟨left', v, scanned ++ List.replicate k Symbol.one⟩ : Tape).write Symbol.mark) Direction.stay
        = ⟨left', Symbol.mark, scanned ++ List.replicate k Symbol.one⟩ from by simp [Tape.write, applyMove]] at h
  -- step 2: walk to the implicit blank past the scanned cells + tally
  have h2 : RunTo walkRightToBlank
      ⟨left', Symbol.mark, scanned ++ List.replicate k Symbol.one⟩
      ⟨(scanned ++ List.replicate k Symbol.one).reverse ++ Symbol.mark :: left', Symbol.blank, []⟩ := by
    have h := walkRightToBlank_run_gen left' (scanned ++ List.replicate k Symbol.one) Symbol.mark (by decide) hrb
    rwa [List.append_assoc] at h
  -- step 3: write the tally `one`
  have h3 : RunTo (writeAndHalt Symbol.one Direction.stay)
      ⟨(scanned ++ List.replicate k Symbol.one).reverse ++ Symbol.mark :: left', Symbol.blank, []⟩
      ⟨(scanned ++ List.replicate k Symbol.one).reverse ++ Symbol.mark :: left', Symbol.one, []⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        ⟨(scanned ++ List.replicate k Symbol.one).reverse ++ Symbol.mark :: left', Symbol.blank, []⟩)
    rwa [show applyMove ((⟨(scanned ++ List.replicate k Symbol.one).reverse ++ Symbol.mark :: left',
            Symbol.blank, []⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨(scanned ++ List.replicate k Symbol.one).reverse ++ Symbol.mark :: left', Symbol.one, []⟩
        from by simp [Tape.write, applyMove]] at h
  -- step 4: walk back to the mark; tally is now `k+1`
  have h4 : RunTo walkLeftToMark
      ⟨(scanned ++ List.replicate k Symbol.one).reverse ++ Symbol.mark :: left', Symbol.one, []⟩
      ⟨left', Symbol.mark, scanned ++ List.replicate (k + 1) Symbol.one⟩ := by
    have hpm : ∀ s ∈ (scanned ++ List.replicate k Symbol.one).reverse, s ≠ Symbol.mark :=
      fun s hs => hrm s (List.mem_reverse.1 hs)
    have h := walkLeftToMark_run (scanned ++ List.replicate k Symbol.one).reverse []
      Symbol.one left' (by decide) hpm
    rwa [show (scanned ++ List.replicate k Symbol.one).reverse.reverse ++ Symbol.one :: []
        = scanned ++ List.replicate (k + 1) Symbol.one from by
      rw [List.reverse_reverse, List.append_assoc, ← List.replicate_succ']] at h
  -- step 5: restore the cell to `v`
  have h5 : RunTo (writeAndHalt v Direction.stay)
      ⟨left', Symbol.mark, scanned ++ List.replicate (k + 1) Symbol.one⟩
      ⟨left', v, scanned ++ List.replicate (k + 1) Symbol.one⟩ := by
    have h := RunTo.ofStep (writeAndHalt v Direction.stay)
      (step_writeAndHalt v Direction.stay ⟨left', Symbol.mark, scanned ++ List.replicate (k + 1) Symbol.one⟩)
    rwa [show applyMove ((⟨left', Symbol.mark, scanned ++ List.replicate (k + 1) Symbol.one⟩ : Tape).write v) Direction.stay
        = ⟨left', v, scanned ++ List.replicate (k + 1) Symbol.one⟩ from by simp [Tape.write, applyMove]] at h
  exact RunTo.seq h1 (RunTo.seq h2 (RunTo.seq h3 (RunTo.seq h4 (RunTo.seq h5 h6))))

/-- Tally step (more cert to the left): count `cur`, head moves to `nextCur`. -/
theorem tallyBody_step (left'' scanned : List Symbol) (cur nextCur : Symbol) (k : Nat)
    (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    RunTo tallyBody (tallyInv (nextCur :: left'') scanned cur k)
      (tallyInv left'' (cur :: scanned) nextCur (k + 1)) := by
  have hml : ∀ (v : Symbol), RunTo moveLeftOnce
      ⟨nextCur :: left'', v, scanned ++ List.replicate (k + 1) Symbol.one⟩
      (tallyInv left'' (v :: scanned) nextCur (k + 1)) := by
    intro v
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨nextCur :: left'', v, scanned ++ List.replicate (k + 1) Symbol.one⟩)
    rwa [show (⟨nextCur :: left'', v, scanned ++ List.replicate (k + 1) Symbol.one⟩ : Tape).moveLeft
        = tallyInv left'' (v :: scanned) nextCur (k + 1) from by simp [tallyInv, Tape.moveLeft]] at h
  rcases hcur_bit with h | h
  · subst h
    exact dispatch_zero_run _ _ _ _ rfl
      (tallyBranch_drive Symbol.zero (nextCur :: left'') scanned k _ (by decide) (by decide) hsc_b hsc_m (hml _))
  · subst h
    exact dispatch_one_run _ _ _ _ rfl
      (tallyBranch_drive Symbol.one (nextCur :: left'') scanned k _ (by decide) (by decide) hsc_b hsc_m (hml _))

/-- Tally last (no more cert to the left): count the final `cur`, head lands on the separator
    `blank` (the loop exits). -/
theorem tallyBody_last (rest scanned : List Symbol) (cur : Symbol) (k : Nat)
    (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    RunTo tallyBody (tallyInv (Symbol.blank :: rest) scanned cur k)
      (tallyFin rest (cur :: scanned) (k + 1)) := by
  have hml : ∀ (v : Symbol), RunTo moveLeftOnce
      ⟨Symbol.blank :: rest, v, scanned ++ List.replicate (k + 1) Symbol.one⟩
      (tallyFin rest (v :: scanned) (k + 1)) := by
    intro v
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨Symbol.blank :: rest, v, scanned ++ List.replicate (k + 1) Symbol.one⟩)
    rwa [show (⟨Symbol.blank :: rest, v, scanned ++ List.replicate (k + 1) Symbol.one⟩ : Tape).moveLeft
        = tallyFin rest (v :: scanned) (k + 1) from by simp [tallyFin, Tape.moveLeft]] at h
  rcases hcur_bit with h | h
  · subst h
    exact dispatch_zero_run _ _ _ _ rfl
      (tallyBranch_drive Symbol.zero (Symbol.blank :: rest) scanned k _ (by decide) (by decide) hsc_b hsc_m (hml _))
  · subst h
    exact dispatch_one_run _ _ _ _ rfl
      (tallyBranch_drive Symbol.one (Symbol.blank :: rest) scanned k _ (by decide) (by decide) hsc_b hsc_m (hml _))

/-- The body never re-hits its start reading `blank` (`dispatch_by_bit` no-revisit). -/
theorem tallyBody_noexit (t : Tape) (h_head : t.head ≠ Symbol.blank) (i : Nat) :
    ¬((steps tallyBody ⟨MachineState.running tallyBody.start, t⟩ i).state
        = MachineState.running tallyBody.start ∧
      (steps tallyBody ⟨MachineState.running tallyBody.start, t⟩ i).tape.read = Symbol.blank) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact dispatch_by_bit_no_revisit (tallyBranch Symbol.zero) (tallyBranch Symbol.one) t
        (by omega) (k + 1) (by omega) hstate

/-- `tallyBody_step` packaged for `loop_with_exit`. -/
theorem tallyBody_running_step (left'' scanned : List Symbol) (cur nextCur : Symbol) (k : Nat)
    (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    ∃ N, steps tallyBody
        ⟨MachineState.running tallyBody.start, tallyInv (nextCur :: left'') scanned cur k⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, tallyInv left'' (cur :: scanned) nextCur (k + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps tallyBody
        ⟨MachineState.running tallyBody.start, tallyInv (nextCur :: left'') scanned cur k⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps tallyBody
        ⟨MachineState.running tallyBody.start, tallyInv (nextCur :: left'') scanned cur k⟩ i).state
        = MachineState.running tallyBody.start ∧
      (steps tallyBody
        ⟨MachineState.running tallyBody.start, tallyInv (nextCur :: left'') scanned cur k⟩ i).tape.read
        = Symbol.blank)) := by
  obtain ⟨M, hM, hrunM⟩ := tallyBody_step left'' scanned cur nextCur k hcur_bit hsc_b hsc_m
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  have hhd : (tallyInv (nextCur :: left'') scanned cur k).head ≠ Symbol.blank := by
    show cur ≠ Symbol.blank; rcases hcur_bit with h | h <;> rw [h] <;> decide
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => tallyBody_noexit _ hhd i⟩

/-- `tallyBody_last` packaged for `loop_with_exit`. -/
theorem tallyBody_running_last (rest scanned : List Symbol) (cur : Symbol) (k : Nat)
    (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hsc_b : ∀ s ∈ scanned, s ≠ Symbol.blank) (hsc_m : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    ∃ N, steps tallyBody
        ⟨MachineState.running tallyBody.start, tallyInv (Symbol.blank :: rest) scanned cur k⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, tallyFin rest (cur :: scanned) (k + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps tallyBody
        ⟨MachineState.running tallyBody.start, tallyInv (Symbol.blank :: rest) scanned cur k⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps tallyBody
        ⟨MachineState.running tallyBody.start, tallyInv (Symbol.blank :: rest) scanned cur k⟩ i).state
        = MachineState.running tallyBody.start ∧
      (steps tallyBody
        ⟨MachineState.running tallyBody.start, tallyInv (Symbol.blank :: rest) scanned cur k⟩ i).tape.read
        = Symbol.blank)) := by
  obtain ⟨M, hM, hrunM⟩ := tallyBody_last rest scanned cur k hcur_bit hsc_b hsc_m
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  have hhd : (tallyInv (Symbol.blank :: rest) scanned cur k).head ≠ Symbol.blank := by
    show cur ≠ Symbol.blank; rcases hcur_bit with h | h <;> rw [h] <;> decide
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => tallyBody_noexit _ hhd i⟩

/-- **The in-place tally loop runs to completion.** From `tallyInv (blank::rest) u scanned cur k`
    the loop counts `cur` and all of `u` (each restored in place), building the tally
    `1^(k+|u|+1)` after the scanned cells, exiting on the separator `blank`. Induction on `u`. -/
theorem tallyLoop_run (rest : List Symbol) :
    ∀ (u scanned : List Symbol) (cur : Symbol) (k : Nat),
      (cur = Symbol.zero ∨ cur = Symbol.one) → (∀ s ∈ u, s = Symbol.zero ∨ s = Symbol.one) →
      (∀ s ∈ scanned, s ≠ Symbol.blank) → (∀ s ∈ scanned, s ≠ Symbol.mark) →
      RunTo tallyLoop (tallyInv (u ++ Symbol.blank :: rest) scanned cur k)
        (tallyFin rest ((cur :: u).reverse ++ scanned) (k + u.length + 1)) := by
  intro u
  induction u with
  | nil =>
      intro scanned cur k hcb _ hsb hsm
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := tallyBody_running_last rest scanned cur k hcb hsb hsm
      show RunTo (loop_with_exit tallyBody Symbol.blank) _ _
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit tallyBody Symbol.blank)
            ⟨MachineState.running tallyBody.start, tallyInv (Symbol.blank :: rest) scanned cur k⟩ ((N' + 1) + 1)
          = ⟨MachineState.halted HaltState.accept, tallyFin rest (cur :: scanned) (k + 1)⟩
        rw [steps_add, loop_with_exit_runs_body_then_loops tallyBody Symbol.blank _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit tallyBody Symbol.blank _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit tallyBody Symbol.blank)
            ⟨MachineState.running tallyBody.start, tallyInv (Symbol.blank :: rest) scanned cur k⟩ i).state
            = MachineState.running q
        exact loop_with_exit_running_single tallyBody Symbol.blank _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | cons nc u' ih =>
      intro scanned cur k hcb hub hsb hsm
      have hncbit : nc = Symbol.zero ∨ nc = Symbol.one := hub nc (List.mem_cons_self ..)
      have hu'bit : ∀ s ∈ u', s = Symbol.zero ∨ s = Symbol.one :=
        fun s hs => hub s (List.mem_cons_of_mem _ hs)
      have hsb' : ∀ s ∈ cur :: scanned, s ≠ Symbol.blank := by
        intro s hs; rcases List.mem_cons.1 hs with h | h
        · rw [h]; rcases hcb with h' | h' <;> rw [h'] <;> decide
        · exact hsb s h
      have hsm' : ∀ s ∈ cur :: scanned, s ≠ Symbol.mark := by
        intro s hs; rcases List.mem_cons.1 hs with h | h
        · rw [h]; rcases hcb with h' | h' <;> rw [h'] <;> decide
        · exact hsm s h
      obtain ⟨N', hcfg, hrun, hnoexit⟩ :=
        tallyBody_running_step (u' ++ Symbol.blank :: rest) scanned cur nc k hcb hsb hsm
      obtain ⟨Mt, hMhalt, hMrun⟩ := ih (cur :: scanned) nc (k + 1) hncbit hu'bit hsb' hsm'
      show RunTo (loop_with_exit tallyBody Symbol.blank) _ _
      have h_iter : steps (loop_with_exit tallyBody Symbol.blank)
          ⟨MachineState.running tallyBody.start, tallyInv (nc :: (u' ++ Symbol.blank :: rest)) scanned cur k⟩ (N' + 1)
          = ⟨MachineState.running tallyBody.start, tallyInv (u' ++ Symbol.blank :: rest) (cur :: scanned) nc (k + 1)⟩ := by
        rw [loop_with_exit_runs_body_then_loops tallyBody Symbol.blank _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + Mt, ?_, ?_⟩
      · show steps (loop_with_exit tallyBody Symbol.blank)
            ⟨MachineState.running tallyBody.start, tallyInv (nc :: (u' ++ Symbol.blank :: rest)) scanned cur k⟩ ((N' + 1) + Mt)
          = ⟨MachineState.halted HaltState.accept,
              tallyFin rest ((cur :: nc :: u').reverse ++ scanned) (k + (nc :: u').length + 1)⟩
        rw [show ((cur :: nc :: u').reverse ++ scanned) = (nc :: u').reverse ++ (cur :: scanned) from by
              simp [List.reverse_cons],
            show (k + (nc :: u').length + 1) = (k + 1) + u'.length + 1 from by
              simp only [List.length_cons]; omega]
        rw [steps_add, h_iter]; exact hMhalt
      · intro i hi
        show ∃ q, (steps (loop_with_exit tallyBody Symbol.blank)
            ⟨MachineState.running tallyBody.start, tallyInv (nc :: (u' ++ Symbol.blank :: rest)) scanned cur k⟩ i).state
            = MachineState.running q
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · exact loop_with_exit_running_single tallyBody Symbol.blank _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          rw [steps_add, h_iter]; exact hMrun i' (by omega)

/-- **`tallyCert`** = `[one]`-sentinel preamble · `tallyLoop` (route B). Preamble: navigate the head
    from the flag past the cert to the implicit blank, write the first tally `one`, step left onto
    the last cert cell (so the loop starts at `k=1`). From `⟨[], flag, codes ++ blank::blank::cert⟩`
    (codes = `c0::cs`, cert nonempty bits) it produces the CLEAN layout
    `⟨blank :: (codes.reverse ++ [mark]), blank, cert ++ 1^(|cert|+1)⟩` — cert IN PLACE (no
    cert-mark), tally `1^(|cert|+1)` to its right (the `+1` is harmless: still `≥ |is|`). -/
def tallyCert :=
  seq moveRightOnce (seq walkRightToBlank (seq moveRightOnce (seq moveRightOnce
    (seq walkRightToBlank (seq (writeAndHalt Symbol.one Direction.stay) (seq moveLeftOnce tallyLoop))))))

theorem tallyCert_run (c0 : Symbol) (cs cert : List Symbol) (hcert : cert ≠ [])
    (hc0b : c0 ≠ Symbol.blank) (hcsb : ∀ s ∈ cs, s ≠ Symbol.blank)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunTo tallyCert ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), Symbol.blank,
        cert ++ List.replicate (cert.length + 1) Symbol.one⟩ := by
  obtain ⟨d, ct, rfl⟩ := List.exists_cons_of_ne_nil hcert
  obtain ⟨cur, u, hcr⟩ : ∃ cur u, (d :: ct).reverse = cur :: u :=
    List.exists_cons_of_ne_nil (by simp)
  have hdb : d ≠ Symbol.blank := hcertb d (List.mem_cons_self ..)
  have hctb : ∀ s ∈ ct, s ≠ Symbol.blank := fun s hs => hcertb s (List.mem_cons_of_mem _ hs)
  have hcur_mem : cur ∈ d :: ct := by rw [← List.mem_reverse, hcr]; exact List.mem_cons_self ..
  have hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one := hcertbit cur hcur_mem
  have hu_bit : ∀ s ∈ u, s = Symbol.zero ∨ s = Symbol.one :=
    fun s hs => hcertbit s (by rw [← List.mem_reverse, hcr]; exact List.mem_cons_of_mem _ hs)
  -- s1: move right off the flag
  have s1 : RunTo moveRightOnce
      ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩
      ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩)
    rwa [show (⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩ : Tape).moveRight
        = ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩
        from by simp [Tape.moveRight, List.cons_append]] at h
  -- s2: walk right to the 1st separator blank
  have s2 : RunTo walkRightToBlank
      ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩
      ⟨cs.reverse ++ c0 :: [Symbol.mark], Symbol.blank, Symbol.blank :: (d :: ct)⟩ :=
    walkRightToBlank_interior_run [Symbol.mark] cs (Symbol.blank :: (d :: ct)) c0 hc0b hcsb
  -- s3: step onto the 2nd separator blank
  have s3 : RunTo moveRightOnce
      ⟨cs.reverse ++ c0 :: [Symbol.mark], Symbol.blank, Symbol.blank :: (d :: ct)⟩
      ⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨cs.reverse ++ c0 :: [Symbol.mark], Symbol.blank, Symbol.blank :: (d :: ct)⟩)
    rwa [show (⟨cs.reverse ++ c0 :: [Symbol.mark], Symbol.blank, Symbol.blank :: (d :: ct)⟩ : Tape).moveRight
        = ⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩
        from by simp [Tape.moveRight]] at h
  -- s4: step onto the first cert cell
  have s4 : RunTo moveRightOnce
      ⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩
      ⟨Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), d, ct⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩)
    rwa [show (⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩ : Tape).moveRight
        = ⟨Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), d, ct⟩
        from by simp [Tape.moveRight]] at h
  -- s5: walk right past cert to the implicit blank
  have s5 : RunTo walkRightToBlank
      ⟨Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), d, ct⟩
      ⟨ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]),
        Symbol.blank, []⟩ := by
    have h := walkRightToBlank_run_gen
      (Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) ct d hdb hctb
    rwa [List.append_assoc] at h
  -- s6: write the first tally `one`
  have s6 : RunTo (writeAndHalt Symbol.one Direction.stay)
      ⟨ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]),
        Symbol.blank, []⟩
      ⟨ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]),
        Symbol.one, []⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        ⟨ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]),
          Symbol.blank, []⟩)
    rwa [show applyMove ((⟨ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]),
            Symbol.blank, []⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]),
            Symbol.one, []⟩ from by simp [Tape.write, applyMove]] at h
  -- s7: step left onto the last cert cell (= cur)
  have hlefteq : ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])
      = cur :: (u ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) := by
    have : ct.reverse ++ [d] = cur :: u := by rw [← List.reverse_cons]; exact hcr
    calc ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])
        = (ct.reverse ++ [d]) ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]) := by
          simp
      _ = (cur :: u) ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]) := by rw [this]
      _ = cur :: (u ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) := by rfl
  have s7 : RunTo moveLeftOnce
      ⟨ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]),
        Symbol.one, []⟩
      (tallyInv (u ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) [] cur 1) := by
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]),
        Symbol.one, []⟩)
    rwa [show (⟨ct.reverse ++ d :: Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]),
          Symbol.one, []⟩ : Tape).moveLeft
        = tallyInv (u ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) [] cur 1
        from by rw [hlefteq]; simp [tallyInv, Tape.moveLeft]] at h
  -- the loop
  have s8 := tallyLoop_run (Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) u [] cur 1
    hcur_bit hu_bit (by simp) (by simp)
  -- reshape the loop output to the clean target
  have hfin1 : (cur :: u).reverse ++ [] = d :: ct := by
    rw [List.append_nil, ← hcr, List.reverse_reverse]
  have hfin2 : 1 + u.length + 1 = (d :: ct).length + 1 := by
    have hce : d :: ct = (cur :: u).reverse := by rw [← hcr, List.reverse_reverse]
    rw [hce, List.length_reverse, List.length_cons]; omega
  rw [hfin1, hfin2] at s8
  -- assemble
  refine RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 (RunTo.seq s6 (RunTo.seq s7 ?_))))))
  -- reshape the goal's output left list to match `s8`
  rw [show (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]) : List Symbol)
        = Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]) from by simp]
  exact s8

-- ============================================================================
-- Route B, corrected: in-place count producing `cert ++ blank :: 1^P ++ [bmark]`
--
-- The pad loop needs: a LEADING BLANK between cert and the tally (navigation landmark — a blank,
-- so NO collision with the scan's cursor mark) AND a BOUNDARY MARK after the tally (the pad loop's
-- exit landmark). The append uses `walkRightToMark` (to the boundary mark `bmark`) rather than
-- `walkRightToBlank` (which would stop at the leading blank). `scanned` is kept NONEMPTY (the loop
-- maintains it; the preamble seeds the first cell), so the `moveRight` off the cursor is uniform.
-- ============================================================================

/-- One iteration of the corrected (bmark) tally body, value-branch `v`, generic in the final
    step-left. `scanned = s0 :: ss` (nonempty). -/
def tallyBranchM (v : Symbol) :=
  seq (writeAndHalt Symbol.mark Direction.stay)
    (seq moveRightOnce
      (seq walkRightToMark
        (seq (writeAndHalt Symbol.one Direction.stay)
          (seq moveRightOnce
            (seq (writeAndHalt Symbol.mark Direction.stay)
              (seq moveLeftOnce
                (seq walkLeftToMark
                  (seq (writeAndHalt v Direction.stay) moveLeftOnce))))))))

theorem tallyBranchM_drive (v : Symbol) (left' ss : List Symbol) (s0 : Symbol) (k : Nat) (tF : Tape)
    (hs0m : s0 ≠ Symbol.mark) (hssm : ∀ s ∈ ss, s ≠ Symbol.mark)
    (h6 : RunTo moveLeftOnce
        ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ tF) :
    RunTo (tallyBranchM v)
      ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩ tF := by
  -- abbreviations: the "pre" before the bmark = ss ++ blank :: 1^k  (nonmark)
  have hpre_nm : ∀ s ∈ ss ++ Symbol.blank :: List.replicate k Symbol.one, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hssm s h
    · rcases List.mem_cons.1 h with h' | h'
      · rw [h']; decide
      · rw [List.eq_of_mem_replicate h']; decide
  -- h1: mark the cursor
  have h1 : RunTo (writeAndHalt Symbol.mark Direction.stay)
      ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩)
    rwa [show applyMove ((⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩ : Tape).write Symbol.mark) Direction.stay
        = ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
        from by simp [Tape.write, applyMove]] at h
  -- h2: move right off the cursor onto s0
  have h2 : RunTo moveRightOnce
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
      ⟨Symbol.mark :: left', s0, ss ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩)
    rwa [show (⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩ : Tape).moveRight
        = ⟨Symbol.mark :: left', s0, ss ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
        from by simp [Tape.moveRight]] at h
  -- h3: walk right to the boundary mark
  have h3 : RunTo walkRightToMark
      ⟨Symbol.mark :: left', s0, ss ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left',
        Symbol.mark, []⟩ := by
    have h := walkRightToMark_run (Symbol.mark :: left') (ss ++ Symbol.blank :: List.replicate k Symbol.one)
      s0 [] hs0m hpre_nm
    rwa [show (ss ++ Symbol.blank :: List.replicate k Symbol.one) ++ Symbol.mark :: []
          = ss ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark]) from by simp] at h
  -- h4: write a tally one over the old bmark
  have h4 : RunTo (writeAndHalt Symbol.one Direction.stay)
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩)
    rwa [show applyMove ((⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩
        from by simp [Tape.write, applyMove]] at h
  -- h5: move right onto the implicit blank
  have h5 : RunTo moveRightOnce
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩)
    rwa [show (⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩ : Tape).moveRight
        = ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩
        from by simp [Tape.moveRight]] at h
  -- h6': write the new boundary mark
  have h6' : RunTo (writeAndHalt Symbol.mark Direction.stay)
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay
        ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩)
    rwa [show applyMove ((⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩ : Tape).write Symbol.mark) Direction.stay
        = ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩
        from by simp [Tape.write, applyMove]] at h
  -- h7: step left back onto the just-written one
  have h7 : RunTo moveLeftOnce
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, [Symbol.mark]⟩ := by
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩)
    rwa [show (⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩ : Tape).moveLeft
        = ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, [Symbol.mark]⟩
        from by simp [Tape.moveLeft]] at h
  -- h8: walk left back to the cursor
  have h8 : RunTo walkLeftToMark
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, [Symbol.mark]⟩
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ := by
    have hpm : ∀ s ∈ (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ [s0], s ≠ Symbol.mark := by
      intro s hs; rcases List.mem_append.1 hs with h | h
      · exact hpre_nm s (List.mem_reverse.1 h)
      · rw [List.mem_singleton] at h; rw [h]; exact hs0m
    have h := walkLeftToMark_run ((ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ [s0])
      [Symbol.mark] Symbol.one left' (by decide) hpm
    rw [show ((ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ [s0]) ++ Symbol.mark :: left'
          = (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left' from by simp] at h
    rwa [show ((ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ [s0]).reverse ++ Symbol.one :: [Symbol.mark]
          = (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark]) from by
        rw [List.replicate_succ']
        simp [List.reverse_append, List.reverse_reverse, List.append_assoc]] at h
  -- h9: restore the cell to v
  have h9 : RunTo (writeAndHalt v Direction.stay)
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
      ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ := by
    have h := RunTo.ofStep (writeAndHalt v Direction.stay)
      (step_writeAndHalt v Direction.stay
        ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩)
    rwa [show applyMove ((⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ : Tape).write v) Direction.stay
        = ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
        from by simp [Tape.write, applyMove]] at h
  exact RunTo.seq h1 (RunTo.seq h2 (RunTo.seq h3 (RunTo.seq h4 (RunTo.seq h5 (RunTo.seq h6'
    (RunTo.seq h7 (RunTo.seq h8 (RunTo.seq h9 h6))))))))

/-- Corrected tally body: dispatch on the cert cell, restore that constant. -/
def tallyBodyM := dispatch_by_bit (tallyBranchM Symbol.zero) (tallyBranchM Symbol.one)

/-- The corrected in-place tally loop (exits on the separator `blank`). -/
def tallyLoopM := loop_with_exit tallyBodyM Symbol.blank

/-- Corrected tally invariant: head on `cur`; `scanned` (counted cert cells, IN PLACE) to the
    right, then a LEADING BLANK, the tally `1^k`, and the BOUNDARY MARK. -/
def tallyInvM (left' scanned : List Symbol) (cur : Symbol) (k : Nat) : Tape :=
  ⟨left', cur, scanned ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩

/-- Corrected tally final tape: head on the separator `blank`. -/
def tallyFinM (left' scannedFull : List Symbol) (m : Nat) : Tape :=
  ⟨left', Symbol.blank, scannedFull ++ Symbol.blank :: (List.replicate m Symbol.one ++ [Symbol.mark])⟩

/-- Corrected tally step (scanned nonempty maintained). -/
theorem tallyBodyM_step (left'' scanned : List Symbol) (cur nextCur : Symbol) (k : Nat)
    (hscanned : scanned ≠ []) (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hscm : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    RunTo tallyBodyM (tallyInvM (nextCur :: left'') scanned cur k)
      (tallyInvM left'' (cur :: scanned) nextCur (k + 1)) := by
  obtain ⟨s0, ss, rfl⟩ := List.exists_cons_of_ne_nil hscanned
  have hs0m : s0 ≠ Symbol.mark := hscm s0 (List.mem_cons_self ..)
  have hssm : ∀ s ∈ ss, s ≠ Symbol.mark := fun s hs => hscm s (List.mem_cons_of_mem _ hs)
  have hml : ∀ (v : Symbol), RunTo moveLeftOnce
      ⟨nextCur :: left'', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
      (tallyInvM left'' (v :: (s0 :: ss)) nextCur (k + 1)) := by
    intro v
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨nextCur :: left'', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩)
    rwa [show (⟨nextCur :: left'', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ : Tape).moveLeft
        = tallyInvM left'' (v :: (s0 :: ss)) nextCur (k + 1) from by simp [tallyInvM, Tape.moveLeft]] at h
  rcases hcur_bit with h | h
  · subst h
    exact dispatch_zero_run _ _ _ _ rfl
      (tallyBranchM_drive Symbol.zero (nextCur :: left'') ss s0 k _ hs0m hssm (hml _))
  · subst h
    exact dispatch_one_run _ _ _ _ rfl
      (tallyBranchM_drive Symbol.one (nextCur :: left'') ss s0 k _ hs0m hssm (hml _))

/-- Corrected tally last (scanned nonempty; head lands on the separator blank). -/
theorem tallyBodyM_last (rest scanned : List Symbol) (cur : Symbol) (k : Nat)
    (hscanned : scanned ≠ []) (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hscm : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    RunTo tallyBodyM (tallyInvM (Symbol.blank :: rest) scanned cur k)
      (tallyFinM rest (cur :: scanned) (k + 1)) := by
  obtain ⟨s0, ss, rfl⟩ := List.exists_cons_of_ne_nil hscanned
  have hs0m : s0 ≠ Symbol.mark := hscm s0 (List.mem_cons_self ..)
  have hssm : ∀ s ∈ ss, s ≠ Symbol.mark := fun s hs => hscm s (List.mem_cons_of_mem _ hs)
  have hml : ∀ (v : Symbol), RunTo moveLeftOnce
      ⟨Symbol.blank :: rest, v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
      (tallyFinM rest (v :: (s0 :: ss)) (k + 1)) := by
    intro v
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨Symbol.blank :: rest, v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩)
    rwa [show (⟨Symbol.blank :: rest, v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ : Tape).moveLeft
        = tallyFinM rest (v :: (s0 :: ss)) (k + 1) from by simp [tallyFinM, Tape.moveLeft]] at h
  rcases hcur_bit with h | h
  · subst h
    exact dispatch_zero_run _ _ _ _ rfl
      (tallyBranchM_drive Symbol.zero (Symbol.blank :: rest) ss s0 k _ hs0m hssm (hml _))
  · subst h
    exact dispatch_one_run _ _ _ _ rfl
      (tallyBranchM_drive Symbol.one (Symbol.blank :: rest) ss s0 k _ hs0m hssm (hml _))

/-- The body never re-hits its start reading `blank` (`dispatch_by_bit` no-revisit). -/
theorem tallyBodyM_noexit (t : Tape) (h_head : t.head ≠ Symbol.blank) (i : Nat) :
    ¬((steps tallyBodyM ⟨MachineState.running tallyBodyM.start, t⟩ i).state
        = MachineState.running tallyBodyM.start ∧
      (steps tallyBodyM ⟨MachineState.running tallyBodyM.start, t⟩ i).tape.read = Symbol.blank) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact dispatch_by_bit_no_revisit (tallyBranchM Symbol.zero) (tallyBranchM Symbol.one) t
        (by omega) (k + 1) (by omega) hstate

/-- `tallyBodyM_step` packaged for `loop_with_exit`. -/
theorem tallyBodyM_running_step (left'' scanned : List Symbol) (cur nextCur : Symbol) (k : Nat)
    (hscanned : scanned ≠ []) (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hscm : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    ∃ N, steps tallyBodyM
        ⟨MachineState.running tallyBodyM.start, tallyInvM (nextCur :: left'') scanned cur k⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, tallyInvM left'' (cur :: scanned) nextCur (k + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps tallyBodyM
        ⟨MachineState.running tallyBodyM.start, tallyInvM (nextCur :: left'') scanned cur k⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps tallyBodyM
        ⟨MachineState.running tallyBodyM.start, tallyInvM (nextCur :: left'') scanned cur k⟩ i).state
        = MachineState.running tallyBodyM.start ∧
      (steps tallyBodyM
        ⟨MachineState.running tallyBodyM.start, tallyInvM (nextCur :: left'') scanned cur k⟩ i).tape.read
        = Symbol.blank)) := by
  obtain ⟨M, hM, hrunM⟩ := tallyBodyM_step left'' scanned cur nextCur k hscanned hcur_bit hscm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  have hhd : (tallyInvM (nextCur :: left'') scanned cur k).head ≠ Symbol.blank := by
    show cur ≠ Symbol.blank; rcases hcur_bit with h | h <;> rw [h] <;> decide
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => tallyBodyM_noexit _ hhd i⟩

/-- `tallyBodyM_last` packaged for `loop_with_exit`. -/
theorem tallyBodyM_running_last (rest scanned : List Symbol) (cur : Symbol) (k : Nat)
    (hscanned : scanned ≠ []) (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hscm : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    ∃ N, steps tallyBodyM
        ⟨MachineState.running tallyBodyM.start, tallyInvM (Symbol.blank :: rest) scanned cur k⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, tallyFinM rest (cur :: scanned) (k + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps tallyBodyM
        ⟨MachineState.running tallyBodyM.start, tallyInvM (Symbol.blank :: rest) scanned cur k⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps tallyBodyM
        ⟨MachineState.running tallyBodyM.start, tallyInvM (Symbol.blank :: rest) scanned cur k⟩ i).state
        = MachineState.running tallyBodyM.start ∧
      (steps tallyBodyM
        ⟨MachineState.running tallyBodyM.start, tallyInvM (Symbol.blank :: rest) scanned cur k⟩ i).tape.read
        = Symbol.blank)) := by
  obtain ⟨M, hM, hrunM⟩ := tallyBodyM_last rest scanned cur k hscanned hcur_bit hscm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  have hhd : (tallyInvM (Symbol.blank :: rest) scanned cur k).head ≠ Symbol.blank := by
    show cur ≠ Symbol.blank; rcases hcur_bit with h | h <;> rw [h] <;> decide
  exact ⟨N, hM, fun i hi => hrunM i (by omega), fun i _ => tallyBodyM_noexit _ hhd i⟩

/-- **The corrected in-place tally loop runs to completion.** From `tallyInvM (blank::rest) u
    scanned cur k` (scanned nonempty), the loop counts `cur` and all of `u` (restored in place),
    building `1^(k+|u|+1)` with the leading blank + boundary mark, exiting on the separator. -/
theorem tallyLoopM_run (rest : List Symbol) :
    ∀ (u scanned : List Symbol) (cur : Symbol) (k : Nat),
      scanned ≠ [] → (cur = Symbol.zero ∨ cur = Symbol.one) →
      (∀ s ∈ u, s = Symbol.zero ∨ s = Symbol.one) → (∀ s ∈ scanned, s ≠ Symbol.mark) →
      RunTo tallyLoopM (tallyInvM (u ++ Symbol.blank :: rest) scanned cur k)
        (tallyFinM rest ((cur :: u).reverse ++ scanned) (k + u.length + 1)) := by
  intro u
  induction u with
  | nil =>
      intro scanned cur k hsne hcb _ hscm
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := tallyBodyM_running_last rest scanned cur k hsne hcb hscm
      show RunTo (loop_with_exit tallyBodyM Symbol.blank) _ _
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit tallyBodyM Symbol.blank)
            ⟨MachineState.running tallyBodyM.start, tallyInvM (Symbol.blank :: rest) scanned cur k⟩ ((N' + 1) + 1)
          = ⟨MachineState.halted HaltState.accept, tallyFinM rest (cur :: scanned) (k + 1)⟩
        rw [steps_add, loop_with_exit_runs_body_then_loops tallyBodyM Symbol.blank _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit tallyBodyM Symbol.blank _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit tallyBodyM Symbol.blank)
            ⟨MachineState.running tallyBodyM.start, tallyInvM (Symbol.blank :: rest) scanned cur k⟩ i).state
            = MachineState.running q
        exact loop_with_exit_running_single tallyBodyM Symbol.blank _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | cons nc u' ih =>
      intro scanned cur k hsne hcb hub hscm
      have hncbit : nc = Symbol.zero ∨ nc = Symbol.one := hub nc (List.mem_cons_self ..)
      have hu'bit : ∀ s ∈ u', s = Symbol.zero ∨ s = Symbol.one :=
        fun s hs => hub s (List.mem_cons_of_mem _ hs)
      have hsne' : cur :: scanned ≠ [] := by simp
      have hscm' : ∀ s ∈ cur :: scanned, s ≠ Symbol.mark := by
        intro s hs; rcases List.mem_cons.1 hs with h | h
        · rw [h]; rcases hcb with h' | h' <;> rw [h'] <;> decide
        · exact hscm s h
      obtain ⟨N', hcfg, hrun, hnoexit⟩ :=
        tallyBodyM_running_step (u' ++ Symbol.blank :: rest) scanned cur nc k hsne hcb hscm
      obtain ⟨Mt, hMhalt, hMrun⟩ := ih (cur :: scanned) nc (k + 1) hsne' hncbit hu'bit hscm'
      show RunTo (loop_with_exit tallyBodyM Symbol.blank) _ _
      have h_iter : steps (loop_with_exit tallyBodyM Symbol.blank)
          ⟨MachineState.running tallyBodyM.start, tallyInvM (nc :: (u' ++ Symbol.blank :: rest)) scanned cur k⟩ (N' + 1)
          = ⟨MachineState.running tallyBodyM.start, tallyInvM (u' ++ Symbol.blank :: rest) (cur :: scanned) nc (k + 1)⟩ := by
        rw [loop_with_exit_runs_body_then_loops tallyBodyM Symbol.blank _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + Mt, ?_, ?_⟩
      · show steps (loop_with_exit tallyBodyM Symbol.blank)
            ⟨MachineState.running tallyBodyM.start, tallyInvM (nc :: (u' ++ Symbol.blank :: rest)) scanned cur k⟩ ((N' + 1) + Mt)
          = ⟨MachineState.halted HaltState.accept,
              tallyFinM rest ((cur :: nc :: u').reverse ++ scanned) (k + (nc :: u').length + 1)⟩
        rw [show ((cur :: nc :: u').reverse ++ scanned) = (nc :: u').reverse ++ (cur :: scanned) from by
              simp [List.reverse_cons],
            show (k + (nc :: u').length + 1) = (k + 1) + u'.length + 1 from by
              simp only [List.length_cons]; omega]
        rw [steps_add, h_iter]; exact hMhalt
      · intro i hi
        show ∃ q, (steps (loop_with_exit tallyBodyM Symbol.blank)
            ⟨MachineState.running tallyBodyM.start, tallyInvM (nc :: (u' ++ Symbol.blank :: rest)) scanned cur k⟩ i).state
            = MachineState.running q
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · exact loop_with_exit_running_single tallyBodyM Symbol.blank _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          rw [steps_add, h_iter]; exact hMrun i' (by omega)

/-- **`tallyCertM`** = preamble · `tallyLoopM` (corrected route B). Preamble: navigate flag past
    cert to the implicit blank, write the seed `c_M blank one [bmark]` (leading blank, first tally
    tick for `c_M`, boundary mark), step left onto `c_{M-1}` (loop from `scanned=[c_M]`, `k=1`).
    From `⟨[], flag, codes ++ blank::blank::cert⟩` (codes = `c0::cs`, cert bits, `|cert|≥2`) it
    produces `⟨blank :: (codes.reverse ++ [mark]), blank, cert ++ blank :: 1^|cert| ++ [bmark]⟩`. -/
def tallyCertM :=
  seq moveRightOnce (seq walkRightToBlank (seq moveRightOnce (seq moveRightOnce
    (seq walkRightToBlank
      (seq moveRightOnce (seq (writeAndHalt Symbol.one Direction.stay) (seq moveRightOnce
        (seq (writeAndHalt Symbol.mark Direction.stay)
          (seq moveLeftOnce (seq moveLeftOnce (seq moveLeftOnce (seq moveLeftOnce tallyLoopM))))))))))))

theorem tallyCertM_run (c0 : Symbol) (cs cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hc0b : c0 ≠ Symbol.blank) (hcsb : ∀ s ∈ cs, s ≠ Symbol.blank)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunTo tallyCertM ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), Symbol.blank,
        cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark])⟩ := by
  obtain ⟨d, ct, rfl⟩ : ∃ d ct, cert = d :: ct := by
    rcases cert with _ | ⟨d, ct⟩
    · simp at hcr
    · exact ⟨d, ct, rfl⟩
  have hdb : d ≠ Symbol.blank := hcertb d (List.mem_cons_self ..)
  have hctb : ∀ s ∈ ct, s ≠ Symbol.blank := fun s hs => hcertb s (List.mem_cons_of_mem _ hs)
  -- cert.reverse = cur :: cur' :: w  ⇒  ct.reverse ++ [d] = cur :: cur' :: w
  have hctd : ct.reverse ++ [d] = cur :: cur' :: w := by rw [← List.reverse_cons]; exact hcr
  -- bit/nonmark facts for the loop (over w and cur')
  have hcur'_bit : cur' = Symbol.zero ∨ cur' = Symbol.one :=
    hcertbit cur' (by rw [← List.mem_reverse, hcr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one :=
    hcertbit cur (by rw [← List.mem_reverse, hcr]; exact List.mem_cons_self ..)
  have hw_bit : ∀ s ∈ w, s = Symbol.zero ∨ s = Symbol.one :=
    fun s hs => hcertbit s (by rw [← List.mem_reverse, hcr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
  -- s1–s5: navigate to the implicit blank past cert (identical to `tallyCert_run`)
  have s1 : RunTo moveRightOnce
      ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩
      ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩)
    rwa [show (⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩ : Tape).moveRight
        = ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩
        from by simp [Tape.moveRight, List.cons_append]] at h
  have s2 : RunTo walkRightToBlank
      ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: (d :: ct)⟩
      ⟨cs.reverse ++ c0 :: [Symbol.mark], Symbol.blank, Symbol.blank :: (d :: ct)⟩ :=
    walkRightToBlank_interior_run [Symbol.mark] cs (Symbol.blank :: (d :: ct)) c0 hc0b hcsb
  have s3 : RunTo moveRightOnce
      ⟨cs.reverse ++ c0 :: [Symbol.mark], Symbol.blank, Symbol.blank :: (d :: ct)⟩
      ⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨cs.reverse ++ c0 :: [Symbol.mark], Symbol.blank, Symbol.blank :: (d :: ct)⟩)
    rwa [show (⟨cs.reverse ++ c0 :: [Symbol.mark], Symbol.blank, Symbol.blank :: (d :: ct)⟩ : Tape).moveRight
        = ⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩
        from by simp [Tape.moveRight]] at h
  have s4 : RunTo moveRightOnce
      ⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩
      ⟨Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), d, ct⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩)
    rwa [show (⟨Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), Symbol.blank, d :: ct⟩ : Tape).moveRight
        = ⟨Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), d, ct⟩
        from by simp [Tape.moveRight]] at h
  have s5 : RunTo walkRightToBlank
      ⟨Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]), d, ct⟩
      ⟨cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])),
        Symbol.blank, []⟩ := by
    have h := walkRightToBlank_run_gen
      (Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) ct d hdb hctb
    -- h.left = ct.reverse ++ [d] ++ (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) → (cur::cur'::w) ++ (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) → cur::cur'::(w++(w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]))) (defeq)
    rw [show ct.reverse ++ [d] ++ (Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]))
          = (ct.reverse ++ [d]) ++ (Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]))
        from rfl, hctd] at h
    exact h
  -- the seed: write `blank one bmark` past c_M, step back to c_{M-1}
  have mk : ∀ (cfg : Tape) (out : Tape), out = cfg.moveRight → RunTo moveRightOnce cfg out :=
    fun cfg out h => by subst h; exact RunTo.ofStep moveRightOnce (step_moveRightOnce cfg)
  have ml : ∀ (cfg : Tape) (out : Tape), out = cfg.moveLeft → RunTo moveLeftOnce cfg out :=
    fun cfg out h => by subst h; exact RunTo.ofStep moveLeftOnce (step_moveLeftOnce cfg)
  have wr : ∀ (x : Symbol) (cfg out : Tape), out = applyMove (cfg.write x) Direction.stay →
      RunTo (writeAndHalt x Direction.stay) cfg out :=
    fun x cfg out h => by subst h; exact RunTo.ofStep (writeAndHalt x Direction.stay) (step_writeAndHalt x Direction.stay cfg)
  have sm1 : RunTo moveRightOnce ⟨cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.blank, []⟩
      ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.blank, []⟩ := mk _ _ (by simp [Tape.moveRight])
  have sm2 : RunTo (writeAndHalt Symbol.one Direction.stay) ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.blank, []⟩
      ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.one, []⟩ := wr _ _ _ (by simp [Tape.write, applyMove])
  have sm3 : RunTo moveRightOnce ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.one, []⟩
      ⟨Symbol.one :: Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.blank, []⟩ := mk _ _ (by simp [Tape.moveRight])
  have sm4 : RunTo (writeAndHalt Symbol.mark Direction.stay) ⟨Symbol.one :: Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.blank, []⟩
      ⟨Symbol.one :: Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.mark, []⟩ := wr _ _ _ (by simp [Tape.write, applyMove])
  have sm5 : RunTo moveLeftOnce ⟨Symbol.one :: Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.mark, []⟩
      ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.one, [Symbol.mark]⟩ := ml _ _ (by simp [Tape.moveLeft])
  have sm6 : RunTo moveLeftOnce ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.one, [Symbol.mark]⟩
      ⟨cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.blank, [Symbol.one, Symbol.mark]⟩ := ml _ _ (by simp [Tape.moveLeft])
  have sm7 : RunTo moveLeftOnce ⟨cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), Symbol.blank, [Symbol.one, Symbol.mark]⟩
      ⟨cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), cur, [Symbol.blank, Symbol.one, Symbol.mark]⟩ := ml _ _ (by simp [Tape.moveLeft])
  have sm8 : RunTo moveLeftOnce ⟨cur' :: (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])), cur, [Symbol.blank, Symbol.one, Symbol.mark]⟩
      (tallyInvM (w ++ Symbol.blank :: Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) [cur] cur' 1) := ml _ _ (by simp [tallyInvM, Tape.moveLeft])
  -- the loop
  have hscm_cur : ∀ s ∈ ([cur] : List Symbol), s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_singleton] at hs; subst hs
    rcases hcur_bit with h' | h' <;> rw [h'] <;> decide
  have s9 := tallyLoopM_run (Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark])) w [cur] cur' 1
    (by simp) hcur'_bit hw_bit hscm_cur
  have hfin1 : (cur' :: w).reverse ++ [cur] = d :: ct := by
    have : (cur :: cur' :: w).reverse = d :: ct := by rw [← hcr, List.reverse_reverse]
    rwa [List.reverse_cons] at this
  have hfin2 : 1 + w.length + 1 = (d :: ct).length := by
    have : (d :: ct).length = (cur :: cur' :: w).length := by rw [← hcr, List.length_reverse]
    rw [this]; simp [List.length_cons]; omega
  rw [hfin1, hfin2] at s9
  refine RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5
    (RunTo.seq sm1 (RunTo.seq sm2 (RunTo.seq sm3 (RunTo.seq sm4 (RunTo.seq sm5
      (RunTo.seq sm6 (RunTo.seq sm7 (RunTo.seq sm8 ?_))))))))))))
  rw [show (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]) : List Symbol)
        = Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]) from by simp]
  exact s9

-- ============================================================================
-- padRLoop — the RIGHT-pad loop. Mirror of `padInsertLoop`, but consumes a unary
-- tally lying to the RIGHT of the codes/flag, inserting `[zero,one]` pad pairs
-- after the codes region (between `cds` and the `blank::blank` separator).
-- Layout (see `padRInv`): head on the leftmost remaining tally `one`; `g` "gap"
-- blanks to its left, then `cert.reverse`, a 2-blank separator, `cds.reverse`,
-- and the flag `mark`; to the right, `t` more tally ones then a boundary `mark`.
-- ============================================================================

def padRBody :=
  seq (writeAndHalt Symbol.blank Direction.stay)
    (seq walkLeftToMark
      (seq (padInsertStep Symbol.zero)
        (seq (padInsertStep Symbol.one)
          (seq walkRightToBlank
            (seq walkRightToNonblank
              (seq walkRightToBlank walkRightToNonblank))))))

def padRLoop := loop_with_exit padRBody Symbol.mark

def padRInv (cds cert : List Symbol) (g t : Nat) : Tape :=
  ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank :: (cds.reverse ++ [Symbol.mark]),
   Symbol.one,
   List.replicate t Symbol.one ++ [Symbol.mark]⟩

def padRFin (cds cert : List Symbol) (g : Nat) : Tape :=
  ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank :: (cds.reverse ++ [Symbol.mark]),
   Symbol.mark,
   []⟩

/-- **One right-pad body iteration, generic in the final walk `h8`.** Steps b1–b7
    (consume the tally `one`, walk left to the flag, insert `[zero,one]`, walk back
    right over the new codes / separator / cert to the leftmost gap blank) are
    shared; the caller supplies the final `walkRightToNonblank` run `h8` (which
    differs for the inductive step vs. the exit). -/
theorem padRBody_drive (cds : List Symbol) (ce : Symbol) (ctl : List Symbol) (g t : Nat) (tF : Tape)
    (hcdsb : ∀ s ∈ cds, s ≠ Symbol.blank) (hcdsm : ∀ s ∈ cds, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunTo walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark]),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF) :
    RunTo padRBody (padRInv cds (ce :: ctl) g t) tF := by
  -- abbreviations for the cert (nonempty) and codes' (cds with a new pad pair)
  -- precondition lists
  have hcdsm' : ∀ s ∈ cds, s ≠ Symbol.mark := hcdsm
  have hcertm : ∀ s ∈ (ce :: ctl), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hcem
    · exact hctlm s h
  have hcertb : ∀ s ∈ (ce :: ctl), s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hceb
    · exact hctlb s h
  -- the cert region appearing as `rest` for padInsertStep: cert ++ replicate (g+1) blank ++ 1^t
  have hrestm : ∀ s ∈ (ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one,
      s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rcases List.mem_append.1 h with h | h
      · exact hcertm s h
      · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  -- cds blank/mark-free extended with the pad symbols
  have hcds0b : ∀ s ∈ cds ++ [Symbol.zero], s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcdsb s h
    · rw [List.mem_singleton] at h; rw [h]; decide
  have hcds0m : ∀ s ∈ cds ++ [Symbol.zero], s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcdsm s h
    · rw [List.mem_singleton] at h; rw [h]; decide
  have hcds01b : ∀ s ∈ cds ++ [Symbol.zero, Symbol.one], s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcdsb s h
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; decide
      · rw [List.mem_singleton] at h; rw [h]; decide
  -- step b1: consume the tally `one` (→ blank)
  have hb1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      (padRInv cds (ce :: ctl) g t)
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (cds.reverse ++ [Symbol.mark]),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay (padRInv cds (ce :: ctl) g t))
    rwa [show applyMove ((padRInv cds (ce :: ctl) g t).write Symbol.blank) Direction.stay
        = (⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (cds.reverse ++ [Symbol.mark]),
            Symbol.blank, List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
        from by simp [padRInv, Tape.write, applyMove]] at h
  -- step b2: walk left to the flag `mark`.
  -- left = replicate g blank ++ cert.reverse ++ blank::blank::cds.reverse ++ [mark]
  --      = pre ++ mark :: [] with pre = (everything before the trailing mark).
  have hb2 : RunTo walkLeftToMark
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (cds.reverse ++ [Symbol.mark]),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨[], Symbol.mark,
        cds ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
          ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    -- pre = replicate g blank ++ cert.reverse ++ [blank,blank] ++ cds.reverse
    have hpre_mark_free : ∀ s ∈ (List.replicate g Symbol.blank ++ (ce :: ctl).reverse
        ++ Symbol.blank :: Symbol.blank :: cds.reverse), s ≠ Symbol.mark := by
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · rcases List.mem_append.1 h with h | h
        · rw [List.eq_of_mem_replicate h]; decide
        · exact hcertm s (List.mem_reverse.1 h)
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · rcases List.mem_cons.1 h with h | h
          · rw [h]; decide
          · exact hcdsm s (List.mem_reverse.1 h)
    have h := walkLeftToMark_run
      (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: cds.reverse)
      (List.replicate t Symbol.one ++ [Symbol.mark]) Symbol.blank []
      (by decide) hpre_mark_free
    -- reshape `left = pre ++ mark :: []`
    rw [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: cds.reverse) ++ Symbol.mark :: []
          = List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (cds.reverse ++ [Symbol.mark])
          from by simp] at h
    -- reshape the output right: pre.reverse ++ blank :: (1^t ++ [mark])
    rwa [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: cds.reverse).reverse
            ++ Symbol.blank :: (List.replicate t Symbol.one ++ [Symbol.mark])
          = cds ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
            ++ List.replicate t Symbol.one ++ [Symbol.mark])
          from by
            simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
              List.reverse_reverse]
            rw [List.replicate_succ']
            simp [List.append_assoc]] at h
  -- step b3: insert `zero`
  have hb3 : RunTo (padInsertStep Symbol.zero)
      ⟨[], Symbol.mark,
        cds ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
          ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨[], Symbol.mark,
        cds ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
          ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := padInsertStep_run Symbol.zero [] cds
      ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one)
      (by decide) hcdsb hcdsm hrestm
    rwa [show ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one) ++ [Symbol.mark]
          = (ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]
          from by simp [List.append_assoc]] at h
  -- step b4: insert `one`
  have hb4 : RunTo (padInsertStep Symbol.one)
      ⟨[], Symbol.mark,
        cds ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
          ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨[], Symbol.mark,
        cds ++ Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
          ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := padInsertStep_run Symbol.one [] (cds ++ [Symbol.zero])
      ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one)
      (by decide) hcds0b hcds0m hrestm
    rwa [show cds ++ [Symbol.zero] ++ Symbol.blank :: Symbol.blank :: (((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
            ++ List.replicate t Symbol.one) ++ [Symbol.mark])
          = cds ++ Symbol.zero :: Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
            ++ List.replicate t Symbol.one ++ [Symbol.mark]) from by simp [List.append_assoc],
        show cds ++ [Symbol.zero] ++ Symbol.one :: Symbol.blank :: Symbol.blank :: (((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
            ++ List.replicate t Symbol.one) ++ [Symbol.mark])
          = cds ++ Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
            ++ List.replicate t Symbol.one ++ [Symbol.mark]) from by simp [List.append_assoc]] at h
  -- relate `cds ++ [zero,one]` to `cds'`
  -- step b5: walk right over `cds' = cds ++ [zero,one]` to the 1st separator blank
  have hb5 : RunTo walkRightToBlank
      ⟨[], Symbol.mark,
        cds ++ Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
          ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨(cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark], Symbol.blank,
        Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
          ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToBlank_interior_run [] (cds ++ [Symbol.zero, Symbol.one])
      (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
        ++ List.replicate t Symbol.one ++ [Symbol.mark])) Symbol.mark (by decide) hcds01b
    rwa [show cds ++ [Symbol.zero, Symbol.one] ++ Symbol.blank :: (Symbol.blank :: ((ce :: ctl)
            ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = cds ++ Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: ((ce :: ctl)
            ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          from by simp [List.append_assoc],
        show (cds ++ [Symbol.zero, Symbol.one]).reverse ++ Symbol.mark :: []
          = (cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark] from by simp] at h
  -- step b6: skip the 2nd separator blank → cert[0] = ce
  have hb6 : RunTo walkRightToNonblank
      ⟨(cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark], Symbol.blank,
        Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
          ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨List.replicate 2 Symbol.blank ++ ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark]), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToNonblank_run ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark])
      1 ce (ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) hceb
    rwa [show List.replicate 1 Symbol.blank ++ [ce] ++ (ctl ++ List.replicate (g + 1) Symbol.blank
            ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
            ++ List.replicate t Symbol.one ++ [Symbol.mark]) from by simp [List.append_assoc]] at h
  -- step b7: walk right over `cert` to the leftmost gap blank
  have hb7 : RunTo walkRightToBlank
      ⟨List.replicate 2 Symbol.blank ++ ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark]), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark]),
        Symbol.blank,
        List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToBlank_interior_run
      (List.replicate 2 Symbol.blank ++ ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark]))
      ctl (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) ce hceb hctlb
    rwa [show ctl ++ Symbol.blank :: (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]
          from by rw [List.replicate_succ]; simp [List.append_assoc],
        show ctl.reverse ++ ce :: (List.replicate 2 Symbol.blank ++ ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark]))
          = (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark])
          from by simp [List.reverse_cons, List.append_assoc]] at h
  exact RunTo.seq hb1 (RunTo.seq hb2 (RunTo.seq hb3 (RunTo.seq hb4 (RunTo.seq hb5 (RunTo.seq hb6 (RunTo.seq hb7 h8))))))

/-- The right-pad invariant always has the head on a tally `one` (≠ the exit `mark`). -/
theorem padRInv_head_ne (cds cert : List Symbol) (g t : Nat) :
    (padRInv cds cert g t).head ≠ Symbol.mark := by
  show Symbol.one ≠ Symbol.mark; decide

/-- One right-pad body iteration, **inductive step**: `t+1` tally ones (head + `t`)
    → consume the head, insert a pad pair (`cds → cds ++ [zero,one]`, `g → g+1`),
    `t` ones remain. -/
theorem padRBody_step (cds : List Symbol) (ce : Symbol) (ctl : List Symbol) (g t : Nat)
    (hcdsb : ∀ s ∈ cds, s ≠ Symbol.blank) (hcdsm : ∀ s ∈ cds, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padRBody (padRInv cds (ce :: ctl) g (t + 1))
      (padRInv (cds ++ [Symbol.zero, Symbol.one]) (ce :: ctl) (g + 1) t) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark]))
    g Symbol.one (List.replicate t Symbol.one ++ [Symbol.mark]) (by decide)
  -- reshape the input right of `h8`: replicate g blank ++ [one] ++ (1^t ++ [mark]) = replicate g blank ++ 1^(t+1) ++ [mark]
  rw [show List.replicate g Symbol.blank ++ [Symbol.one] ++ (List.replicate t Symbol.one ++ [Symbol.mark])
        = List.replicate g Symbol.blank ++ List.replicate (t + 1) Symbol.one ++ [Symbol.mark]
        from by rw [List.replicate_succ]; simp [List.append_assoc]] at h8
  -- the output of h8 is exactly padRInv (cds++[zero,one]) (ce::ctl) (g+1) t
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark])), Symbol.one,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
      = padRInv (cds ++ [Symbol.zero, Symbol.one]) (ce :: ctl) (g + 1) t := by
    simp [padRInv, List.append_assoc]
  rw [hout] at h8
  exact padRBody_drive cds ce ctl g (t + 1) _ hcdsb hcdsm hceb hcem hctlb hctlm h8

/-- One right-pad body iteration, **last (exit)**: the final tally `one` (`t = 0`) is
    consumed; head lands on the boundary `mark` (the loop exits next). -/
theorem padRBody_last (cds : List Symbol) (ce : Symbol) (ctl : List Symbol) (g : Nat)
    (hcdsb : ∀ s ∈ cds, s ≠ Symbol.blank) (hcdsm : ∀ s ∈ cds, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padRBody (padRInv cds (ce :: ctl) g 0)
      (padRFin (cds ++ [Symbol.zero, Symbol.one]) (ce :: ctl) (g + 1)) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark]))
    g Symbol.mark [] (by decide)
  -- reshape input right of h8: replicate g blank ++ [mark] ++ [] = replicate g blank ++ 1^0 ++ [mark]
  rw [show List.replicate g Symbol.blank ++ [Symbol.mark] ++ ([] : List Symbol)
        = List.replicate g Symbol.blank ++ List.replicate 0 Symbol.one ++ [Symbol.mark]
        from by simp] at h8
  -- output of h8 is padRFin (cds++[zero,one]) (ce::ctl) (g+1)
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: ((cds ++ [Symbol.zero, Symbol.one]).reverse ++ [Symbol.mark])), Symbol.mark, []⟩ : Tape)
      = padRFin (cds ++ [Symbol.zero, Symbol.one]) (ce :: ctl) (g + 1) := by
    simp [padRFin, List.append_assoc]
  rw [hout] at h8
  exact padRBody_drive cds ce ctl g 0 _ hcdsb hcdsm hceb hcem hctlb hctlm h8

/-- The body, once started, never re-hits its start state reading `mark` (it starts
    with a `writeAndHalt blank`, so `seq_state_ne_start_after_one` applies). -/
theorem padRBody_noexit (t : Tape) (h_head : t.head ≠ Symbol.mark) (i : Nat) :
    ¬((steps padRBody ⟨MachineState.running padRBody.start, t⟩ i).state
        = MachineState.running padRBody.start ∧
      (steps padRBody ⟨MachineState.running padRBody.start, t⟩ i).tape.read = Symbol.mark) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact seq_state_ne_start_after_one (writeAndHalt Symbol.blank Direction.stay)
        (seq walkLeftToMark (seq (padInsertStep Symbol.zero)
          (seq (padInsertStep Symbol.one) (seq walkRightToBlank
            (seq walkRightToNonblank (seq walkRightToBlank walkRightToNonblank)))))) t
        (congrArg Config.state (step_writeAndHalt Symbol.blank Direction.stay t)) k hstate

/-- `padRBody_step` packaged for `loop_with_exit`. -/
theorem padRBody_running_step (cds : List Symbol) (ce : Symbol) (ctl : List Symbol) (g t : Nat)
    (hcdsb : ∀ s ∈ cds, s ≠ Symbol.blank) (hcdsm : ∀ s ∈ cds, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    ∃ N, steps padRBody
        ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g (t + 1)⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, padRInv (cds ++ [Symbol.zero, Symbol.one]) (ce :: ctl) (g + 1) t⟩
    ∧ (∀ i ≤ N, ∃ q, (steps padRBody
        ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g (t + 1)⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps padRBody
        ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g (t + 1)⟩ i).state
        = MachineState.running padRBody.start ∧
      (steps padRBody
        ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g (t + 1)⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := padRBody_step cds ce ctl g t hcdsb hcdsm hceb hcem hctlb hctlm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => padRBody_noexit _ (padRInv_head_ne cds (ce :: ctl) g (t + 1)) i⟩

/-- `padRBody_last` packaged for `loop_with_exit`. -/
theorem padRBody_running_last (cds : List Symbol) (ce : Symbol) (ctl : List Symbol) (g : Nat)
    (hcdsb : ∀ s ∈ cds, s ≠ Symbol.blank) (hcdsm : ∀ s ∈ cds, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    ∃ N, steps padRBody
        ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g 0⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, padRFin (cds ++ [Symbol.zero, Symbol.one]) (ce :: ctl) (g + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps padRBody
        ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g 0⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps padRBody
        ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g 0⟩ i).state
        = MachineState.running padRBody.start ∧
      (steps padRBody
        ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g 0⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := padRBody_last cds ce ctl g hcdsb hcdsm hceb hcem hctlb hctlm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => padRBody_noexit _ (padRInv_head_ne cds (ce :: ctl) g 0) i⟩

/-- **The right-pad loop runs to completion.** From `padRInv cds cert g t` (so `t + 1`
    tally `one`s remaining — the head one plus `t` more — and the gap is `g`, codes `cds`)
    the loop consumes all `t + 1` ones, inserting `t + 1` pad pairs (`cds → cds ++
    padCodesL (t + 1)`, `g → g + t + 1`) and exits on the boundary `mark`, reaching
    `padRFin (cds ++ padCodesL (t + 1)) cert (g + t + 1)`. By induction on `t`
    (one body iteration per tally `one`). Mirror of `padInsertLoop_run`. `cert` nonempty. -/
theorem padRLoop_run (cds cert : List Symbol) (g t : Nat)
    (hcdsb : ∀ s ∈ cds, s ≠ Symbol.blank) (hcdsm : ∀ s ∈ cds, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark)
    (hcert : cert ≠ []) :
    RunTo padRLoop (padRInv cds cert g t)
      (padRFin (cds ++ padCodesL (t + 1)) cert (g + t + 1)) := by
  obtain ⟨ce, ctl, rfl⟩ : ∃ a b, cert = a :: b := by
    cases cert with | nil => exact absurd rfl hcert | cons a b => exact ⟨a, b, rfl⟩
  have hceb : ce ≠ Symbol.blank := hcertb ce (by simp)
  have hcem : ce ≠ Symbol.mark := hcertm ce (by simp)
  have hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank := fun s hs => hcertb s (by simp [hs])
  have hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark := fun s hs => hcertm s (by simp [hs])
  show RunTo (loop_with_exit padRBody Symbol.mark) (padRInv cds (ce :: ctl) g t)
    (padRFin (cds ++ padCodesL (t + 1)) (ce :: ctl) (g + t + 1))
  induction t generalizing cds g with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padRBody_running_last cds ce ctl g hcdsb hcdsm hceb hcem hctlb hctlm
      -- rewrite the final tape: padRFin (cds++[zero,one]) (g+1) = padRFin (cds++padCodesL 1) (g+0+1)
      have hfin : padRFin (cds ++ [Symbol.zero, Symbol.one]) (ce :: ctl) (g + 1)
          = padRFin (cds ++ padCodesL (0 + 1)) (ce :: ctl) (g + 0 + 1) := by
        rw [show (0 : Nat) + 1 = 1 from rfl, padCodesL_succ, padCodesL]
        simp [padRFin]
      rw [hfin] at hcfg
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit padRBody Symbol.mark)
            ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g 0⟩ ((N' + 1) + 1)
          = ⟨MachineState.halted HaltState.accept, padRFin (cds ++ padCodesL (0 + 1)) (ce :: ctl) (g + 0 + 1)⟩
        rw [steps_add, loop_with_exit_runs_body_then_loops padRBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit padRBody Symbol.mark _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit padRBody Symbol.mark)
            ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g 0⟩ i).state
            = MachineState.running q
        exact loop_with_exit_running_single padRBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | succ t ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padRBody_running_step cds ce ctl g t hcdsb hcdsm hceb hcem hctlb hctlm
      have hcds'b : ∀ s ∈ cds ++ [Symbol.zero, Symbol.one], s ≠ Symbol.blank := by
        intro s hs; rcases List.mem_append.1 hs with h | h
        · exact hcdsb s h
        · rcases List.mem_cons.1 h with h | h
          · rw [h]; decide
          · rw [List.mem_singleton] at h; rw [h]; decide
      have hcds'm : ∀ s ∈ cds ++ [Symbol.zero, Symbol.one], s ≠ Symbol.mark := by
        intro s hs; rcases List.mem_append.1 hs with h | h
        · exact hcdsm s h
        · rcases List.mem_cons.1 h with h | h
          · rw [h]; decide
          · rw [List.mem_singleton] at h; rw [h]; decide
      obtain ⟨M, hMhalt, hMrun⟩ := ih (cds ++ [Symbol.zero, Symbol.one]) (g + 1) hcds'b hcds'm
      -- the ih's final tape rewrites to the target
      have hcdseq : (cds ++ [Symbol.zero, Symbol.one]) ++ padCodesL (t + 1)
          = cds ++ padCodesL (t + 1 + 1) := by
        rw [List.append_assoc, padCodesL_succ]; rfl
      have hgeq : (g + 1) + t + 1 = g + (t + 1) + 1 := by omega
      rw [hcdseq, hgeq] at hMhalt
      have h_iter : steps (loop_with_exit padRBody Symbol.mark)
          ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g (t + 1)⟩ (N' + 1)
          = ⟨MachineState.running padRBody.start, padRInv (cds ++ [Symbol.zero, Symbol.one]) (ce :: ctl) (g + 1) t⟩ := by
        rw [loop_with_exit_runs_body_then_loops padRBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + M, ?_, ?_⟩
      · show steps (loop_with_exit padRBody Symbol.mark)
            ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g (t + 1)⟩ ((N' + 1) + M)
          = ⟨MachineState.halted HaltState.accept, padRFin (cds ++ padCodesL (t + 1 + 1)) (ce :: ctl) (g + (t + 1) + 1)⟩
        rw [steps_add, h_iter]
        exact hMhalt
      · intro i hi
        show ∃ q, (steps (loop_with_exit padRBody Symbol.mark)
            ⟨MachineState.running padRBody.start, padRInv cds (ce :: ctl) g (t + 1)⟩ i).state
            = MachineState.running q
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · exact loop_with_exit_running_single padRBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          rw [steps_add, h_iter]; exact hMrun i' (by omega)

-- ============================================================================
-- padRConnect — the connector from `tallyCertM`'s output to `padRInv`'s entry.
-- `tallyCertM` leaves the head on the 2nd separator blank; `padRInv` wants the
-- head on the first tally `one`. The connector navigates: skip to cert[0]
-- (walkRightToNonblank), walk over the rest of cert to the leading blank
-- (walkRightToBlank), then skip the single leading blank to the first tally one.
-- ============================================================================

def padRConnect :=
  seq walkRightToNonblank (seq walkRightToBlank walkRightToNonblank)

/-- **The connector runs from `tallyCertM`'s output to `padRInv`'s entry.**
    Same tape content, head moved from the 2nd separator blank to the first
    tally `one`. -/
theorem padRConnect_run (c0 : Symbol) (cs cert : List Symbol)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcert : cert ≠ []) :
    RunTo padRConnect
      ⟨Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), Symbol.blank,
        cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark])⟩
      (padRInv (c0 :: cs) cert 1 (cert.length - 1)) := by
  obtain ⟨ce, ctl, rfl⟩ : ∃ a b, cert = a :: b := by
    cases cert with | nil => exact absurd rfl hcert | cons a b => exact ⟨a, b, rfl⟩
  have hceb : ce ≠ Symbol.blank := hcertb ce (by simp)
  have hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank := fun s hs => hcertb s (by simp [hs])
  -- abbreviation for the (fixed) right-of-cert region
  -- (ce::ctl).length = ctl.length + 1, so the tally is 1^(ctl.length+1) = one :: 1^ctl.length.
  have hlen : (ce :: ctl).length = ctl.length + 1 := by simp
  have hlensub : (ce :: ctl).length - 1 = ctl.length := by simp
  -- step 1: walk right to cert[0] = ce
  have s1 : RunTo walkRightToNonblank
      ⟨Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), Symbol.blank,
        (ce :: ctl) ++ Symbol.blank ::
          (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark])⟩
      ⟨Symbol.blank :: (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark])), ce,
        ctl ++ Symbol.blank ::
          (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToNonblank_run (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]))
      0 ce (ctl ++ Symbol.blank ::
        (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark])) hceb
    simpa [List.replicate] using h
  -- step 2: walk over the rest of cert (ctl) to the leading blank after cert
  have s2 : RunTo walkRightToBlank
      ⟨Symbol.blank :: (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark])), ce,
        ctl ++ Symbol.blank ::
          (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark])⟩
      ⟨ctl.reverse ++ ce :: (Symbol.blank :: (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]))),
        Symbol.blank,
        List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark]⟩ :=
    walkRightToBlank_interior_run
      (Symbol.blank :: (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]))) ctl
      (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark]) ce hceb hctlb
  -- step 3: skip the single leading blank to the first tally one
  have s3 : RunTo walkRightToNonblank
      ⟨ctl.reverse ++ ce :: (Symbol.blank :: (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]))),
        Symbol.blank,
        List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark]⟩
      ⟨Symbol.blank :: (ctl.reverse ++ ce ::
          (Symbol.blank :: (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark])))),
        Symbol.one,
        List.replicate ctl.length Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToNonblank_run
      (ctl.reverse ++ ce :: (Symbol.blank :: (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]))))
      0 Symbol.one (List.replicate ctl.length Symbol.one ++ [Symbol.mark]) (by decide)
    rw [show List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark]
          = List.replicate 0 Symbol.blank ++ [Symbol.one] ++
              (List.replicate ctl.length Symbol.one ++ [Symbol.mark]) from by
            rw [hlen]; simp [List.replicate_succ]]
    simpa [List.replicate] using h
  -- assemble and identify the final tape with padRInv
  have hgoal : (⟨Symbol.blank :: (ctl.reverse ++ ce ::
          (Symbol.blank :: (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark])))),
        Symbol.one,
        List.replicate ctl.length Symbol.one ++ [Symbol.mark]⟩ : Tape)
      = padRInv (c0 :: cs) (ce :: ctl) 1 ((ce :: ctl).length - 1) := by
    rw [hlensub]
    simp [padRInv, List.replicate, List.reverse_cons]
  show RunTo padRConnect
      ⟨Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), Symbol.blank,
        (ce :: ctl) ++ Symbol.blank ::
          (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark])⟩
      (padRInv (c0 :: cs) (ce :: ctl) 1 ((ce :: ctl).length - 1))
  rw [← hgoal]
  exact RunTo.seq s1 (RunTo.seq s2 s3)

-- ============================================================================
-- runtimePadR — the full right-pad machine: tally the cert length into a unary
-- counter to the right (tallyCertM), reposition the head onto the first tally
-- one (padRConnect), then run the right-pad loop (padRLoop), inserting
-- `padCodesL cert.length` pad pairs after the codes.
-- ============================================================================

def runtimePadR := seq tallyCertM (seq padRConnect padRLoop)

/-- **The full right-pad machine runs to completion.** From the initial layout
    `⟨[], mark, codes ++ blank::blank::cert⟩` (head on the flag `mark`, codes
    `c0::cs`, then a 2-blank separator, then the cert), it tallies the cert
    length, repositions, and runs the pad loop, ending at
    `padRFin (codes ++ padCodesL cert.length) cert (cert.length + 1)` — i.e. the
    right pad inserted `padCodesL cert.length` pad-pairs after the codes. -/
theorem runtimePadR_run (c0 : Symbol) (cs cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hc0b : c0 ≠ Symbol.blank) (hcsb : ∀ s ∈ cs, s ≠ Symbol.blank)
    (hc0m : c0 ≠ Symbol.mark) (hcsm : ∀ s ∈ cs, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunTo runtimePadR ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩
      (padRFin ((c0 :: cs) ++ padCodesL cert.length) cert (cert.length + 1)) := by
  -- cert is nonempty
  have hcert : cert ≠ [] := by
    intro h; rw [h] at hcr; simp at hcr
  -- cert nonmark: each cell is a bit (zero/one), both ≠ mark
  have hcertm : ∀ s ∈ cert, s ≠ Symbol.mark := by
    intro s hs; rcases hcertbit s hs with h | h <;> rw [h] <;> decide
  -- codes nonblank / nonmark
  have hcdsb : ∀ s ∈ (c0 :: cs), s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hc0b
    · exact hcsb s h
  have hcdsm : ∀ s ∈ (c0 :: cs), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hc0m
    · exact hcsm s h
  -- the three pieces
  have h1 := tallyCertM_run c0 cs cert cur cur' w hcr hc0b hcsb hcertb hcertbit
  have h2 := padRConnect_run c0 cs cert hcertb hcert
  have h3 := padRLoop_run (c0 :: cs) cert 1 (cert.length - 1) hcdsb hcdsm hcertb hcertm hcert
  -- rewrite h3's final tape into the target form
  have hlen1 : cert.length - 1 + 1 = cert.length := by
    rcases cert with _ | ⟨a, b⟩
    · exact absurd rfl hcert
    · simp
  have hgsum : 1 + (cert.length - 1) + 1 = cert.length + 1 := by
    rw [show 1 + (cert.length - 1) = cert.length - 1 + 1 from by omega, hlen1]
  rw [hlen1, hgsum] at h3
  exact RunTo.seq h1 (RunTo.seq h2 h3)

-- ============================================================================
-- padLLoop — the LEFT-pad loop. Mirror of `padRLoop`, but inserts `[zero,one]`
-- pad pairs to the LEFT of the flag, consuming a unary tally lying to the RIGHT
-- (past the cert + a leading-blank gap, terminated by a boundary `mark`).
-- Layout (see `padLInv`): head on the leftmost remaining tally `one`; to its left
-- (nearest-first): `g` gap blanks, `cert.reverse`, a 2-blank separator,
-- `codes.reverse`, the flag `mark`, then `(padCodesL k).reverse` (the pad cells
-- left of the flag). To the right: `t` more tally ones then the boundary `mark`.
-- ============================================================================

/-- **Boundary variant of `padLeftStep_run`.** From `⟨[blank], h, R⟩` (one boundary
    blank to the left), `padLeftStep` prepends `[zero,one]` before `h` with head at
    far-left (`left = []`) — SAME OUTPUT as `padLeftStep_run`; the boundary blank is
    absorbed. -/
theorem padLeftStepB_run (h : Symbol) (R : List Symbol) :
    RunTo padLeftStep ⟨[Symbol.blank], h, R⟩ ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ := by
  have sa : RunTo moveLeftOnce ⟨[Symbol.blank], h, R⟩ ⟨[], Symbol.blank, h :: R⟩ := by
    have hh := RunTo.ofStep moveLeftOnce (step_moveLeftOnce ⟨[Symbol.blank], h, R⟩)
    rwa [show (⟨[Symbol.blank], h, R⟩ : Tape).moveLeft = ⟨[], Symbol.blank, h :: R⟩
      from by simp [Tape.moveLeft]] at hh
  have sb : RunTo (writeAndHalt Symbol.one Direction.stay) ⟨[], Symbol.blank, h :: R⟩
      ⟨[], Symbol.one, h :: R⟩ := by
    have hh := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay ⟨[], Symbol.blank, h :: R⟩)
    rwa [show applyMove ((⟨[], Symbol.blank, h :: R⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨[], Symbol.one, h :: R⟩ from by simp [Tape.write, applyMove]] at hh
  have sc : RunTo moveLeftOnce ⟨[], Symbol.one, h :: R⟩ ⟨[], Symbol.blank, Symbol.one :: h :: R⟩ := by
    have hh := RunTo.ofStep moveLeftOnce (step_moveLeftOnce ⟨[], Symbol.one, h :: R⟩)
    rwa [show (⟨[], Symbol.one, h :: R⟩ : Tape).moveLeft = ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
      from by simp [Tape.moveLeft]] at hh
  have sd : RunTo (writeAndHalt Symbol.zero Direction.stay) ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
      ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ := by
    have hh := RunTo.ofStep (writeAndHalt Symbol.zero Direction.stay)
      (step_writeAndHalt Symbol.zero Direction.stay ⟨[], Symbol.blank, Symbol.one :: h :: R⟩)
    rwa [show applyMove ((⟨[], Symbol.blank, Symbol.one :: h :: R⟩ : Tape).write Symbol.zero) Direction.stay
        = ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ from by simp [Tape.write, applyMove]] at hh
  exact RunTo.seq sa (RunTo.seq sb (RunTo.seq sc sd))

/-- The LEFT-pad body. Per iteration (with `k ≥ 1` pad cells already left of the
    flag): consume the head tally `one` (b1), walk left to the flag (b2), step onto
    the pad cells and walk to the far-left boundary then back onto the leftmost pad
    cell (b3=moveLeft·walkLeftToBlank·moveRight), prepend a `[zero,one]` pair (b4),
    then navigate back right across the new pad cells + flag + codes + separator +
    cert + gap to the next tally `one` (b5–b9). -/
def padLBody :=
  seq (writeAndHalt Symbol.blank Direction.stay)
    (seq walkLeftToMark
      (seq moveLeftOnce
        (seq walkLeftToBlank
          (seq moveRightOnce
            (seq padLeftStep
              (seq walkRightToMark
                (seq walkRightToBlank
                  (seq walkRightToNonblank
                    (seq walkRightToBlank walkRightToNonblank)))))))))

def padLLoop := loop_with_exit padLBody Symbol.mark

def padLInv (codes cert : List Symbol) (k g t : Nat) : Tape :=
  ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
      (codes.reverse ++ Symbol.mark :: (padCodesL k).reverse),
   Symbol.one,
   List.replicate t Symbol.one ++ [Symbol.mark]⟩

def padLFin (codes cert : List Symbol) (k g : Nat) : Tape :=
  ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
      (codes.reverse ++ Symbol.mark :: (padCodesL k).reverse),
   Symbol.mark,
   []⟩

/-- **One left-pad body iteration, generic in the final walk `h8`** (with `k' + 1`
    pad cells already present, i.e. `k ≥ 1`). Steps b1–b9 (consume the head tally
    `one`, walk left to the flag, go to the far-left boundary, prepend a `[zero,one]`
    pad pair — `padCodesL (k'+1) → padCodesL (k'+2)` — and walk back right over the
    new pad cells / flag / codes / separator / cert to the leftmost gap blank) are
    shared; the caller supplies the final `walkRightToNonblank` run `h8`. -/
theorem padLBody_drive (codes : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (k' g t : Nat) (tF : Tape)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunTo walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF) :
    RunTo padLBody (padLInv codes (ce :: ctl) (k' + 1) g t) tF := by
  -- nonmark / nonblank facts for cert
  have hcertm : ∀ s ∈ (ce :: ctl), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hcem
    · exact hctlm s h
  have hcertb : ∀ s ∈ (ce :: ctl), s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hceb
    · exact hctlb s h
  -- pad cells (the prefix `padCodesL (k'+1)` left of the flag) are nonblank/nonmark
  have hpcb : ∀ s ∈ padCodesL (k' + 1), s ≠ Symbol.blank := by
    intro s hs heq; exact flatMap_code_ne_blank _ (heq ▸ hs)
  have hpcm : ∀ s ∈ padCodesL (k' + 1), s ≠ Symbol.mark := by
    intro s hs heq; exact flatMap_code_ne_mark _ (heq ▸ hs)
  -- abbreviation: padCodesL (k'+1) = zero :: one :: padCodesL k'
  have hpc_eq : padCodesL (k' + 1) = Symbol.zero :: Symbol.one :: padCodesL k' := padCodesL_succ k'
  -- `R2` = the right region beyond the flag after b2.
  -- step b1: consume the head tally `one`.
  have hb1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      (padLInv codes (ce :: ctl) (k' + 1) g t)
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay (padLInv codes (ce :: ctl) (k' + 1) g t))
    rwa [show applyMove ((padLInv codes (ce :: ctl) (k' + 1) g t).write Symbol.blank) Direction.stay
        = (⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse),
            Symbol.blank, List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
        from by simp [padLInv, Tape.write, applyMove]] at h
  -- step b2: walk left to the flag `mark`. The left list is
  -- `pre ++ mark :: (padCodesL (k'+1)).reverse` with
  -- `pre = replicate g blank ++ cert.reverse ++ blank::blank::codes.reverse`.
  have hpre_mark_free : ∀ s ∈ (List.replicate g Symbol.blank ++ (ce :: ctl).reverse
      ++ Symbol.blank :: Symbol.blank :: codes.reverse), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rcases List.mem_append.1 h with h | h
      · rw [List.eq_of_mem_replicate h]; decide
      · exact hcertm s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; decide
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · exact hcodesm s (List.mem_reverse.1 h)
  have hb2 : RunTo walkLeftToMark
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkLeftToMark_run
      (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
      (List.replicate t Symbol.one ++ [Symbol.mark]) Symbol.blank ((padCodesL (k' + 1)).reverse)
      (by decide) hpre_mark_free
    rw [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
            ++ Symbol.mark :: (padCodesL (k' + 1)).reverse
          = List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse)
          from by simp] at h
    rwa [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse).reverse
            ++ Symbol.blank :: (List.replicate t Symbol.one ++ [Symbol.mark])
          = codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          from by
            simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
              List.reverse_reverse]
            rw [List.replicate_succ']
            simp [List.append_assoc]] at h
  -- step b3a: move left onto the leftmost pad cell.
  -- (padCodesL (k'+1)).reverse = p0 :: prest (nonempty since k'+1 ≥ 1).
  obtain ⟨p0, prest, hprev⟩ : ∃ a b, (padCodesL (k' + 1)).reverse = a :: b := by
    cases h : (padCodesL (k' + 1)).reverse with
    | nil =>
        exfalso
        have : padCodesL (k' + 1) = [] := by
          rw [← List.reverse_reverse (padCodesL (k' + 1)), h]; rfl
        rw [hpc_eq] at this; simp at this
    | cons a b => exact ⟨a, b, rfl⟩
  have hp0b : p0 ≠ Symbol.blank := hpcb p0 (by rw [← List.mem_reverse, hprev]; simp)
  have hprestb : ∀ s ∈ prest, s ≠ Symbol.blank :=
    fun s hs => hpcb s (by rw [← List.mem_reverse, hprev]; exact List.mem_cons_of_mem p0 hs)
  -- the region beyond the flag
  have hb3a : RunTo moveLeftOnce
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨prest, p0, Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ := by
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩)
    rwa [show (⟨(padCodesL (k' + 1)).reverse, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ : Tape).moveLeft
          = ⟨prest, p0, Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
          from by rw [Tape.moveLeft, hprev]] at h
  -- step b3b: walk left over the rest of the pad cells to the far-left boundary.
  have hb3b : RunTo walkLeftToBlank
      ⟨prest, p0, Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ := by
    have h := walkLeftToBlank_run prest
      (Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])))
      p0 hp0b hprestb
    rwa [show prest.reverse ++ [p0] = padCodesL (k' + 1) from by
          rw [show prest.reverse ++ [p0] = (p0 :: prest).reverse from by simp,
            ← hprev, List.reverse_reverse]] at h
  -- step b3c: move right onto the leftmost pad cell (`zero`), leaving one boundary blank.
  -- padCodesL (k'+1) = zero :: (one :: padCodesL k')
  have hb3c : RunTo moveRightOnce
      ⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨[Symbol.blank], Symbol.zero, (Symbol.one :: padCodesL k') ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩)
    rwa [show (⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ : Tape).moveRight
          = ⟨[Symbol.blank], Symbol.zero, (Symbol.one :: padCodesL k') ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
          from by rw [hpc_eq]; simp only [Tape.moveRight, List.cons_append]] at h
  -- step b4: prepend a new `[zero,one]` pad pair (boundary variant).
  have hb4 : RunTo padLeftStep
      ⟨[Symbol.blank], Symbol.zero, (Symbol.one :: padCodesL k') ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨[], Symbol.zero, Symbol.one :: Symbol.zero :: (Symbol.one :: padCodesL k') ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ :=
    padLeftStepB_run Symbol.zero ((Symbol.one :: padCodesL k') ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])))
  -- step b5: walk right over the pad cells `one :: zero :: one :: padCodesL k' = (padCodesL (k'+2)).tail`
  -- back to the flag `mark`.
  have hpc2_eq : padCodesL (k' + 2) = Symbol.zero :: Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k' := by
    rw [show k' + 2 = (k' + 1) + 1 from rfl, padCodesL_succ, hpc_eq]
  have hb5pre_m : ∀ s ∈ (Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k'), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.1 hs with h | h
    · rw [h]; decide
    rcases List.mem_cons.1 h with h | h
    · rw [h]; decide
    rcases List.mem_cons.1 h with h | h
    · rw [h]; decide
    · have : s ∈ padCodesL (k' + 1) := by rw [hpc_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      exact hpcm s this
  have hb5 : RunTo walkRightToMark
      ⟨[], Symbol.zero, Symbol.one :: Symbol.zero :: (Symbol.one :: padCodesL k') ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨(padCodesL (k' + 2)).reverse, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToMark_run [] (Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k') Symbol.zero
      (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      (by decide) hb5pre_m
    rw [show Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k' ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = Symbol.one :: Symbol.zero :: (Symbol.one :: padCodesL k') ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          from rfl] at h
    rwa [show (Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k').reverse ++ Symbol.zero :: []
          = (padCodesL (k' + 2)).reverse from by rw [hpc2_eq]; simp] at h
  -- step b6: walk right over the flag (head=mark) and `codes` to the first separator blank.
  have hb6 : RunTo walkRightToBlank
      ⟨(padCodesL (k' + 2)).reverse, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToBlank_interior_run ((padCodesL (k' + 2)).reverse) codes
      (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      Symbol.mark (by decide) hcodesb
    rwa [show codes ++ Symbol.blank :: (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = codes ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from rfl] at h
  -- step b7: skip the 2nd separator blank → cert[0] = ce.
  have hb7 : RunTo walkRightToNonblank
      ⟨codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨List.replicate 2 Symbol.blank ++ (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToNonblank_run (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)
      1 ce (ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) hceb
    rwa [show List.replicate 1 Symbol.blank ++ [ce] ++ (ctl ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from by simp [List.append_assoc]] at h
  -- step b8: walk right over `cert` to the leftmost gap blank.
  have hb8 : RunTo walkRightToBlank
      ⟨List.replicate 2 Symbol.blank ++ (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse),
        Symbol.blank,
        List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToBlank_interior_run
      (List.replicate 2 Symbol.blank ++ (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
      ctl (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) ce hceb hctlb
    rwa [show ctl ++ Symbol.blank :: (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]
          from by rw [List.replicate_succ]; simp [List.append_assoc],
        show ctl.reverse ++ ce :: (List.replicate 2 Symbol.blank ++ (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
          = (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)
          from by simp [List.reverse_cons, List.append_assoc]] at h
  -- assemble: b1·b2·b3a·b3b·b3c·b4·b5·b6·b7·b8·h8
  exact RunTo.seq hb1 (RunTo.seq hb2 (RunTo.seq hb3a (RunTo.seq hb3b (RunTo.seq hb3c
    (RunTo.seq hb4 (RunTo.seq hb5 (RunTo.seq hb6 (RunTo.seq hb7 (RunTo.seq hb8 h8)))))))))

/-- The left-pad invariant always has the head on a tally `one` (≠ the exit `mark`). -/
theorem padLInv_head_ne (codes cert : List Symbol) (k g t : Nat) :
    (padLInv codes cert k g t).head ≠ Symbol.mark := by
  show Symbol.one ≠ Symbol.mark; decide

/-- One left-pad body iteration, **inductive step**: `t+1` extra tally ones → consume
    the head, insert a pad pair (`k → k+1`, `g → g+1`), `t` extra ones remain. -/
theorem padLBody_step (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padLBody (padLInv codes (ce :: ctl) (k' + 1) g (t + 1))
      (padLInv codes (ce :: ctl) (k' + 2) (g + 1) t) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
    g Symbol.one (List.replicate t Symbol.one ++ [Symbol.mark]) (by decide)
  rw [show List.replicate g Symbol.blank ++ [Symbol.one] ++ (List.replicate t Symbol.one ++ [Symbol.mark])
        = List.replicate g Symbol.blank ++ List.replicate (t + 1) Symbol.one ++ [Symbol.mark]
        from by rw [List.replicate_succ]; simp [List.append_assoc]] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)), Symbol.one,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
      = padLInv codes (ce :: ctl) (k' + 2) (g + 1) t := by
    simp [padLInv, List.append_assoc]
  rw [hout] at h8
  exact padLBody_drive codes ce ctl k' g (t + 1) _ hcodesb hcodesm hceb hcem hctlb hctlm h8

/-- One left-pad body iteration, **last (exit)**: the final extra tally `one` (`t = 0`)
    is consumed; head lands on the boundary `mark` (the loop exits next). -/
theorem padLBody_last (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padLBody (padLInv codes (ce :: ctl) (k' + 1) g 0)
      (padLFin codes (ce :: ctl) (k' + 2) (g + 1)) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
    g Symbol.mark [] (by decide)
  rw [show List.replicate g Symbol.blank ++ [Symbol.mark] ++ ([] : List Symbol)
        = List.replicate g Symbol.blank ++ List.replicate 0 Symbol.one ++ [Symbol.mark]
        from by simp] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: (codes.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)), Symbol.mark, []⟩ : Tape)
      = padLFin codes (ce :: ctl) (k' + 2) (g + 1) := by
    simp [padLFin, List.append_assoc]
  rw [hout] at h8
  exact padLBody_drive codes ce ctl k' g 0 _ hcodesb hcodesm hceb hcem hctlb hctlm h8

/-- The body, once started, never re-hits its start state reading `mark` (it starts
    with a `writeAndHalt blank`, so `seq_state_ne_start_after_one` applies). -/
theorem padLBody_noexit (t : Tape) (h_head : t.head ≠ Symbol.mark) (i : Nat) :
    ¬((steps padLBody ⟨MachineState.running padLBody.start, t⟩ i).state
        = MachineState.running padLBody.start ∧
      (steps padLBody ⟨MachineState.running padLBody.start, t⟩ i).tape.read = Symbol.mark) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact seq_state_ne_start_after_one (writeAndHalt Symbol.blank Direction.stay)
        (seq walkLeftToMark (seq moveLeftOnce (seq walkLeftToBlank (seq moveRightOnce
          (seq padLeftStep (seq walkRightToMark (seq walkRightToBlank (seq walkRightToNonblank
            (seq walkRightToBlank walkRightToNonblank))))))))) t
        (congrArg Config.state (step_writeAndHalt Symbol.blank Direction.stay t)) k hstate

/-- `padLBody_step` packaged for `loop_with_exit`. -/
theorem padLBody_running_step (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    ∃ N, steps padLBody
        ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, padLInv codes (ce :: ctl) (k' + 2) (g + 1) t⟩
    ∧ (∀ i ≤ N, ∃ q, (steps padLBody
        ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps padLBody
        ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ i).state
        = MachineState.running padLBody.start ∧
      (steps padLBody
        ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := padLBody_step codes ce ctl k' g t hcodesb hcodesm hceb hcem hctlb hctlm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => padLBody_noexit _ (padLInv_head_ne codes (ce :: ctl) (k' + 1) g (t + 1)) i⟩

/-- `padLBody_last` packaged for `loop_with_exit`. -/
theorem padLBody_running_last (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    ∃ N, steps padLBody
        ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g 0⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, padLFin codes (ce :: ctl) (k' + 2) (g + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps padLBody
        ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g 0⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps padLBody
        ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g 0⟩ i).state
        = MachineState.running padLBody.start ∧
      (steps padLBody
        ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g 0⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := padLBody_last codes ce ctl k' g hcodesb hcodesm hceb hcem hctlb hctlm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => padLBody_noexit _ (padLInv_head_ne codes (ce :: ctl) (k' + 1) g 0) i⟩

/-- **The left-pad loop runs to completion.** From `padLInv codes cert (k'+1) g t`
    (head one + `t` extra tally ones, `k'+1` pad cells, gap `g`) the loop consumes
    all `t + 1` ones, inserting `t + 1` pad pairs (`k'+1 → k'+t+2`, `g → g+t+1`) and
    exits on the boundary `mark`, reaching `padLFin codes cert (k'+t+2) (g+t+1)`. By
    induction on `t`. Mirror of `padRLoop_run`. `cert` nonempty. -/
theorem padLLoop_run (codes cert : List Symbol) (k' g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark)
    (hcert : cert ≠ []) :
    RunTo padLLoop (padLInv codes cert (k' + 1) g t)
      (padLFin codes cert (k' + t + 2) (g + t + 1)) := by
  obtain ⟨ce, ctl, rfl⟩ : ∃ a b, cert = a :: b := by
    cases cert with | nil => exact absurd rfl hcert | cons a b => exact ⟨a, b, rfl⟩
  have hceb : ce ≠ Symbol.blank := hcertb ce (by simp)
  have hcem : ce ≠ Symbol.mark := hcertm ce (by simp)
  have hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank := fun s hs => hcertb s (by simp [hs])
  have hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark := fun s hs => hcertm s (by simp [hs])
  show RunTo (loop_with_exit padLBody Symbol.mark) (padLInv codes (ce :: ctl) (k' + 1) g t)
    (padLFin codes (ce :: ctl) (k' + t + 2) (g + t + 1))
  induction t generalizing k' g with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padLBody_running_last codes ce ctl k' g hcodesb hcodesm hceb hcem hctlb hctlm
      have hfin : padLFin codes (ce :: ctl) (k' + 2) (g + 1)
          = padLFin codes (ce :: ctl) (k' + 0 + 2) (g + 0 + 1) := by
        rw [show k' + 0 = k' from rfl, show g + 0 = g from rfl]
      rw [hfin] at hcfg
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit padLBody Symbol.mark)
            ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g 0⟩ ((N' + 1) + 1)
          = ⟨MachineState.halted HaltState.accept, padLFin codes (ce :: ctl) (k' + 0 + 2) (g + 0 + 1)⟩
        rw [steps_add, loop_with_exit_runs_body_then_loops padLBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit padLBody Symbol.mark _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit padLBody Symbol.mark)
            ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g 0⟩ i).state
            = MachineState.running q
        exact loop_with_exit_running_single padLBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | succ t ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padLBody_running_step codes ce ctl k' g t hcodesb hcodesm hceb hcem hctlb hctlm
      obtain ⟨M, hMhalt, hMrun⟩ := ih (k' + 1) (g + 1)
      -- the ih's final tape rewrites to the target
      have hkeq : (k' + 1) + t + 2 = k' + (t + 1) + 2 := by omega
      have hgeq : (g + 1) + t + 1 = g + (t + 1) + 1 := by omega
      rw [hkeq, hgeq] at hMhalt
      have h_iter : steps (loop_with_exit padLBody Symbol.mark)
          ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ (N' + 1)
          = ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 2) (g + 1) t⟩ := by
        rw [loop_with_exit_runs_body_then_loops padLBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      -- ih is stated for `padLInv ... ((k'+1)+1) ...` = `padLInv ... (k'+2) ...`
      have hMhalt' : steps (loop_with_exit padLBody Symbol.mark)
          ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 2) (g + 1) t⟩ M
          = ⟨MachineState.halted HaltState.accept, padLFin codes (ce :: ctl) (k' + (t + 1) + 2) (g + (t + 1) + 1)⟩ := by
        rw [show k' + 2 = (k' + 1) + 1 from rfl]; exact hMhalt
      refine ⟨(N' + 1) + M, ?_, ?_⟩
      · show steps (loop_with_exit padLBody Symbol.mark)
            ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ ((N' + 1) + M)
          = ⟨MachineState.halted HaltState.accept, padLFin codes (ce :: ctl) (k' + (t + 1) + 2) (g + (t + 1) + 1)⟩
        rw [steps_add, h_iter]
        exact hMhalt'
      · intro i hi
        show ∃ q, (steps (loop_with_exit padLBody Symbol.mark)
            ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ i).state
            = MachineState.running q
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · exact loop_with_exit_running_single padLBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          rw [steps_add, h_iter]
          have hMrun' : ∃ q, (steps (loop_with_exit padLBody Symbol.mark)
              ⟨MachineState.running padLBody.start, padLInv codes (ce :: ctl) (k' + 2) (g + 1) t⟩ i').state
              = MachineState.running q := by
            rw [show k' + 2 = (k' + 1) + 1 from rfl]; exact hMrun i' (by omega)
          exact hMrun'

-- ============================================================================
-- The k=0 first iteration (preamble body). At `k = 0` there are no pad cells yet,
-- so we use the committed `padLeftStep_run` (left = []) directly: after walking left
-- to the flag (head ON the flag, left = []), `padLeftStep` prepends `[zero,one]`
-- BEFORE the flag, then we walk right back to the flag and continue as the regular
-- body. Mirrors `padLBody` but omits the moveLeft·walkLeftToBlank·moveRight detour.
-- ============================================================================

def padLBody0 :=
  seq (writeAndHalt Symbol.blank Direction.stay)
    (seq walkLeftToMark
      (seq padLeftStep
        (seq walkRightToMark
          (seq walkRightToBlank
            (seq walkRightToNonblank
              (seq walkRightToBlank walkRightToNonblank))))))

/-- **One k=0 left-pad body iteration, generic in the final walk `h8`.** From
    `padLInv codes (ce::ctl) 0 g t` (no pad cells), consume the head tally `one`,
    prepend the first `[zero,one]` pad pair (`padCodesL 0 → padCodesL 1`), and walk
    back right to the leftmost gap blank. -/
theorem padLBody0_drive (codes : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (g t : Nat) (tF : Tape)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunTo walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF) :
    RunTo padLBody0 (padLInv codes (ce :: ctl) 0 g t) tF := by
  have hcertm : ∀ s ∈ (ce :: ctl), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hcem
    · exact hctlm s h
  -- step b1: consume the head tally `one`.
  have hb1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      (padLInv codes (ce :: ctl) 0 g t)
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: (padCodesL 0).reverse),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay (padLInv codes (ce :: ctl) 0 g t))
    rwa [show applyMove ((padLInv codes (ce :: ctl) 0 g t).write Symbol.blank) Direction.stay
        = (⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: (padCodesL 0).reverse),
            Symbol.blank, List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
        from by simp [padLInv, Tape.write, applyMove]] at h
  -- step b2: walk left to the flag. (padCodesL 0).reverse = [].
  have hpre_mark_free : ∀ s ∈ (List.replicate g Symbol.blank ++ (ce :: ctl).reverse
      ++ Symbol.blank :: Symbol.blank :: codes.reverse), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rcases List.mem_append.1 h with h | h
      · rw [List.eq_of_mem_replicate h]; decide
      · exact hcertm s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; decide
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · exact hcodesm s (List.mem_reverse.1 h)
  have hb2 : RunTo walkLeftToMark
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: (padCodesL 0).reverse),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨[], Symbol.mark,
        codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkLeftToMark_run
      (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
      (List.replicate t Symbol.one ++ [Symbol.mark]) Symbol.blank []
      (by decide) hpre_mark_free
    rw [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
            ++ Symbol.mark :: ([] : List Symbol)
          = List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: (padCodesL 0).reverse)
          from by simp [padCodesL]] at h
    rwa [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse).reverse
            ++ Symbol.blank :: (List.replicate t Symbol.one ++ [Symbol.mark])
          = codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          from by
            simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
              List.reverse_reverse]
            rw [List.replicate_succ']
            simp [List.append_assoc]] at h
  -- step b3: prepend the first pad pair (head ON the flag, left = []).
  have hb3 : RunTo padLeftStep
      ⟨[], Symbol.mark,
        codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨[], Symbol.zero, Symbol.one :: Symbol.mark ::
        (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ :=
    padLeftStep_run Symbol.mark (codes ++ Symbol.blank :: Symbol.blank ::
      ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
  -- step b4: walk right over the new pad cell `one` to the flag.
  have hb4 : RunTo walkRightToMark
      ⟨[], Symbol.zero, Symbol.one :: Symbol.mark ::
        (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨(padCodesL 1).reverse, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToMark_run [] [Symbol.one] Symbol.zero
      (codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      (by decide) (by intro s hs; rw [List.mem_singleton] at hs; rw [hs]; decide)
    rw [show [Symbol.one] ++ Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = Symbol.one :: Symbol.mark :: (codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          from rfl] at h
    rwa [show [Symbol.one].reverse ++ Symbol.zero :: ([] : List Symbol) = (padCodesL 1).reverse
          from by rw [show (1 : Nat) = 0 + 1 from rfl, padCodesL_succ, padCodesL]; simp] at h
  -- step b5: walk right over the flag + codes to the first separator blank.
  have hb5 : RunTo walkRightToBlank
      ⟨(padCodesL 1).reverse, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToBlank_interior_run ((padCodesL 1).reverse) codes
      (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      Symbol.mark (by decide) hcodesb
    rwa [show codes ++ Symbol.blank :: (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = codes ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from rfl] at h
  -- step b6: skip the 2nd separator blank → cert[0] = ce.
  have hb6 : RunTo walkRightToNonblank
      ⟨codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨List.replicate 2 Symbol.blank ++ (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToNonblank_run (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse)
      1 ce (ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) hceb
    rwa [show List.replicate 1 Symbol.blank ++ [ce] ++ (ctl ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from by simp [List.append_assoc]] at h
  -- step b7: walk right over `cert` to the leftmost gap blank.
  have hb7 : RunTo walkRightToBlank
      ⟨List.replicate 2 Symbol.blank ++ (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse),
        Symbol.blank,
        List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToBlank_interior_run
      (List.replicate 2 Symbol.blank ++ (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse))
      ctl (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) ce hceb hctlb
    rwa [show ctl ++ Symbol.blank :: (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]
          from by rw [List.replicate_succ]; simp [List.append_assoc],
        show ctl.reverse ++ ce :: (List.replicate 2 Symbol.blank ++ (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse))
          = (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse)
          from by simp [List.reverse_cons, List.append_assoc]] at h
  exact RunTo.seq hb1 (RunTo.seq hb2 (RunTo.seq hb3 (RunTo.seq hb4 (RunTo.seq hb5
    (RunTo.seq hb6 (RunTo.seq hb7 h8))))))

/-- k=0 body, **inductive step**. -/
theorem padLBody0_step (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padLBody0 (padLInv codes (ce :: ctl) 0 g (t + 1))
      (padLInv codes (ce :: ctl) 1 (g + 1) t) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse))
    g Symbol.one (List.replicate t Symbol.one ++ [Symbol.mark]) (by decide)
  rw [show List.replicate g Symbol.blank ++ [Symbol.one] ++ (List.replicate t Symbol.one ++ [Symbol.mark])
        = List.replicate g Symbol.blank ++ List.replicate (t + 1) Symbol.one ++ [Symbol.mark]
        from by rw [List.replicate_succ]; simp [List.append_assoc]] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse)), Symbol.one,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
      = padLInv codes (ce :: ctl) 1 (g + 1) t := by
    simp [padLInv, List.append_assoc]
  rw [hout] at h8
  exact padLBody0_drive codes ce ctl g (t + 1) _ hcodesb hcodesm hceb hcem hctlb hctlm h8

/-- k=0 body, **last (exit)**. -/
theorem padLBody0_last (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (g : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padLBody0 (padLInv codes (ce :: ctl) 0 g 0)
      (padLFin codes (ce :: ctl) 1 (g + 1)) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse))
    g Symbol.mark [] (by decide)
  rw [show List.replicate g Symbol.blank ++ [Symbol.mark] ++ ([] : List Symbol)
        = List.replicate g Symbol.blank ++ List.replicate 0 Symbol.one ++ [Symbol.mark]
        from by simp] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: (codes.reverse ++ Symbol.mark :: (padCodesL 1).reverse)), Symbol.mark, []⟩ : Tape)
      = padLFin codes (ce :: ctl) 1 (g + 1) := by
    simp [padLFin, List.append_assoc]
  rw [hout] at h8
  exact padLBody0_drive codes ce ctl g 0 _ hcodesb hcodesm hceb hcem hctlb hctlm h8

-- ============================================================================
-- Top-level LEFT-pad wrap: navigate to the first tally `one`, run the k=0 first
-- iteration, run the loop on the remaining ones, then walk back to the flag.
-- ============================================================================

/-- Navigate from the flag (start layout) to the first tally `one`. From
    `⟨[], mark, codes ++ blank::blank::(cert ++ blank::(1^(m+1) ++ [mark]))⟩` reach
    `padLInv codes cert 0 1 m` (head on the first tally `one`). -/
def padLNav :=
  seq walkRightToBlank
    (seq walkRightToNonblank
      (seq walkRightToBlank walkRightToNonblank))

theorem padLNav_run (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (m : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padLNav
      ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ Symbol.blank :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]))⟩
      (padLInv codes (ce :: ctl) 0 1 m) := by
  -- n1: walk right over flag + codes to the first separator blank.
  have hn1 : RunTo walkRightToBlank
      ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ Symbol.blank :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]))⟩
      ⟨codes.reverse ++ [Symbol.mark], Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ Symbol.blank :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]))⟩ := by
    have h := walkRightToBlank_interior_run [] codes
      (Symbol.blank :: ((ce :: ctl) ++ Symbol.blank :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark])))
      Symbol.mark (by decide) hcodesb
    rwa [show codes ++ Symbol.blank :: (Symbol.blank :: ((ce :: ctl) ++ Symbol.blank
              :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark])))
          = codes ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ Symbol.blank
              :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark])) from rfl,
        show codes.reverse ++ Symbol.mark :: ([] : List Symbol) = codes.reverse ++ [Symbol.mark] from rfl] at h
  -- n2: skip the 2nd separator blank → cert[0] = ce.
  have hn2 : RunTo walkRightToNonblank
      ⟨codes.reverse ++ [Symbol.mark], Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ Symbol.blank :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]))⟩
      ⟨List.replicate 2 Symbol.blank ++ (codes.reverse ++ [Symbol.mark]), ce,
        ctl ++ Symbol.blank :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToNonblank_run (codes.reverse ++ [Symbol.mark]) 1 ce
      (ctl ++ Symbol.blank :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark])) hceb
    rwa [show List.replicate 1 Symbol.blank ++ [ce] ++ (ctl ++ Symbol.blank
              :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]))
          = Symbol.blank :: ((ce :: ctl) ++ Symbol.blank
              :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark])) from by simp [List.append_assoc]] at h
  -- n3: walk right over `cert` to the single gap blank.
  have hn3 : RunTo walkRightToBlank
      ⟨List.replicate 2 Symbol.blank ++ (codes.reverse ++ [Symbol.mark]), ce,
        ctl ++ Symbol.blank :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark])⟩
      ⟨(ce :: ctl).reverse ++ List.replicate 2 Symbol.blank ++ (codes.reverse ++ [Symbol.mark]), Symbol.blank,
        List.replicate (m + 1) Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToBlank_interior_run
      (List.replicate 2 Symbol.blank ++ (codes.reverse ++ [Symbol.mark])) ctl
      (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]) ce hceb hctlb
    rwa [show ctl.reverse ++ ce :: (List.replicate 2 Symbol.blank ++ (codes.reverse ++ [Symbol.mark]))
          = (ce :: ctl).reverse ++ List.replicate 2 Symbol.blank ++ (codes.reverse ++ [Symbol.mark])
          from by simp [List.reverse_cons, List.append_assoc]] at h
  -- n4: skip the single gap blank → first tally `one`.
  have hn4 : RunTo walkRightToNonblank
      ⟨(ce :: ctl).reverse ++ List.replicate 2 Symbol.blank ++ (codes.reverse ++ [Symbol.mark]), Symbol.blank,
        List.replicate (m + 1) Symbol.one ++ [Symbol.mark]⟩
      (padLInv codes (ce :: ctl) 0 1 m) := by
    have h := walkRightToNonblank_run
      ((ce :: ctl).reverse ++ List.replicate 2 Symbol.blank ++ (codes.reverse ++ [Symbol.mark]))
      0 Symbol.one (List.replicate m Symbol.one ++ [Symbol.mark]) (by decide)
    rw [show List.replicate 0 Symbol.blank ++ [Symbol.one] ++ (List.replicate m Symbol.one ++ [Symbol.mark])
          = List.replicate (m + 1) Symbol.one ++ [Symbol.mark]
          from by rw [List.replicate_succ]; simp [List.append_assoc]] at h
    rwa [show (⟨List.replicate (0 + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ List.replicate 2 Symbol.blank
              ++ (codes.reverse ++ [Symbol.mark])), Symbol.one,
              List.replicate m Symbol.one ++ [Symbol.mark]⟩ : Tape)
          = padLInv codes (ce :: ctl) 0 1 m
          from by simp [padLInv, padCodesL, List.replicate_succ, List.append_assoc]] at h
  exact RunTo.seq hn1 (RunTo.seq hn2 (RunTo.seq hn3 hn4))

/-- Walk back from `padLFin` (head on the far-right boundary `mark`) to the flag,
    yielding the final layout (head on the flag, pad cells `(padCodesL M).reverse`
    to its left, tally region collapsed to `1^(M)`-worth of blanks). -/
def padLPost := seq moveLeftOnce walkLeftToMark

theorem padLPost_run (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (M N : Nat)
    (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcem : ce ≠ Symbol.mark) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padLPost
      (padLFin codes (ce :: ctl) M (N + 1))
      ⟨(padCodesL M).reverse, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (N + 1) Symbol.blank ++ [Symbol.mark])⟩ := by
  have hcertm : ∀ s ∈ (ce :: ctl), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hcem
    · exact hctlm s h
  -- p1: step left off the boundary `mark` onto the first gap blank.
  have hp1 : RunTo moveLeftOnce
      (padLFin codes (ce :: ctl) M (N + 1))
      ⟨List.replicate N Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: (padCodesL M).reverse),
        Symbol.blank, [Symbol.mark]⟩ := by
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce (padLFin codes (ce :: ctl) M (N + 1)))
    rwa [show (padLFin codes (ce :: ctl) M (N + 1)).moveLeft
          = ⟨List.replicate N Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: (padCodesL M).reverse), Symbol.blank, [Symbol.mark]⟩
          from by rw [padLFin]; rw [List.replicate_succ]; rw [Tape.moveLeft]; simp] at h
  -- p2: walk left to the flag.
  have hpre_mark_free : ∀ s ∈ (List.replicate N Symbol.blank ++ (ce :: ctl).reverse
      ++ Symbol.blank :: Symbol.blank :: codes.reverse), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rcases List.mem_append.1 h with h | h
      · rw [List.eq_of_mem_replicate h]; decide
      · exact hcertm s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; decide
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · exact hcodesm s (List.mem_reverse.1 h)
  have hp2 : RunTo walkLeftToMark
      ⟨List.replicate N Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: (padCodesL M).reverse),
        Symbol.blank, [Symbol.mark]⟩
      ⟨(padCodesL M).reverse, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (N + 1) Symbol.blank ++ [Symbol.mark])⟩ := by
    have h := walkLeftToMark_run
      (List.replicate N Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
      [Symbol.mark] Symbol.blank ((padCodesL M).reverse) (by decide) hpre_mark_free
    rw [show (List.replicate N Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
            ++ Symbol.mark :: (padCodesL M).reverse
          = List.replicate N Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: (padCodesL M).reverse) from by simp] at h
    rwa [show (List.replicate N Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse).reverse
            ++ Symbol.blank :: [Symbol.mark]
          = codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (N + 1) Symbol.blank ++ [Symbol.mark])
          from by
            simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
              List.reverse_reverse]
            rw [List.replicate_succ']
            simp [List.append_assoc]] at h
  exact RunTo.seq hp1 hp2

/-- `padLLoop` started on a head-`mark` tape exits immediately (one step), leaving
    the tape unchanged. Used for the `M = 1` edge case where the k=0 first iteration
    already consumed the only tally `one` and the loop has nothing to do. -/
theorem padLLoop_exit (t : Tape) (h_head : t.head = Symbol.mark) :
    RunTo padLLoop t t := by
  refine RunTo.ofStep padLLoop ?_
  exact step_loop_with_exit_exit padLBody Symbol.mark t h_head

/-- **The full LEFT-runtime-pad machine.** Navigate to the tally, insert the first
    pad pair (k=0), run the loop on the remaining ones, walk back to the flag. -/
def runtimePadL :=
  seq padLNav (seq padLBody0 (seq padLLoop padLPost))

/-- **Top-level LEFT-pad correctness.** From the start layout (head on the flag, an
    empty left, a tally `1^(m+1)` to the right of the cert behind one separator blank,
    terminated by a boundary `mark`), `runtimePadL` inserts `padCodesL (m+1)` pad pairs
    to the LEFT of the flag and collapses the tally `1^(m+1)` plus its leading blank to
    `blank^(m+2)`, returning the head to the flag. (`M = m + 1` is the tally length.) -/
theorem runtimePadL_run (codes cert : List Symbol) (m : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark)
    (hcert : cert ≠ []) :
    RunTo runtimePadL
      ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.blank :: (List.replicate (m + 1) Symbol.one ++ [Symbol.mark]))⟩
      ⟨(padCodesL (m + 1)).reverse, Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          (cert ++ List.replicate (m + 1 + 1) Symbol.blank ++ [Symbol.mark])⟩ := by
  obtain ⟨ce, ctl, rfl⟩ : ∃ a b, cert = a :: b := by
    cases cert with | nil => exact absurd rfl hcert | cons a b => exact ⟨a, b, rfl⟩
  have hceb : ce ≠ Symbol.blank := hcertb ce (by simp)
  have hcem : ce ≠ Symbol.mark := hcertm ce (by simp)
  have hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank := fun s hs => hcertb s (by simp [hs])
  have hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark := fun s hs => hcertm s (by simp [hs])
  -- navigate to the first tally `one`.
  have hnav := padLNav_run codes ce ctl m hcodesb hcodesm hceb hcem hctlb hctlm
  -- the postamble reaching the final layout, from `padLFin codes cert (m+1) (m+2)`.
  have hpost := padLPost_run codes ce ctl (m + 1) (m + 1) hcodesm hcem hctlm
  -- the k=0 first iteration + loop + postamble, split on m for step vs last.
  cases m with
  | zero =>
      -- m = 0: padLBody0_last yields `padLFin codes cert 1 2`; the loop exits at once.
      have hbody0 : RunTo padLBody0 (padLInv codes (ce :: ctl) 0 1 0)
          (padLFin codes (ce :: ctl) 1 2) :=
        padLBody0_last codes ce ctl 1 hcodesb hcodesm hceb hcem hctlb hctlm
      have hexit : RunTo padLLoop (padLFin codes (ce :: ctl) 1 2)
          (padLFin codes (ce :: ctl) 1 2) :=
        padLLoop_exit _ (by rw [padLFin])
      refine RunTo.seq hnav (RunTo.seq hbody0 (RunTo.seq hexit ?_))
      exact hpost
  | succ m' =>
      -- m = m'+1 ≥ 1: padLBody0_step then run the loop on the remaining `one`s.
      have hbody0 : RunTo padLBody0 (padLInv codes (ce :: ctl) 0 1 (m' + 1))
          (padLInv codes (ce :: ctl) 1 2 m') :=
        padLBody0_step codes ce ctl 1 m' hcodesb hcodesm hceb hcem hctlb hctlm
      have hloop : RunTo padLLoop (padLInv codes (ce :: ctl) 1 2 m')
          (padLFin codes (ce :: ctl) (m' + 1 + 1) (m' + 1 + 2)) := by
        have h := padLLoop_run codes (ce :: ctl) 0 2 m'
          hcodesb hcodesm hcertb hcertm hcert
        rw [show (0 : Nat) + m' + 2 = m' + 1 + 1 from by omega,
            show (2 : Nat) + m' + 1 = m' + 1 + 2 from by omega] at h
        exact h
      refine RunTo.seq hnav (RunTo.seq hbody0 (RunTo.seq hloop ?_))
      exact hpost

-- ============================================================================
-- runtimePadLeft — the LEFT pad starting from the RAW markedDecode layout.
-- = tallyCertM (count the cert, parking a tally `1^M ++ [bmark]` after cert) ·
--   walkLeftToMark (return the head from the separator blank to the flag) ·
--   runtimePadL (consume the tally, insert `padCodesL M` left of the flag).
-- The middle `walkLeftToMark` bridges tallyCertM's output (head on the 2nd
-- separator blank) to runtimePadL's input (head on the flag, `left = []`).
-- ============================================================================

def runtimePadLeft := seq tallyCertM (seq walkLeftToMark runtimePadL)

/-- **The LEFT pad, from the raw layout.** From `⟨[], mark, codes ++ blank::blank::cert⟩`
    (head on the flag), count the cert length `M = cert.length`, return to the flag,
    and insert `padCodesL M` pad-pairs to the LEFT of the flag, leaving the consumed
    tally as `blank^(M+1) ++ [mark]` after cert (cert preserved in place). -/
theorem runtimePadLeft_run (c0 : Symbol) (cs cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hc0b : c0 ≠ Symbol.blank) (hcsb : ∀ s ∈ cs, s ≠ Symbol.blank)
    (hc0m : c0 ≠ Symbol.mark) (hcsm : ∀ s ∈ cs, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunTo runtimePadLeft ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨(padCodesL cert.length).reverse, Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank ::
          (cert ++ List.replicate (cert.length + 1) Symbol.blank ++ [Symbol.mark])⟩ := by
  -- cert is nonempty with length ≥ 2 (from hcr); set M = cert.length, m = M - 1.
  have hcert : cert ≠ [] := by intro h; rw [h] at hcr; simp at hcr
  have hcertm : ∀ s ∈ cert, s ≠ Symbol.mark := by
    intro s hs; rcases hcertbit s hs with h | h <;> rw [h] <;> decide
  have hMpos : 1 ≤ cert.length := List.length_pos_iff.mpr hcert
  -- codes nonblank / nonmark
  have hcodesb : ∀ s ∈ (c0 :: cs), s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hc0b
    · exact hcsb s h
  have hcodesm : ∀ s ∈ (c0 :: cs), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hc0m
    · exact hcsm s h
  -- (1) the count
  have h1 := tallyCertM_run c0 cs cert cur cur' w hcr hc0b hcsb hcertb hcertbit
  -- (2) walk the head left from the 2nd separator blank back to the flag mark.
  have h2 : RunTo walkLeftToMark
      ⟨Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]), Symbol.blank,
        cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark])⟩
      ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark]))⟩ := by
    have hpre : ∀ s ∈ Symbol.blank :: (c0 :: cs).reverse, s ≠ Symbol.mark := by
      intro s hs; rcases List.mem_cons.1 hs with h | h
      · rw [h]; decide
      · rw [List.mem_reverse] at h; exact hcodesm s h
    have e_in : (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]))
        = (Symbol.blank :: (c0 :: cs).reverse) ++ Symbol.mark :: [] := by simp
    have e_out : ((c0 :: cs) ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark])))
        = (Symbol.blank :: (c0 :: cs).reverse).reverse ++ Symbol.blank ::
          (cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark])) := by simp
    rw [e_in, e_out]
    exact walkLeftToMark_run (Symbol.blank :: (c0 :: cs).reverse)
      (cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark]))
      Symbol.blank [] (by decide) hpre
  -- (3) the left pad consuming the tally; rewrite M = (M-1)+1.
  have h3 := runtimePadL_run (c0 :: cs) cert (cert.length - 1) hcodesb hcodesm hcertb hcertm hcert
  rw [Nat.sub_add_cancel hMpos] at h3
  exact RunTo.seq h1 (RunTo.seq h2 h3)

-- ============================================================================
-- padLTail — the post-flag tail of `padLBody` (left insert + navigate back),
-- extracted so the both-sides loop can reuse it. From the head on the flag with
-- right region `D ++ blank::blank::(cert ++ blank^(g+1) ++ 1^t ++ [mark])` and
-- the left-pad cells `(padCodesL (k'+1)).reverse` left of the flag, it prepends a
-- `[zero,one]` pad pair at the far left and navigates back to the tally.
-- ============================================================================

def padLTail :=
  seq moveLeftOnce
    (seq walkLeftToBlank
      (seq moveRightOnce
        (seq padLeftStep
          (seq walkRightToMark
            (seq walkRightToBlank
              (seq walkRightToNonblank
                (seq walkRightToBlank walkRightToNonblank)))))))

/-- **One `padLTail` run, generic in the final walk `h8`.** Mirrors `padLBody_drive`
    from step b3a onward, with the (right) region named `D` (nonblank/nonmark). -/
theorem padLTail_drive (D : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (k' g t : Nat) (tF : Tape)
    (hDb : ∀ s ∈ D, s ≠ Symbol.blank) (hDm : ∀ s ∈ D, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunTo walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF) :
    RunTo padLTail
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      tF := by
  have hpcb : ∀ s ∈ padCodesL (k' + 1), s ≠ Symbol.blank := by
    intro s hs heq; exact flatMap_code_ne_blank _ (heq ▸ hs)
  have hpcm : ∀ s ∈ padCodesL (k' + 1), s ≠ Symbol.mark := by
    intro s hs heq; exact flatMap_code_ne_mark _ (heq ▸ hs)
  have hpc_eq : padCodesL (k' + 1) = Symbol.zero :: Symbol.one :: padCodesL k' := padCodesL_succ k'
  obtain ⟨p0, prest, hprev⟩ : ∃ a b, (padCodesL (k' + 1)).reverse = a :: b := by
    cases h : (padCodesL (k' + 1)).reverse with
    | nil =>
        exfalso
        have : padCodesL (k' + 1) = [] := by
          rw [← List.reverse_reverse (padCodesL (k' + 1)), h]; rfl
        rw [hpc_eq] at this; simp at this
    | cons a b => exact ⟨a, b, rfl⟩
  have hp0b : p0 ≠ Symbol.blank := hpcb p0 (by rw [← List.mem_reverse, hprev]; simp)
  have hprestb : ∀ s ∈ prest, s ≠ Symbol.blank :=
    fun s hs => hpcb s (by rw [← List.mem_reverse, hprev]; exact List.mem_cons_of_mem p0 hs)
  -- step b3a: move left onto the leftmost pad cell.
  have hb3a : RunTo moveLeftOnce
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨prest, p0, Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ := by
    have h := RunTo.ofStep moveLeftOnce (step_moveLeftOnce
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩)
    rwa [show (⟨(padCodesL (k' + 1)).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ : Tape).moveLeft
          = ⟨prest, p0, Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
          from by rw [Tape.moveLeft, hprev]] at h
  -- step b3b: walk left over the rest of the pad cells to the far-left boundary.
  have hb3b : RunTo walkLeftToBlank
      ⟨prest, p0, Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ := by
    have h := walkLeftToBlank_run prest
      (Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])))
      p0 hp0b hprestb
    rwa [show prest.reverse ++ [p0] = padCodesL (k' + 1) from by
          rw [show prest.reverse ++ [p0] = (p0 :: prest).reverse from by simp,
            ← hprev, List.reverse_reverse]] at h
  -- step b3c: move right onto the leftmost pad cell (`zero`), leaving one boundary blank.
  have hb3c : RunTo moveRightOnce
      ⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨[Symbol.blank], Symbol.zero, (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩)
    rwa [show (⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ : Tape).moveRight
          = ⟨[Symbol.blank], Symbol.zero, (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
          from by rw [hpc_eq]; simp only [Tape.moveRight, List.cons_append]] at h
  -- step b4: prepend a new `[zero,one]` pad pair (boundary variant).
  have hb4 : RunTo padLeftStep
      ⟨[Symbol.blank], Symbol.zero, (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨[], Symbol.zero, Symbol.one :: Symbol.zero :: (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ :=
    padLeftStepB_run Symbol.zero ((Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])))
  -- step b5: walk right over the pad cells back to the flag `mark`.
  have hpc2_eq : padCodesL (k' + 2) = Symbol.zero :: Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k' := by
    rw [show k' + 2 = (k' + 1) + 1 from rfl, padCodesL_succ, hpc_eq]
  have hb5pre_m : ∀ s ∈ (Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k'), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.1 hs with h | h
    · rw [h]; decide
    rcases List.mem_cons.1 h with h | h
    · rw [h]; decide
    rcases List.mem_cons.1 h with h | h
    · rw [h]; decide
    · have : s ∈ padCodesL (k' + 1) := by rw [hpc_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      exact hpcm s this
  have hb5 : RunTo walkRightToMark
      ⟨[], Symbol.zero, Symbol.one :: Symbol.zero :: (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨(padCodesL (k' + 2)).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToMark_run [] (Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k') Symbol.zero
      (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      (by decide) hb5pre_m
    rw [show Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k' ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = Symbol.one :: Symbol.zero :: (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          from rfl] at h
    rwa [show (Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k').reverse ++ Symbol.zero :: []
          = (padCodesL (k' + 2)).reverse from by rw [hpc2_eq]; simp] at h
  -- step b6: walk right over the flag and `D` to the first separator blank.
  have hb6 : RunTo walkRightToBlank
      ⟨(padCodesL (k' + 2)).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToBlank_interior_run ((padCodesL (k' + 2)).reverse) D
      (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      Symbol.mark (by decide) hDb
    rwa [show D ++ Symbol.blank :: (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = D ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from rfl] at h
  -- step b7: skip the 2nd separator blank → cert[0] = ce.
  have hb7 : RunTo walkRightToNonblank
      ⟨D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToNonblank_run (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)
      1 ce (ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) hceb
    rwa [show List.replicate 1 Symbol.blank ++ [ce] ++ (ctl ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from by simp [List.append_assoc]] at h
  -- step b8: walk right over `cert` to the leftmost gap blank.
  have hb8 : RunTo walkRightToBlank
      ⟨List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse),
        Symbol.blank,
        List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToBlank_interior_run
      (List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
      ctl (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) ce hceb hctlb
    rwa [show ctl ++ Symbol.blank :: (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]
          from by rw [List.replicate_succ]; simp [List.append_assoc],
        show ctl.reverse ++ ce :: (List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
          = (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)
          from by simp [List.reverse_cons, List.append_assoc]] at h
  -- assemble: b3a·b3b·b3c·b4·b5·b6·b7·b8·h8
  exact RunTo.seq hb3a (RunTo.seq hb3b (RunTo.seq hb3c
    (RunTo.seq hb4 (RunTo.seq hb5 (RunTo.seq hb6 (RunTo.seq hb7 (RunTo.seq hb8 h8)))))))

-- ============================================================================
-- padBothBody — the BOTH-SIDES per-tick body: consume one tally `one`, walk left
-- to the flag, insert a RIGHT pad pair (`padInsertStep zero · one`, head stays on
-- the flag), then run `padLTail` (insert a LEFT pad pair + navigate back to the
-- tally). One tick grows BOTH pads by one `[zero,one]` pair. Single count, no
-- re-count, no reconciliation. The right region `codes ++ padCodesL k` and the
-- left pad `(padCodesL k).reverse` grow together.
-- ============================================================================

def padBothBody :=
  seq (writeAndHalt Symbol.blank Direction.stay)
    (seq walkLeftToMark
      (seq (padInsertStep Symbol.zero)
        (seq (padInsertStep Symbol.one) padLTail)))

def padBothLoop := loop_with_exit padBothBody Symbol.mark

def padBothInv (codes cert : List Symbol) (k g t : Nat) : Tape :=
  ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
      ((codes ++ padCodesL k).reverse ++ Symbol.mark :: (padCodesL k).reverse),
   Symbol.one,
   List.replicate t Symbol.one ++ [Symbol.mark]⟩

def padBothFin (codes cert : List Symbol) (k g : Nat) : Tape :=
  ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
      ((codes ++ padCodesL k).reverse ++ Symbol.mark :: (padCodesL k).reverse),
   Symbol.mark,
   []⟩

/-- **One both-sides body iteration, generic in the final walk `h8`** (`k = k'+1 ≥ 1`).
    Consume the head tally `one`, walk to the flag, insert a right pad pair (codes
    `padCodesL (k'+1) → padCodesL (k'+2)`), then `padLTail` inserts a left pad pair
    and walks back. -/
theorem padBothBody_drive (codes : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (k' g t : Nat) (tF : Tape)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunTo walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF) :
    RunTo padBothBody (padBothInv codes (ce :: ctl) (k' + 1) g t) tF := by
  -- nonblank/nonmark facts for the right pad cells and the right region `E1 = codes ++ padCodesL (k'+1)`.
  have hpc1b : ∀ s ∈ padCodesL (k' + 1), s ≠ Symbol.blank := padCodesL_ne_blank _
  have hpc1m : ∀ s ∈ padCodesL (k' + 1), s ≠ Symbol.mark := by
    intro s hs heq; exact flatMap_code_ne_mark _ (heq ▸ hs)
  have hE1b : ∀ s ∈ codes ++ padCodesL (k' + 1), s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesb s h
    · exact hpc1b s h
  have hE1m : ∀ s ∈ codes ++ padCodesL (k' + 1), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesm s h
    · exact hpc1m s h
  have hE2b : ∀ s ∈ codes ++ padCodesL (k' + 2), s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesb s h
    · exact padCodesL_ne_blank _ s h
  have hE2m : ∀ s ∈ codes ++ padCodesL (k' + 2), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesm s h
    · intro heq; exact flatMap_code_ne_mark _ (heq ▸ h)
  -- cert nonmark (for padInsertStep's `rest`)
  have hcertm : ∀ s ∈ (ce :: ctl), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hcem
    · exact hctlm s h
  -- back-append: padCodesL (k'+1) ++ [zero,one] = padCodesL (k'+2)
  have hbackapp : padCodesL (k' + 1) ++ [Symbol.zero, Symbol.one] = padCodesL (k' + 2) := by
    rw [padCodesL_comm]; exact (padCodesL_succ (k' + 1)).symm
  -- step b1: consume the head tally `one`.
  have hb1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      (padBothInv codes (ce :: ctl) (k' + 1) g t)
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          ((codes ++ padCodesL (k' + 1)).reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay (padBothInv codes (ce :: ctl) (k' + 1) g t))
    rwa [show applyMove ((padBothInv codes (ce :: ctl) (k' + 1) g t).write Symbol.blank) Direction.stay
        = (⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              ((codes ++ padCodesL (k' + 1)).reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse),
            Symbol.blank, List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
        from by simp [padBothInv, Tape.write, applyMove]] at h
  -- step b2: walk left to the flag `mark`.
  have hpre_mark_free : ∀ s ∈ (List.replicate g Symbol.blank ++ (ce :: ctl).reverse
      ++ Symbol.blank :: Symbol.blank :: (codes ++ padCodesL (k' + 1)).reverse), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rcases List.mem_append.1 h with h | h
      · rw [List.eq_of_mem_replicate h]; decide
      · exact hcertm s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; decide
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · exact hE1m s (List.mem_reverse.1 h)
  have hb2 : RunTo walkLeftToMark
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          ((codes ++ padCodesL (k' + 1)).reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        (codes ++ padCodesL (k' + 1)) ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkLeftToMark_run
      (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (codes ++ padCodesL (k' + 1)).reverse)
      (List.replicate t Symbol.one ++ [Symbol.mark]) Symbol.blank ((padCodesL (k' + 1)).reverse)
      (by decide) hpre_mark_free
    rw [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (codes ++ padCodesL (k' + 1)).reverse)
            ++ Symbol.mark :: (padCodesL (k' + 1)).reverse
          = List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              ((codes ++ padCodesL (k' + 1)).reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse)
          from by simp] at h
    rwa [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (codes ++ padCodesL (k' + 1)).reverse).reverse
            ++ Symbol.blank :: (List.replicate t Symbol.one ++ [Symbol.mark])
          = (codes ++ padCodesL (k' + 1)) ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          from by
            simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
              List.reverse_reverse]
            rw [List.replicate_succ']
            simp [List.append_assoc]] at h
  -- step Ri0: insert a right pad `zero` after `codes ++ padCodesL (k'+1)`.
  have hRi0 := padInsertStep_run Symbol.zero ((padCodesL (k' + 1)).reverse) (codes ++ padCodesL (k' + 1))
    ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one)
    (by decide) hE1b hE1m
    (by
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hcertm s h
        · rw [List.eq_of_mem_replicate h]; decide
      · rw [List.eq_of_mem_replicate h]; decide)
  -- step Ri1: insert a right pad `one` after `(codes ++ padCodesL (k'+1)) ++ [zero]`.
  have hRi1 := padInsertStep_run Symbol.one ((padCodesL (k' + 1)).reverse)
    ((codes ++ padCodesL (k' + 1)) ++ [Symbol.zero])
    ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one)
    (by decide)
    (by
      intro s hs; rcases List.mem_append.1 hs with h | h
      · exact hE1b s h
      · rw [List.mem_singleton] at h; rw [h]; decide)
    (by
      intro s hs; rcases List.mem_append.1 hs with h | h
      · exact hE1m s h
      · rw [List.mem_singleton] at h; rw [h]; decide)
    (by
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hcertm s h
        · rw [List.eq_of_mem_replicate h]; decide
      · rw [List.eq_of_mem_replicate h]; decide)
  -- normalise hRi0's output to hRi1's input form; hRi1's output to the padLTail input.
  rw [show (codes ++ padCodesL (k' + 1)) ++ Symbol.zero :: Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
        = ((codes ++ padCodesL (k' + 1)) ++ [Symbol.zero]) ++ Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
        from by simp] at hRi0
  rw [show ((codes ++ padCodesL (k' + 1)) ++ [Symbol.zero]) ++ Symbol.one :: Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
        = (codes ++ padCodesL (k' + 2)) ++ Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
        from by
          rw [List.append_assoc (codes ++ padCodesL (k' + 1)) [Symbol.zero]]
          rw [show [Symbol.zero] ++ Symbol.one :: Symbol.blank :: Symbol.blank ::
                ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
              = [Symbol.zero, Symbol.one] ++ Symbol.blank :: Symbol.blank ::
                ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
              from rfl]
          rw [← List.append_assoc (codes ++ padCodesL (k' + 1)) [Symbol.zero, Symbol.one]]
          rw [List.append_assoc codes (padCodesL (k' + 1)) [Symbol.zero, Symbol.one], hbackapp]] at hRi1
  -- the tail
  have htail := padLTail_drive (codes ++ padCodesL (k' + 2)) ce ctl k' g t tF hE2b hE2m
    hceb hcem hctlb hctlm h8
  exact RunTo.seq hb1 (RunTo.seq hb2 (RunTo.seq hRi0 (RunTo.seq hRi1 htail)))

theorem padBothInv_head_ne (codes cert : List Symbol) (k g t : Nat) :
    (padBothInv codes cert k g t).head ≠ Symbol.mark := by
  show Symbol.one ≠ Symbol.mark; decide

/-- Both-sides body, **inductive step**: consume one tally `one`, grow both pads
    (`k → k+1`, `g → g+1`), `t` extra ones remain. -/
theorem padBothBody_step (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padBothBody (padBothInv codes (ce :: ctl) (k' + 1) g (t + 1))
      (padBothInv codes (ce :: ctl) (k' + 2) (g + 1) t) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
    g Symbol.one (List.replicate t Symbol.one ++ [Symbol.mark]) (by decide)
  rw [show List.replicate g Symbol.blank ++ [Symbol.one] ++ (List.replicate t Symbol.one ++ [Symbol.mark])
        = List.replicate g Symbol.blank ++ List.replicate (t + 1) Symbol.one ++ [Symbol.mark]
        from by rw [List.replicate_succ]; simp [List.append_assoc]] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)), Symbol.one,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
      = padBothInv codes (ce :: ctl) (k' + 2) (g + 1) t := by
    simp [padBothInv, List.append_assoc]
  rw [hout] at h8
  exact padBothBody_drive codes ce ctl k' g (t + 1) _ hcodesb hcodesm hceb hcem hctlb hctlm h8

/-- Both-sides body, **last (exit)**: the final tally `one` (`t = 0`) is consumed;
    head lands on the boundary `mark`. -/
theorem padBothBody_last (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padBothBody (padBothInv codes (ce :: ctl) (k' + 1) g 0)
      (padBothFin codes (ce :: ctl) (k' + 2) (g + 1)) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
    g Symbol.mark [] (by decide)
  rw [show List.replicate g Symbol.blank ++ [Symbol.mark] ++ ([] : List Symbol)
        = List.replicate g Symbol.blank ++ List.replicate 0 Symbol.one ++ [Symbol.mark]
        from by simp] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)), Symbol.mark, []⟩ : Tape)
      = padBothFin codes (ce :: ctl) (k' + 2) (g + 1) := by
    simp [padBothFin, List.append_assoc]
  rw [hout] at h8
  exact padBothBody_drive codes ce ctl k' g 0 _ hcodesb hcodesm hceb hcem hctlb hctlm h8

theorem padBothBody_noexit (t : Tape) (h_head : t.head ≠ Symbol.mark) (i : Nat) :
    ¬((steps padBothBody ⟨MachineState.running padBothBody.start, t⟩ i).state
        = MachineState.running padBothBody.start ∧
      (steps padBothBody ⟨MachineState.running padBothBody.start, t⟩ i).tape.read = Symbol.mark) := by
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; exact h_head hread
  | succ k =>
      exact seq_state_ne_start_after_one (writeAndHalt Symbol.blank Direction.stay)
        (seq walkLeftToMark (seq (padInsertStep Symbol.zero) (seq (padInsertStep Symbol.one) padLTail))) t
        (congrArg Config.state (step_writeAndHalt Symbol.blank Direction.stay t)) k hstate

theorem padBothBody_running_step (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    ∃ N, steps padBothBody
        ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, padBothInv codes (ce :: ctl) (k' + 2) (g + 1) t⟩
    ∧ (∀ i ≤ N, ∃ q, (steps padBothBody
        ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps padBothBody
        ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ i).state
        = MachineState.running padBothBody.start ∧
      (steps padBothBody
        ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := padBothBody_step codes ce ctl k' g t hcodesb hcodesm hceb hcem hctlb hctlm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => padBothBody_noexit _ (padBothInv_head_ne codes (ce :: ctl) (k' + 1) g (t + 1)) i⟩

theorem padBothBody_running_last (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    ∃ N, steps padBothBody
        ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g 0⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept, padBothFin codes (ce :: ctl) (k' + 2) (g + 1)⟩
    ∧ (∀ i ≤ N, ∃ q, (steps padBothBody
        ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g 0⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps padBothBody
        ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g 0⟩ i).state
        = MachineState.running padBothBody.start ∧
      (steps padBothBody
        ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g 0⟩ i).tape.read
        = Symbol.mark)) := by
  obtain ⟨M, hM, hrunM⟩ := padBothBody_last codes ce ctl k' g hcodesb hcodesm hceb hcem hctlb hctlm
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hM; simp at hM
    | succ N => exact ⟨N, rfl⟩
  exact ⟨N, hM, fun i hi => hrunM i (by omega),
    fun i _ => padBothBody_noexit _ (padBothInv_head_ne codes (ce :: ctl) (k' + 1) g 0) i⟩

/-- **The both-sides loop runs to completion.** From `padBothInv codes cert (k'+1) g t`
    the loop consumes all `t + 1` tally ones, inserting `t + 1` pad pairs on EACH side
    (`k'+1 → k'+t+2`) and exits on the boundary `mark`, reaching
    `padBothFin codes cert (k'+t+2) (g+t+1)`. Mirror of `padLLoop_run`. -/
theorem padBothLoop_run (codes cert : List Symbol) (k' g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark)
    (hcert : cert ≠ []) :
    RunTo padBothLoop (padBothInv codes cert (k' + 1) g t)
      (padBothFin codes cert (k' + t + 2) (g + t + 1)) := by
  obtain ⟨ce, ctl, rfl⟩ : ∃ a b, cert = a :: b := by
    cases cert with | nil => exact absurd rfl hcert | cons a b => exact ⟨a, b, rfl⟩
  have hceb : ce ≠ Symbol.blank := hcertb ce (by simp)
  have hcem : ce ≠ Symbol.mark := hcertm ce (by simp)
  have hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank := fun s hs => hcertb s (by simp [hs])
  have hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark := fun s hs => hcertm s (by simp [hs])
  show RunTo (loop_with_exit padBothBody Symbol.mark) (padBothInv codes (ce :: ctl) (k' + 1) g t)
    (padBothFin codes (ce :: ctl) (k' + t + 2) (g + t + 1))
  induction t generalizing k' g with
  | zero =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padBothBody_running_last codes ce ctl k' g hcodesb hcodesm hceb hcem hctlb hctlm
      have hfin : padBothFin codes (ce :: ctl) (k' + 2) (g + 1)
          = padBothFin codes (ce :: ctl) (k' + 0 + 2) (g + 0 + 1) := by
        rw [show k' + 0 = k' from rfl, show g + 0 = g from rfl]
      rw [hfin] at hcfg
      refine ⟨(N' + 1) + 1, ?_, ?_⟩
      · show steps (loop_with_exit padBothBody Symbol.mark)
            ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g 0⟩ ((N' + 1) + 1)
          = ⟨MachineState.halted HaltState.accept, padBothFin codes (ce :: ctl) (k' + 0 + 2) (g + 0 + 1)⟩
        rw [steps_add, loop_with_exit_runs_body_then_loops padBothBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit padBothBody Symbol.mark _ rfl
      · intro i hi
        show ∃ q, (steps (loop_with_exit padBothBody Symbol.mark)
            ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g 0⟩ i).state
            = MachineState.running q
        exact loop_with_exit_running_single padBothBody Symbol.mark _ N'
          hrun hnoexit (congrArg Config.state hcfg) i (by omega)
  | succ t ih =>
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padBothBody_running_step codes ce ctl k' g t hcodesb hcodesm hceb hcem hctlb hctlm
      obtain ⟨M, hMhalt, hMrun⟩ := ih (k' + 1) (g + 1)
      have hkeq : (k' + 1) + t + 2 = k' + (t + 1) + 2 := by omega
      have hgeq : (g + 1) + t + 1 = g + (t + 1) + 1 := by omega
      rw [hkeq, hgeq] at hMhalt
      have h_iter : steps (loop_with_exit padBothBody Symbol.mark)
          ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ (N' + 1)
          = ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 2) (g + 1) t⟩ := by
        rw [loop_with_exit_runs_body_then_loops padBothBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      have hMhalt' : steps (loop_with_exit padBothBody Symbol.mark)
          ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 2) (g + 1) t⟩ M
          = ⟨MachineState.halted HaltState.accept, padBothFin codes (ce :: ctl) (k' + (t + 1) + 2) (g + (t + 1) + 1)⟩ := by
        rw [show k' + 2 = (k' + 1) + 1 from rfl]; exact hMhalt
      refine ⟨(N' + 1) + M, ?_, ?_⟩
      · show steps (loop_with_exit padBothBody Symbol.mark)
            ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ ((N' + 1) + M)
          = ⟨MachineState.halted HaltState.accept, padBothFin codes (ce :: ctl) (k' + (t + 1) + 2) (g + (t + 1) + 1)⟩
        rw [steps_add, h_iter]
        exact hMhalt'
      · intro i hi
        show ∃ q, (steps (loop_with_exit padBothBody Symbol.mark)
            ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ i).state
            = MachineState.running q
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · exact loop_with_exit_running_single padBothBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          rw [steps_add, h_iter]
          rw [show k' + 2 = (k' + 1) + 1 from rfl]; exact hMrun i' (by omega)

-- ============================================================================
-- padLTail0 — the post-flag tail of `padLBody0` (k=0 left insert, left=[], + nav
-- back), extracted for the both-sides k=0 first iteration `padBothBody0`.
-- ============================================================================

def padLTail0 :=
  seq padLeftStep
    (seq walkRightToMark
      (seq walkRightToBlank
        (seq walkRightToNonblank
          (seq walkRightToBlank walkRightToNonblank))))

/-- **One `padLTail0` run, generic in `h8`.** From the head on the flag (`left = []`)
    with right region `D ++ blank::blank::(cert ++ blank^(g+1) ++ 1^t ++ [mark])`,
    prepend the first `[zero,one]` pad pair (`padCodesL 0 → padCodesL 1`) at the far
    left and navigate back. Extracted from `padLBody0_drive` (steps b3–b7). -/
theorem padLTail0_drive (D : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (g t : Nat) (tF : Tape)
    (hDb : ∀ s ∈ D, s ≠ Symbol.blank) (hDm : ∀ s ∈ D, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunTo walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF) :
    RunTo padLTail0
      ⟨[], Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      tF := by
  -- step b3: prepend the first pad pair (head ON the flag, left = []).
  have hb3 : RunTo padLeftStep
      ⟨[], Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨[], Symbol.zero, Symbol.one :: Symbol.mark ::
        (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ :=
    padLeftStep_run Symbol.mark (D ++ Symbol.blank :: Symbol.blank ::
      ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
  -- step b4: walk right over the new pad cell `one` to the flag.
  have hb4 : RunTo walkRightToMark
      ⟨[], Symbol.zero, Symbol.one :: Symbol.mark ::
        (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨(padCodesL 1).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToMark_run [] [Symbol.one] Symbol.zero
      (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      (by decide) (by intro s hs; rw [List.mem_singleton] at hs; rw [hs]; decide)
    rw [show [Symbol.one] ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = Symbol.one :: Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          from rfl] at h
    rwa [show [Symbol.one].reverse ++ Symbol.zero :: ([] : List Symbol) = (padCodesL 1).reverse
          from by rw [show (1 : Nat) = 0 + 1 from rfl, padCodesL_succ, padCodesL]; simp] at h
  -- step b5: walk right over the flag + `D` to the first separator blank.
  have hb5 : RunTo walkRightToBlank
      ⟨(padCodesL 1).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨D.reverse ++ Symbol.mark :: (padCodesL 1).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkRightToBlank_interior_run ((padCodesL 1).reverse) D
      (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      Symbol.mark (by decide) hDb
    rwa [show D ++ Symbol.blank :: (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = D ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from rfl] at h
  -- step b6: skip the 2nd separator blank → cert[0] = ce.
  have hb6 : RunTo walkRightToNonblank
      ⟨D.reverse ++ Symbol.mark :: (padCodesL 1).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToNonblank_run (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse)
      1 ce (ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) hceb
    rwa [show List.replicate 1 Symbol.blank ++ [ce] ++ (ctl ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from by simp [List.append_assoc]] at h
  -- step b7: walk right over `cert` to the leftmost gap blank.
  have hb7 : RunTo walkRightToBlank
      ⟨List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse),
        Symbol.blank,
        List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := walkRightToBlank_interior_run
      (List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse))
      ctl (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) ce hceb hctlb
    rwa [show ctl ++ Symbol.blank :: (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]
          from by rw [List.replicate_succ]; simp [List.append_assoc],
        show ctl.reverse ++ ce :: (List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse))
          = (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse)
          from by simp [List.reverse_cons, List.append_assoc]] at h
  exact RunTo.seq hb3 (RunTo.seq hb4 (RunTo.seq hb5 (RunTo.seq hb6 (RunTo.seq hb7 h8))))

-- ============================================================================
-- padBothBody0 — the k=0 first iteration of the both-sides loop: like padBothBody
-- but the LEFT insert uses padLeftStep (left=[]) via padLTail0.
-- ============================================================================

def padBothBody0 :=
  seq (writeAndHalt Symbol.blank Direction.stay)
    (seq walkLeftToMark
      (seq (padInsertStep Symbol.zero)
        (seq (padInsertStep Symbol.one) padLTail0)))

/-- One k=0 both-sides body iteration, generic in `h8`. -/
theorem padBothBody0_drive (codes : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (g t : Nat) (tF : Tape)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunTo walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            ((codes ++ padCodesL 1).reverse ++ Symbol.mark :: (padCodesL 1).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF) :
    RunTo padBothBody0 (padBothInv codes (ce :: ctl) 0 g t) tF := by
  have hcertm : ∀ s ∈ (ce :: ctl), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hcem
    · exact hctlm s h
  have hE1b : ∀ s ∈ codes ++ padCodesL 1, s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesb s h
    · exact padCodesL_ne_blank _ s h
  have hE1m : ∀ s ∈ codes ++ padCodesL 1, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesm s h
    · intro heq; exact flatMap_code_ne_mark _ (heq ▸ h)
  -- step b1: consume the head tally `one`.
  have hb1 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      (padBothInv codes (ce :: ctl) 0 g t)
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: []),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay (padBothInv codes (ce :: ctl) 0 g t))
    rwa [show applyMove ((padBothInv codes (ce :: ctl) 0 g t).write Symbol.blank) Direction.stay
        = (⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: []),
            Symbol.blank, List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
        from by simp [padBothInv, padCodesL, Tape.write, applyMove]] at h
  -- step b2: walk left to the flag.
  have hpre_mark_free : ∀ s ∈ (List.replicate g Symbol.blank ++ (ce :: ctl).reverse
      ++ Symbol.blank :: Symbol.blank :: codes.reverse), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rcases List.mem_append.1 h with h | h
      · rw [List.eq_of_mem_replicate h]; decide
      · exact hcertm s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; decide
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · exact hcodesm s (List.mem_reverse.1 h)
  have hb2 : RunTo walkLeftToMark
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: []),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨[], Symbol.mark,
        codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ := by
    have h := walkLeftToMark_run
      (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
      (List.replicate t Symbol.one ++ [Symbol.mark]) Symbol.blank []
      (by decide) hpre_mark_free
    rw [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
            ++ Symbol.mark :: ([] : List Symbol)
          = List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: []) from by simp] at h
    rwa [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse).reverse
            ++ Symbol.blank :: (List.replicate t Symbol.one ++ [Symbol.mark])
          = codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          from by
            simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
              List.reverse_reverse]
            rw [List.replicate_succ']
            simp [List.append_assoc]] at h
  -- step Ri0/Ri1: insert a right pad pair after `codes` (padCodesL 0 → padCodesL 1).
  have hRi0 := padInsertStep_run Symbol.zero [] codes
    ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one)
    (by decide) hcodesb hcodesm
    (by
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hcertm s h
        · rw [List.eq_of_mem_replicate h]; decide
      · rw [List.eq_of_mem_replicate h]; decide)
  have hRi1 := padInsertStep_run Symbol.one [] (codes ++ [Symbol.zero])
    ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one)
    (by decide)
    (by
      intro s hs; rcases List.mem_append.1 hs with h | h
      · exact hcodesb s h
      · rw [List.mem_singleton] at h; rw [h]; decide)
    (by
      intro s hs; rcases List.mem_append.1 hs with h | h
      · exact hcodesm s h
      · rw [List.mem_singleton] at h; rw [h]; decide)
    (by
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hcertm s h
        · rw [List.eq_of_mem_replicate h]; decide
      · rw [List.eq_of_mem_replicate h]; decide)
  simp only [List.nil_append] at hRi0 hRi1
  rw [show codes ++ Symbol.zero :: Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
        = (codes ++ [Symbol.zero]) ++ Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
        from by simp] at hRi0
  rw [show (codes ++ [Symbol.zero]) ++ Symbol.one :: Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
        = (codes ++ padCodesL 1) ++ Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
        from by rw [List.append_assoc, show [Symbol.zero] ++ Symbol.one :: Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = padCodesL 1 ++ Symbol.blank :: Symbol.blank ::
            ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          from by rw [show (1:Nat) = 0+1 from rfl, padCodesL_succ, padCodesL]; rfl,
            ← List.append_assoc]] at hRi1
  have htail := padLTail0_drive (codes ++ padCodesL 1) ce ctl g t tF hE1b hE1m hceb hcem hctlb hctlm h8
  exact RunTo.seq hb1 (RunTo.seq hb2 (RunTo.seq hRi0 (RunTo.seq hRi1 htail)))

/-- k=0 both-sides body, **inductive step**. -/
theorem padBothBody0_step (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padBothBody0 (padBothInv codes (ce :: ctl) 0 g (t + 1))
      (padBothInv codes (ce :: ctl) 1 (g + 1) t) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        ((codes ++ padCodesL 1).reverse ++ Symbol.mark :: (padCodesL 1).reverse))
    g Symbol.one (List.replicate t Symbol.one ++ [Symbol.mark]) (by decide)
  rw [show List.replicate g Symbol.blank ++ [Symbol.one] ++ (List.replicate t Symbol.one ++ [Symbol.mark])
        = List.replicate g Symbol.blank ++ List.replicate (t + 1) Symbol.one ++ [Symbol.mark]
        from by rw [List.replicate_succ]; simp [List.append_assoc]] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: ((codes ++ padCodesL 1).reverse ++ Symbol.mark :: (padCodesL 1).reverse)), Symbol.one,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
      = padBothInv codes (ce :: ctl) 1 (g + 1) t := by
    simp [padBothInv, List.append_assoc]
  rw [hout] at h8
  exact padBothBody0_drive codes ce ctl g (t + 1) _ hcodesb hcodesm hceb hcem hctlb hctlm h8

/-- k=0 both-sides body, **last (exit)**. -/
theorem padBothBody0_last (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (g : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunTo padBothBody0 (padBothInv codes (ce :: ctl) 0 g 0)
      (padBothFin codes (ce :: ctl) 1 (g + 1)) := by
  have h8 := walkRightToNonblank_run
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        ((codes ++ padCodesL 1).reverse ++ Symbol.mark :: (padCodesL 1).reverse))
    g Symbol.mark [] (by decide)
  rw [show List.replicate g Symbol.blank ++ [Symbol.mark] ++ ([] : List Symbol)
        = List.replicate g Symbol.blank ++ List.replicate 0 Symbol.one ++ [Symbol.mark]
        from by simp] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: ((codes ++ padCodesL 1).reverse ++ Symbol.mark :: (padCodesL 1).reverse)), Symbol.mark, []⟩ : Tape)
      = padBothFin codes (ce :: ctl) 1 (g + 1) := by
    simp [padBothFin, List.append_assoc]
  rw [hout] at h8
  exact padBothBody0_drive codes ce ctl g 0 _ hcodesb hcodesm hceb hcem hctlb hctlm h8

-- ============================================================================
-- runtimePadBoth — the full BOTH-SIDES pad machine from the raw markedDecode
-- layout: count the cert (tallyCertM), reposition onto the first tally `one`
-- (padRConnect; padRInv = padBothInv at k=0), run the k=0 first iteration
-- (padBothBody0), then the both-sides loop (padBothLoop). Inserts `padCodesL M`
-- pad pairs BOTH before the flag and after the codes, M = cert.length.
-- ============================================================================

def runtimePadBoth := seq tallyCertM (seq padRConnect (seq padBothBody0 padBothLoop))

/-- `padRInv` and `padBothInv` coincide at `k = 0` (`padCodesL 0 = []`). -/
theorem padRInv_eq_padBothInv (codes cert : List Symbol) (g t : Nat) :
    padRInv codes cert g t = padBothInv codes cert 0 g t := by
  simp [padRInv, padBothInv, padCodesL]

/-- **The full both-sides pad runs to completion.** From the raw layout
    `⟨[], mark, codes ++ blank::blank::cert⟩` it inserts `padCodesL M` on each side
    (M = cert.length), reaching `padBothFin codes cert M (M+1)`: head on the far-right
    boundary `mark`, cert in place, the consumed tally collapsed to `blank^(M+1)`. -/
theorem runtimePadBoth_run (c0 : Symbol) (cs cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hc0b : c0 ≠ Symbol.blank) (hcsb : ∀ s ∈ cs, s ≠ Symbol.blank)
    (hc0m : c0 ≠ Symbol.mark) (hcsm : ∀ s ∈ cs, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunTo runtimePadBoth ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩
      (padBothFin (c0 :: cs) cert cert.length (cert.length + 1)) := by
  have hcert : cert ≠ [] := by intro h; rw [h] at hcr; simp at hcr
  have hcertm : ∀ s ∈ cert, s ≠ Symbol.mark := by
    intro s hs; rcases hcertbit s hs with h | h <;> rw [h] <;> decide
  have hcdsb : ∀ s ∈ (c0 :: cs), s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hc0b
    · exact hcsb s h
  have hcdsm : ∀ s ∈ (c0 :: cs), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hc0m
    · exact hcsm s h
  -- length facts: M = cert.length ≥ 2.
  have hM2 : 2 ≤ cert.length := by
    have : cert.length = w.length + 2 := by
      have := congrArg List.length hcr; simpa [List.length_reverse] using this
    omega
  obtain ⟨ce, ctl, hcc⟩ : ∃ a b, cert = a :: b := by
    cases cert with | nil => exact absurd rfl hcert | cons a b => exact ⟨a, b, rfl⟩
  subst hcc
  have hceb : ce ≠ Symbol.blank := hcertb ce (by simp)
  have hcem : ce ≠ Symbol.mark := hcertm ce (by simp)
  have hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank := fun s hs => hcertb s (by simp [hs])
  have hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark := fun s hs => hcertm s (by simp [hs])
  -- the three pieces
  have h1 := tallyCertM_run c0 cs (ce :: ctl) cur cur' w hcr hc0b hcsb hcertb hcertbit
  have h2 := padRConnect_run c0 cs (ce :: ctl) hcertb hcert
  rw [padRInv_eq_padBothInv] at h2
  -- (ce::ctl).length = ctl.length + 1 ≥ 2, so ctl.length ≥ 1; M - 1 = ctl.length = (ctl.length-1)+1.
  have hctl_len : 1 ≤ ctl.length := by simp at hM2 ⊢; omega
  -- the k=0 first iteration: t = (ce::ctl).length - 1 = ctl.length = (ctl.length - 1) + 1
  have hlensub : (ce :: ctl).length - 1 = (ctl.length - 1) + 1 := by simp; omega
  rw [hlensub] at h2
  have h3 := padBothBody0_step (c0 :: cs) ce ctl 1 (ctl.length - 1)
    hcdsb hcdsm hceb hcem hctlb hctlm
  -- the loop on the remaining ones
  have h4 := padBothLoop_run (c0 :: cs) (ce :: ctl) 0 2 (ctl.length - 1)
    hcdsb hcdsm hcertb hcertm hcert
  -- rewrite h4's indices: 0 + (ctl.length-1) + 2 = (ce::ctl).length; 2 + (ctl.length-1) + 1 = (ce::ctl).length + 1
  have hk : 0 + (ctl.length - 1) + 2 = (ce :: ctl).length := by simp; omega
  have hg : 2 + (ctl.length - 1) + 1 = (ce :: ctl).length + 1 := by simp; omega
  rw [show (0 : Nat) + 1 = 1 from rfl, hk, hg] at h4
  exact RunTo.seq h1 (RunTo.seq h2 (RunTo.seq h3 h4))

-- ============================================================================
-- padCleanup — convert `padBothFin`'s far-right boundary layout into the
-- `fullPad`-form. Erase the boundary `mark`, walk left over the consumed-tally
-- blanks to the last cert cell, step right and write the `[one]` driver-exhaustion
-- sentinel right after cert, then walk left back to the flag. The leftover
-- `blank^g` lands AFTER `[one]` (outside the cert bitstring) — dropped later by
-- `accepts_TapeEquiv` (route c).
-- ============================================================================

def padCleanup :=
  seq (writeAndHalt Symbol.blank Direction.stay)
    (seq walkLeftToNonblank
      (seq moveRightOnce
        (seq (writeAndHalt Symbol.one Direction.stay) walkLeftToMark)))

/-- **The cleanup runs from `padBothFin` to the `fullPad`-form (with trailing blanks).**
    `Lpad` = the left pad `(padCodesL k).reverse`, `Rcodes` = the right region
    `codes ++ padCodesL k`. -/
theorem padCleanup_run (Lpad Rcodes cert : List Symbol) (cur : Symbol) (crest : List Symbol) (g : Nat)
    (hcr : cert.reverse = cur :: crest)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark)
    (hRcodesm : ∀ s ∈ Rcodes, s ≠ Symbol.mark) :
    RunTo padCleanup
      ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
          (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.mark, []⟩
      ⟨Lpad, Symbol.mark, Rcodes ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.one :: List.replicate g Symbol.blank)⟩ := by
  have hcurb : cur ≠ Symbol.blank := hcertb cur (by rw [← List.mem_reverse, hcr]; simp)
  -- step a: erase the boundary mark.
  have ha : RunTo (writeAndHalt Symbol.blank Direction.stay)
      ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
          (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.mark, []⟩
      ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
          (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.blank, []⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay)
      (step_writeAndHalt Symbol.blank Direction.stay
        ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
            (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.mark, []⟩)
    rwa [show applyMove ((⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
            (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.mark, []⟩ : Tape).write Symbol.blank) Direction.stay
        = ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
            (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.blank, []⟩
        from by simp [Tape.write, applyMove]] at h
  -- step b: walk left over the trailing blanks to the last cert cell `cur`.
  have hb : RunTo walkLeftToNonblank
      ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
          (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.blank, []⟩
      ⟨crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad), cur,
        List.replicate (g + 1) Symbol.blank⟩ := by
    have h := walkLeftToNonblank_run [] g cur
      (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)) hcurb
    rw [show List.replicate g Symbol.blank ++ [cur] ++ (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad))
          = List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)
          from by rw [hcr]; simp [List.append_assoc]] at h
    rwa [List.append_nil] at h
  -- step c: step right onto the first trailing blank.
  have hc : RunTo moveRightOnce
      ⟨crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad), cur,
        List.replicate (g + 1) Symbol.blank⟩
      ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
        List.replicate g Symbol.blank⟩ := by
    have h := RunTo.ofStep moveRightOnce (step_moveRightOnce
      ⟨crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad), cur,
        List.replicate (g + 1) Symbol.blank⟩)
    rwa [show (⟨crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad), cur,
            List.replicate (g + 1) Symbol.blank⟩ : Tape).moveRight
        = ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
            List.replicate g Symbol.blank⟩
        from by rw [List.replicate_succ]; simp [Tape.moveRight]] at h
  -- step d: write the `[one]` sentinel.
  have hd : RunTo (writeAndHalt Symbol.one Direction.stay)
      ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
        List.replicate g Symbol.blank⟩
      ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.one,
        List.replicate g Symbol.blank⟩ := by
    have h := RunTo.ofStep (writeAndHalt Symbol.one Direction.stay)
      (step_writeAndHalt Symbol.one Direction.stay
        ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
          List.replicate g Symbol.blank⟩)
    rwa [show applyMove ((⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
            List.replicate g Symbol.blank⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.one,
            List.replicate g Symbol.blank⟩
        from by simp [Tape.write, applyMove]] at h
  -- step e: walk left back to the flag.
  have he : RunTo walkLeftToMark
      ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.one,
        List.replicate g Symbol.blank⟩
      ⟨Lpad, Symbol.mark, Rcodes ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.one :: List.replicate g Symbol.blank)⟩ := by
    have hpre_m : ∀ s ∈ cert.reverse ++ Symbol.blank :: Symbol.blank :: Rcodes.reverse, s ≠ Symbol.mark := by
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · exact hcertm s (List.mem_reverse.1 h)
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · rcases List.mem_cons.1 h with h | h
          · rw [h]; decide
          · exact hRcodesm s (List.mem_reverse.1 h)
    have h := walkLeftToMark_run (cert.reverse ++ Symbol.blank :: Symbol.blank :: Rcodes.reverse)
      (List.replicate g Symbol.blank) Symbol.one Lpad (by decide) hpre_m
    rw [show (cert.reverse ++ Symbol.blank :: Symbol.blank :: Rcodes.reverse) ++ Symbol.mark :: Lpad
          = cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad))
          from by rw [hcr]; simp [List.append_assoc]] at h
    rwa [show (cert.reverse ++ Symbol.blank :: Symbol.blank :: Rcodes.reverse).reverse ++ Symbol.one :: List.replicate g Symbol.blank
          = Rcodes ++ Symbol.blank :: Symbol.blank :: (cert ++ Symbol.one :: List.replicate g Symbol.blank)
          from by simp [List.reverse_append, List.reverse_reverse, List.append_assoc]] at h
  exact RunTo.seq ha (RunTo.seq hb (RunTo.seq hc (RunTo.seq hd he)))

-- ============================================================================
-- runtimePad — the full runtime pad: both-sides pad then cleanup. Reproduces the
-- `fullPad M` output up to trailing blanks after the `[one]` sentinel.
-- ============================================================================

def runtimePad := seq runtimePadBoth padCleanup

/-- **The runtime pad reaches the `fullPad`-form** (trailing blanks after `[one]`).
    From `⟨[], mark, codes ++ blank::blank::cert⟩` (`codes = c0::cs`), inserts
    `padCodesL M` on each side and appends the `[one]` sentinel, M = cert.length. -/
theorem runtimePad_run (c0 : Symbol) (cs cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hc0b : c0 ≠ Symbol.blank) (hcsb : ∀ s ∈ cs, s ≠ Symbol.blank)
    (hc0m : c0 ≠ Symbol.mark) (hcsm : ∀ s ∈ cs, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunTo runtimePad ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨(padCodesL cert.length).reverse, Symbol.mark,
        ((c0 :: cs) ++ padCodesL cert.length) ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.one :: List.replicate (cert.length + 1) Symbol.blank)⟩ := by
  have hcertm : ∀ s ∈ cert, s ≠ Symbol.mark := by
    intro s hs; rcases hcertbit s hs with h | h <;> rw [h] <;> decide
  have hRcodesm : ∀ s ∈ (c0 :: cs) ++ padCodesL cert.length, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; exact hc0m
      · exact hcsm s h
    · intro heq; exact flatMap_code_ne_mark _ (heq ▸ h)
  have h1 := runtimePadBoth_run c0 cs cert cur cur' w hcr hc0b hcsb hc0m hcsm hcertb hcertbit
  have h2 := padCleanup_run (padCodesL cert.length).reverse ((c0 :: cs) ++ padCodesL cert.length)
    cert cur (cur' :: w) (cert.length + 1) hcr hcertb hcertm hRcodesm
  -- padBothFin's tape = padCleanup's input
  exact RunTo.seq h1 h2

/-- `runtimePad_run` with `codes` a general nonempty list (instead of `c0 :: cs`). -/
theorem runtimePad_run' (codes cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcodes : codes ≠ []) (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank)
    (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunTo runtimePad ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨(padCodesL cert.length).reverse, Symbol.mark,
        (codes ++ padCodesL cert.length) ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.one :: List.replicate (cert.length + 1) Symbol.blank)⟩ := by
  obtain ⟨c0, cs, rfl⟩ : ∃ a b, codes = a :: b := by
    cases codes with | nil => exact absurd rfl hcodes | cons a b => exact ⟨a, b, rfl⟩
  exact runtimePad_run c0 cs cert cur cur' w hcr
    (hcodesb c0 (by simp)) (fun s hs => hcodesb s (by simp [hs]))
    (hcodesm c0 (by simp)) (fun s hs => hcodesm s (by simp [hs])) hcertb hcertbit

/-- **`markedDecode · runtimePad · setupQ` produces the loop start config** (with the
    cert region polluted by trailing blanks after the `[one]` sentinel — dropped by
    `accepts_TapeEquiv`). Runtime pad amount `M = cert.length`. Needs `2 ≤ |cert|`. -/
theorem decodeRuntimePadSetup_run (ntm : EffNTM n) (b : Bit) (bs cert : BitString)
    (hcert2 : 2 ≤ cert.length) :
    RunTo (seq markedDecode (seq runtimePad (setupQ ntm.start)))
      (initTape (encodeSD (b :: bs) cert))
      (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol).length) 0
        (cert.map bitToSymbol ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol).length + 1) Symbol.blank)) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (cert.map bitToSymbol).length := ⟨_, rfl⟩
  rw [← hM]
  have hlen : M = cert.length := by rw [hM]; simp
  have hcodesb : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.blank := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_blank _ (heq ▸ h)
    · exact flatMap_code_ne_blank _ (heq ▸ h)
  have hcodesm : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.mark := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_mark _ (heq ▸ h)
    · exact flatMap_code_ne_mark _ (heq ▸ h)
  have hcodesne : code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code ≠ [] := by
    intro h; have := congrArg List.length h; simp [code_length] at this
  have hcertb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hcertbit : ∀ s ∈ cert.map bitToSymbol, s = Symbol.zero ∨ s = Symbol.one := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> simp [bitToSymbol]
  -- ≥2 ⇒ reversed cert.map = cur :: cur' :: w
  obtain ⟨cur, cur', w, hcr⟩ : ∃ cur cur' w, (cert.map bitToSymbol).reverse = cur :: cur' :: w := by
    rcases h : (cert.map bitToSymbol).reverse with _ | ⟨a, _ | ⟨b', rest⟩⟩
    · exfalso; have hh := congrArg List.length h
      simp only [List.length_reverse, List.length_map, List.length_cons, List.length_nil] at hh; omega
    · exfalso; have hh := congrArg List.length h
      simp only [List.length_reverse, List.length_map, List.length_cons, List.length_nil] at hh; omega
    · exact ⟨a, b', rest, rfl⟩
  -- marked layout
  have hlay_in : layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)
      = ⟨[], Symbol.mark, (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
          ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩ := by
    unfold layoutTape2; simp [initTape, List.append_assoc]
  -- runtimePad output (pollluted cert region)
  have hpad := runtimePad_run' (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol) cur cur' w hcodesne hcodesb hcodesm hcr hcertb hcertbit
  rw [← hM] at hpad
  -- setupQ
  have hsetup := setupQ_run (n := n) ntm.start (padCodesL M)
    ((bs.map bitToSymbol).flatMap code ++ padCodesL M)
    (cert.map bitToSymbol ++ Symbol.one :: List.replicate (M + 1) Symbol.blank)
    (bitToSymbol b) (padCodesL_ne_blank M)
  -- cfgTapeOf (padTape) in cfgTape form
  have hcfg : cfgTapeOf ntm.start (padTape (initTape (b :: bs)) M) 0
        (cert.map bitToSymbol ++ Symbol.one :: List.replicate (M + 1) Symbol.blank)
      = cfgTape ntm.start (padCodesL M) (bitToSymbol b)
          ((bs.map bitToSymbol).flatMap code ++ padCodesL M) 0
          (cert.map bitToSymbol ++ Symbol.one :: List.replicate (M + 1) Symbol.blank) := by
    unfold cfgTapeOf padTape padCodesL; simp [initTape, List.flatMap_append, List.append_assoc]
  rw [show (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code) ++ padCodesL M
        = code (bitToSymbol b) ++ ((bs.map bitToSymbol).flatMap code ++ padCodesL M) from by
      simp [List.append_assoc]] at hpad
  rw [hcfg]
  exact RunTo.seq (decodeToLayout b bs cert) (RunTo.seq (hlay_in ▸ hpad) hsetup)

/-- `is.length ≤ |encodeChoiceSeq is|` (each index contributes `≥ 1` bit). -/
theorem length_le_encodeChoiceSeq (cs : ChoiceSeq) : cs.length ≤ (encodeChoiceSeq cs).length := by
  induction cs with
  | nil => simp [encodeChoiceSeq]
  | cons a as ih =>
      have ha : (encodeNat a).length = a + 1 := by simp [encodeNat]
      simp only [encodeChoiceSeq, List.flatMap_cons, List.length_append, List.length_cons] at *
      omega

/-- **The cert region tolerates trailing blanks (route c).** Appending blanks to the
    cert region of a `cfgTapeOf` yields a `TapeEquiv` tape (the cert sits at the END of
    the right side, so the trailing blanks are invisible to `getAt`). -/
theorem cfgTapeOf_trailing_blank_TapeEquiv (q : Fin n) (t : Tape) (Kc r : Nat) (cert : List Symbol) :
    Tape.TapeEquiv (cfgTapeOf q t Kc (cert ++ List.replicate r Symbol.blank)) (cfgTapeOf q t Kc cert) := by
  unfold cfgTapeOf cfgTape
  rw [show cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc
            (cert ++ List.replicate r Symbol.blank)
        = cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc cert
            ++ List.replicate r Symbol.blank
        from by simp [cfgList, List.append_assoc]]
  obtain ⟨a, as, hL⟩ : ∃ a as,
      cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc cert = a :: as := by
    rcases h : cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc cert with _ | ⟨a, as⟩
    · exfalso; simp [cfgList, List.append_eq_nil_iff] at h
    · exact ⟨a, as, rfl⟩
  rw [hL]
  refine ⟨rfl, Tape.ListEquiv.refl _, ?_⟩
  show Tape.ListEquiv ((a :: as ++ List.replicate r Symbol.blank).tail) (a :: as).tail
  simp only [List.cons_append, List.tail_cons]
  exact (ListEquiv_append_blanks as r).symm

-- ============================================================================
-- verifierRT — the verifier with the RUNTIME pad (pad amount = cert.length).
-- Drop-in analog of `verifierP` with `runtimePad` in place of `fullPad P`.
-- ============================================================================

def verifierRT (ntm : EffNTM n) (D : Nat) :=
  seq (seq markedDecode (seq runtimePad (setupQ ntm.start)))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)

/-- **Runtime-verifier soundness.** If `verifierRT` halt-accepts on
    `initTape (encodeSD (b::bs) cert)` (`2 ≤ |cert|`, decoded indices `< D`), then
    `nAccepts_eff ntm (b::bs)`. The runtime pad `M = cert.length ≥ |decodeChoiceSeq cert|`
    discharges the pad amount; the trailing blanks after `[one]` are dropped by
    `accepts_TapeEquiv`. -/
theorem verifierRT_sound (D : Nat) (ntm : EffNTM n) (b : Bit) (bs cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hcert2 : 2 ≤ cert.length)
    (hiD : ∀ i ∈ decodeChoiceSeq cert, i < D)
    {K : Nat}
    (hacc : (steps (verifierRT ntm D)
        ⟨MachineState.running (verifierRT ntm D).start, initTape (encodeSD (b :: bs) cert)⟩ K).state
      = MachineState.halted HaltState.accept) :
    nAccepts_eff ntm (b :: bs) := by
  have hMlen : (cert.map bitToSymbol).length = cert.length := by simp
  obtain ⟨k, hk⟩ := seq_accept_decompose (seq markedDecode (seq runtimePad (setupQ ntm.start)))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (initTape (encodeSD (b :: bs) cert))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol).length) 0
      (cert.map bitToSymbol ++ Symbol.one :: List.replicate ((cert.map bitToSymbol).length + 1) Symbol.blank))
    (decodeRuntimePadSetup_run ntm b bs cert hcert2) hacc
  -- bridge polluted → clean via accepts_TapeEquiv
  have hTE : Tape.TapeEquiv
      (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol).length) 0
        (cert.map bitToSymbol ++ Symbol.one :: List.replicate ((cert.map bitToSymbol).length + 1) Symbol.blank))
      (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol).length) 0
        (cert.map bitToSymbol ++ [Symbol.one])) := by
    have h := cfgTapeOf_trailing_blank_TapeEquiv ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol).length)
      0 ((cert.map bitToSymbol).length + 1) (cert.map bitToSymbol ++ [Symbol.one])
    rwa [show (cert.map bitToSymbol ++ [Symbol.one]) ++ List.replicate ((cert.map bitToSymbol).length + 1) Symbol.blank
          = cert.map bitToSymbol ++ Symbol.one :: List.replicate ((cert.map bitToSymbol).length + 1) Symbol.blank
          from by simp] at h
  obtain ⟨k', hk'⟩ := (accepts_TapeEquiv (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (MachineState.running (loop_with_exit (driverLoopBody D ntm) Symbol.mark).start) hTE).1 ⟨k, hk⟩
  have hP : (decodeChoiceSeq cert).length ≤ (cert.map bitToSymbol).length := by
    rw [hMlen]; exact decodeChoiceSeq_length_le cert
  exact loop_accept_imp_nAccepts_arbitrary D ntm (b :: bs) cert (cert.map bitToSymbol).length 0
    hn2 hD hiD hP (config_state_accept _ hk')

/-- **Runtime-verifier soundness, NO index bound (`hDf : ntm.fanout ≤ D`).** Like
    `verifierRT_sound` but valid for ANY `cert` (`2 ≤ |cert|`) regardless of its decoded indices —
    via `loop_accept_imp_nAccepts_gen` (the loop rejects on any index `≥ D`). The remaining
    backward-direction restriction is only `2 ≤ |cert|` (the `tallyCertM` pad requirement). -/
theorem verifierRT_sound_gen (D : Nat) (ntm : EffNTM n) (b : Bit) (bs cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D) (hcert2 : 2 ≤ cert.length)
    {K : Nat}
    (hacc : (steps (verifierRT ntm D)
        ⟨MachineState.running (verifierRT ntm D).start, initTape (encodeSD (b :: bs) cert)⟩ K).state
      = MachineState.halted HaltState.accept) :
    nAccepts_eff ntm (b :: bs) := by
  have hMlen : (cert.map bitToSymbol).length = cert.length := by simp
  obtain ⟨k, hk⟩ := seq_accept_decompose (seq markedDecode (seq runtimePad (setupQ ntm.start)))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (initTape (encodeSD (b :: bs) cert))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol).length) 0
      (cert.map bitToSymbol ++ Symbol.one :: List.replicate ((cert.map bitToSymbol).length + 1) Symbol.blank))
    (decodeRuntimePadSetup_run ntm b bs cert hcert2) hacc
  have hTE : Tape.TapeEquiv
      (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol).length) 0
        (cert.map bitToSymbol ++ Symbol.one :: List.replicate ((cert.map bitToSymbol).length + 1) Symbol.blank))
      (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol).length) 0
        (cert.map bitToSymbol ++ [Symbol.one])) := by
    have h := cfgTapeOf_trailing_blank_TapeEquiv ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol).length)
      0 ((cert.map bitToSymbol).length + 1) (cert.map bitToSymbol ++ [Symbol.one])
    rwa [show (cert.map bitToSymbol ++ [Symbol.one]) ++ List.replicate ((cert.map bitToSymbol).length + 1) Symbol.blank
          = cert.map bitToSymbol ++ Symbol.one :: List.replicate ((cert.map bitToSymbol).length + 1) Symbol.blank
          from by simp] at h
  obtain ⟨k', hk'⟩ := (accepts_TapeEquiv (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (MachineState.running (loop_with_exit (driverLoopBody D ntm) Symbol.mark).start) hTE).1 ⟨k, hk⟩
  have hP : (decodeChoiceSeq cert).length ≤ (cert.map bitToSymbol).length := by
    rw [hMlen]; exact decodeChoiceSeq_length_le cert
  exact loop_accept_imp_nAccepts_gen D ntm (b :: bs) cert (cert.map bitToSymbol).length 0
    hn2 hD hDf hP (config_state_accept _ hk')

/-- **Runtime-verifier completeness.** If replaying `is` from `initConfig` accepts
    (indices `< D`, `2 ≤ |encodeChoiceSeq is|`), then `verifierRT` halt-ACCEPTS on
    `initTape (encodeSD (b::bs) (encodeChoiceSeq is))`. The trailing blanks after
    `[one]` are absorbed into `nAccepts_imp_loop_accept`'s free `more`. -/
theorem verifierRT_complete (D : Nat) (ntm : EffNTM n) (b : Bit) (bs : BitString) (is : List Nat)
    (hn2 : 2 ≤ n) (hcert2 : 2 ≤ (encodeChoiceSeq is).length)
    (hiD : ∀ i ∈ is, i < D)
    (hacc_init : (ntm.runChoices (EffNTM.initConfig ntm (b :: bs)) is).state
      = MachineState.halted HaltState.accept) :
    ∃ K, (steps (verifierRT ntm D)
        ⟨MachineState.running (verifierRT ntm D).start,
          initTape (encodeSD (b :: bs) (encodeChoiceSeq is))⟩ K).state
      = MachineState.halted HaltState.accept := by
  have hMlen : (( encodeChoiceSeq is).map bitToSymbol).length = (encodeChoiceSeq is).length := by simp
  have hP : is.length ≤ ((encodeChoiceSeq is).map bitToSymbol).length := by
    rw [hMlen]; exact length_le_encodeChoiceSeq is
  obtain ⟨Mstep, ta, hloop⟩ := nAccepts_imp_loop_accept D ntm (b :: bs) is
    ((encodeChoiceSeq is).map bitToSymbol).length 0
    (Symbol.one :: List.replicate (((encodeChoiceSeq is).map bitToSymbol).length + 1) Symbol.blank)
    hn2 hiD hP hacc_init
  have hchain := decodeRuntimePadSetup_run ntm b bs (encodeChoiceSeq is) hcert2
  -- (encodeChoiceSeq is).map = encSym is
  rw [encodeChoiceSeq_map_bitToSymbol is] at hchain hloop
  exact seq_accept_compose (seq markedDecode (seq runtimePad (setupQ ntm.start)))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (initTape (encodeSD (b :: bs) (encodeChoiceSeq is)))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (encSym is).length) 0
      (encSym is ++ Symbol.one :: List.replicate ((encSym is).length + 1) Symbol.blank))
    hchain (congrArg Config.state hloop)

-- ============================================================================
-- Packaging — forward direction: nAccepts_eff ⇒ a short cert the runtime verifier
-- accepts. The forward cert `encodeChoiceSeq cs` is padded with `[0,0]` so that
-- `2 ≤ |cert|` (the `tallyCertM` requirement); padding keeps the run accepting
-- (`runChoices_halted` stickiness) and adds ≤ 2 to the length.
-- ============================================================================

/-- `encodeChoiceSeq` distributes over append. -/
theorem encodeChoiceSeq_append (cs ds : ChoiceSeq) :
    encodeChoiceSeq (cs ++ ds) = encodeChoiceSeq cs ++ encodeChoiceSeq ds := by
  simp [encodeChoiceSeq, List.flatMap_append]

/-- **Forward packaging.** Given the poly cert-short data (`q`/`hq` from
    `forward_cert_short`) and `nAccepts_eff ntm (b::bs)`, the runtime verifier accepts
    `encodeSD (b::bs) cert` for a cert of length `≤ q|input| + 2`. (`2 ≤ n`,
    `ntm.fanout ≤ D`, `1 ≤ D`.) -/
theorem verifierRT_complete_of_nAccepts (ntm : EffNTM n) (b : Bit) (bs : BitString) (D : Nat)
    (hn2 : 2 ≤ n) (hDf : ntm.fanout ≤ D) (hD1 : 1 ≤ D)
    (q : Polynomial)
    (hq : ∀ input, nAccepts_eff ntm input →
      ∃ cs : ChoiceSeq, (encodeChoiceSeq cs).length ≤ Polynomial.eval q input.length ∧
        (∀ i ∈ cs, i < ntm.fanout) ∧
        (ntm.runChoices (EffNTM.initConfig ntm input) cs).state = MachineState.halted HaltState.accept)
    (hnacc : nAccepts_eff ntm (b :: bs)) :
    ∃ cert : BitString,
      cert.length ≤ Polynomial.eval (Polynomial.add q [2]) (b :: bs).length ∧
      accepts (verifierRT ntm D) (encodeSD (b :: bs) cert) := by
  obtain ⟨cs, hlen, hbnd, hrun⟩ := hq (b :: bs) hnacc
  refine ⟨encodeChoiceSeq (cs ++ [0, 0]), ?_, ?_⟩
  · -- length bound
    rw [encodeChoiceSeq_append, List.length_append, Polynomial.eval_add]
    have h2 : (encodeChoiceSeq [0, 0]).length = 2 := by decide
    have : Polynomial.eval [2] (b :: bs).length = 2 := by simp [Polynomial.eval]
    omega
  · -- the padded run still accepts; ≥2; indices < D
    have hrun' : (ntm.runChoices (EffNTM.initConfig ntm (b :: bs)) (cs ++ [0, 0])).state
        = MachineState.halted HaltState.accept := by
      rw [EffNTM.runChoices_append, EffNTM.runChoices_halted ntm _ [0, 0] hrun]; exact hrun
    have hiD : ∀ i ∈ cs ++ [0, 0], i < D := by
      intro i hi; rcases List.mem_append.1 hi with h | h
      · exact Nat.lt_of_lt_of_le (hbnd i h) hDf
      · have : i = 0 := by simpa using h
        omega
    have hcert2 : 2 ≤ (encodeChoiceSeq (cs ++ [0, 0])).length := by
      rw [encodeChoiceSeq_append, List.length_append]
      have h2 : (encodeChoiceSeq [0, 0]).length = 2 := by decide
      omega
    obtain ⟨K, hK⟩ := verifierRT_complete D ntm b bs (cs ++ [0, 0]) hn2 hcert2 hiD hrun'
    exact ⟨K, hK⟩

-- ============================================================================
-- certPad2 — the |cert|<2 fix (route b): append [zero,zero] to the cert region so
-- the runtime pad's tallyCertM (which needs |cert|≥2) ALWAYS applies. The two dummy
-- zero cells decode to two index-0 choice blocks AFTER the real cert; the driver
-- loop accepts/rejects on the real prefix, so they're semantically harmless. The
-- navigation `walkRightToBlank·moveRight·moveRight·walkRightToBlank` reaches the
-- cert end UNIFORMLY (for |cert|=0, the 2nd walkRightToBlank halts at once on the
-- already-blank head).
-- ============================================================================

def certPad2 :=
  seq walkRightToBlank (seq moveRightOnce
    (seq (seq moveRightOnce walkRightToBlank)
      (seq (writeAndHalt Symbol.zero Direction.stay)
        (seq moveRightOnce (seq (writeAndHalt Symbol.zero Direction.stay) walkLeftToMark)))))

/-- **`certPad2` appends `[zero,zero]` to the cert region** (uniformly in `|cert|`). -/
theorem certPad2_run (codes cert : List Symbol)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark) :
    RunTo certPad2 ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          (cert ++ [Symbol.zero, Symbol.zero])⟩ := by
  have mr : ∀ (cfg out : Tape), out = cfg.moveRight → RunTo moveRightOnce cfg out := by
    intro cfg out h; subst h; exact RunTo.ofStep moveRightOnce (step_moveRightOnce cfg)
  have wz : ∀ (cfg out : Tape), out = applyMove (cfg.write Symbol.zero) Direction.stay →
      RunTo (writeAndHalt Symbol.zero Direction.stay) cfg out := by
    intro cfg out h; subst h; exact RunTo.ofStep (writeAndHalt Symbol.zero Direction.stay)
      (step_writeAndHalt Symbol.zero Direction.stay cfg)
  -- s1: walk right over codes to the 1st separator blank
  have s1 : RunTo walkRightToBlank ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨codes.reverse ++ [Symbol.mark], Symbol.blank, Symbol.blank :: cert⟩ :=
    walkRightToBlank_interior_run [] codes (Symbol.blank :: cert) Symbol.mark (by decide) hcodesb
  -- s2: move onto the 2nd separator blank
  have s2 : RunTo moveRightOnce ⟨codes.reverse ++ [Symbol.mark], Symbol.blank, Symbol.blank :: cert⟩
      ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, cert⟩ :=
    mr _ _ (by simp [Tape.moveRight])
  -- s34: move into the cert region and walk to the blank just past cert (uniform in |cert|)
  have s34 : RunTo (seq moveRightOnce walkRightToBlank)
      ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, cert⟩
      ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]),
        Symbol.blank, []⟩ := by
    cases cert with
    | nil =>
        have hs3 : RunTo moveRightOnce ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, []⟩
            ⟨Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, []⟩ :=
          mr _ _ (by simp [Tape.moveRight])
        have hs4 : RunTo walkRightToBlank
            ⟨Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, []⟩
            ⟨Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, []⟩ := by
          refine RunTo.ofStep walkRightToBlank ?_
          rfl
        simpa using RunTo.seq hs3 hs4
    | cons c0 cs =>
        have hc0b : c0 ≠ Symbol.blank := hcertb c0 (by simp)
        have hcsb : ∀ s ∈ cs, s ≠ Symbol.blank := fun s hs => hcertb s (by simp [hs])
        have hs3 : RunTo moveRightOnce ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, c0 :: cs⟩
            ⟨Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), c0, cs⟩ :=
          mr _ _ (by simp [Tape.moveRight])
        have hs4 := walkRightToBlank_run_gen (Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]))
          cs c0 hc0b hcsb
        refine RunTo.seq hs3 ?_
        rw [show cs.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]))
              = (c0 :: cs).reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark])
              from by simp] at hs4
        exact hs4
  -- s5: write the first dummy zero
  have s5 : RunTo (writeAndHalt Symbol.zero Direction.stay)
      ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, []⟩
      ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.zero, []⟩ :=
    wz _ _ (by simp [Tape.write, applyMove])
  -- s6: move right onto the implicit blank
  have s6 : RunTo moveRightOnce
      ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.zero, []⟩
      ⟨Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark])), Symbol.blank, []⟩ :=
    mr _ _ (by simp [Tape.moveRight])
  -- s7: write the second dummy zero
  have s7 : RunTo (writeAndHalt Symbol.zero Direction.stay)
      ⟨Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark])), Symbol.blank, []⟩
      ⟨Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark])), Symbol.zero, []⟩ :=
    wz _ _ (by simp [Tape.write, applyMove])
  -- s8: walk left back to the flag
  have s8 : RunTo walkLeftToMark
      ⟨Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark])), Symbol.zero, []⟩
      ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.zero, Symbol.zero])⟩ := by
    have hpre_m : ∀ s ∈ Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse),
        s ≠ Symbol.mark := by
      intro s hs
      rcases List.mem_cons.1 hs with h | h
      · rw [h]; decide
      · rcases List.mem_append.1 h with h | h
        · exact hcertm s (List.mem_reverse.1 h)
        · rcases List.mem_cons.1 h with h | h
          · rw [h]; decide
          · rcases List.mem_cons.1 h with h | h
            · rw [h]; decide
            · exact hcodesm s (List.mem_reverse.1 h)
    have h := walkLeftToMark_run (Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse))
      [] Symbol.zero [] (by decide) hpre_m
    rw [show (Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)) ++ Symbol.mark :: []
          = Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]))
          from by simp] at h
    rwa [show (Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)).reverse ++ Symbol.zero :: []
          = codes ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.zero, Symbol.zero])
          from by simp [List.reverse_append, List.append_assoc]] at h
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s34 (RunTo.seq s5 (RunTo.seq s6 (RunTo.seq s7 s8)))))

-- ============================================================================
-- verifierRT2 — the verifier with the certPad2 prefix (effective cert ≥ 2 always),
-- so soundness holds for ALL certs (no |cert|≥2 restriction).
-- ============================================================================

def verifierRT2 (ntm : EffNTM n) (D : Nat) :=
  seq (seq markedDecode (seq certPad2 (seq runtimePad (setupQ ntm.start))))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)

/-- **`markedDecode · certPad2 · runtimePad · setupQ` produces the loop start config**, with the
    effective cert region `cert.map ++ [zero,zero]` (always `≥ 2`, so `runtimePad` applies for ANY
    `cert`). Pad amount `M = |cert| + 2`. -/
theorem decodeRuntimePadSetup2_run (ntm : EffNTM n) (b : Bit) (bs cert : BitString) :
    RunTo (seq markedDecode (seq certPad2 (seq runtimePad (setupQ ntm.start))))
      (initTape (encodeSD (b :: bs) cert))
      (cfgTapeOf ntm.start
        (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length := ⟨_, rfl⟩
  rw [← hM]
  have hcodesb : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.blank := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_blank _ (heq ▸ h)
    · exact flatMap_code_ne_blank _ (heq ▸ h)
  have hcodesm : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.mark := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_mark _ (heq ▸ h)
    · exact flatMap_code_ne_mark _ (heq ▸ h)
  have hcodesne : code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code ≠ [] := by
    intro h; have := congrArg List.length h; simp [code_length] at this
  -- cert.map facts
  have hmapb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hmapm : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  -- cert' = cert.map ++ [zero,zero] facts (always length ≥ 2)
  have hcertb : ∀ s ∈ cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero], s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hmapb s h
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; decide
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · simp at h
  have hcertbit : ∀ s ∈ cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero],
      s = Symbol.zero ∨ s = Symbol.one := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · rw [List.mem_map] at h; obtain ⟨x, _, rfl⟩ := h; cases x <;> simp [bitToSymbol]
    · rcases List.mem_cons.1 h with h | h
      · left; rw [h]
      · rcases List.mem_cons.1 h with h | h
        · left; rw [h]
        · simp at h
  have hcr : (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).reverse
      = Symbol.zero :: Symbol.zero :: (cert.map bitToSymbol).reverse := by
    simp [List.reverse_append]
  -- marked layout
  have hlay_in : layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)
      = ⟨[], Symbol.mark, (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
          ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩ := by
    unfold layoutTape2; simp [initTape, List.append_assoc]
  -- certPad2: append [zero,zero]
  have hpad2 := certPad2_run (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol) hcodesb hcodesm hmapb hmapm
  -- runtimePad on the padded cert region
  have hpad := runtimePad_run' (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) Symbol.zero Symbol.zero
    (cert.map bitToSymbol).reverse hcodesne hcodesb hcodesm hcr hcertb hcertbit
  rw [← hM] at hpad
  -- setupQ
  have hsetup := setupQ_run (n := n) ntm.start (padCodesL M)
    ((bs.map bitToSymbol).flatMap code ++ padCodesL M)
    ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one :: List.replicate (M + 1) Symbol.blank)
    (bitToSymbol b) (padCodesL_ne_blank M)
  have hcfg : cfgTapeOf ntm.start (padTape (initTape (b :: bs)) M) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one :: List.replicate (M + 1) Symbol.blank)
      = cfgTape ntm.start (padCodesL M) (bitToSymbol b)
          ((bs.map bitToSymbol).flatMap code ++ padCodesL M) 0
          ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one :: List.replicate (M + 1) Symbol.blank) := by
    unfold cfgTapeOf padTape padCodesL; simp [initTape, List.flatMap_append, List.append_assoc]
  rw [show (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code) ++ padCodesL M
        = code (bitToSymbol b) ++ ((bs.map bitToSymbol).flatMap code ++ padCodesL M) from by
      simp [List.append_assoc]] at hpad
  rw [hcfg]
  exact RunTo.seq (decodeToLayout b bs cert) (RunTo.seq (hlay_in ▸ hpad2) (RunTo.seq hpad hsetup))

/-- **Runtime-verifier-2 soundness — ALL certs (no `2≤|cert|`).** The `certPad2` prefix makes the
    effective cert region `cert.map ++ [zero,zero] = (cert ++ [false,false]).map` always `≥ 2`, so
    `runtimePad`/`tallyCertM` apply for ANY `cert`; combined with `verifierRT_sound_gen`'s
    index-freedom, the verifier accepting ⟹ `nAccepts_eff` with NO restriction on `cert`. -/
theorem verifierRT2_sound (D : Nat) (ntm : EffNTM n) (b : Bit) (bs cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D)
    {K : Nat}
    (hacc : (steps (verifierRT2 ntm D)
        ⟨MachineState.running (verifierRT2 ntm D).start, initTape (encodeSD (b :: bs) cert)⟩ K).state
      = MachineState.halted HaltState.accept) :
    nAccepts_eff ntm (b :: bs) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := seq_accept_decompose
    (seq markedDecode (seq certPad2 (seq runtimePad (setupQ ntm.start))))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (initTape (encodeSD (b :: bs) cert))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) M) 0
      ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
        List.replicate (M + 1) Symbol.blank))
    (by rw [hM]; exact decodeRuntimePadSetup2_run ntm b bs cert) hacc
  -- bridge polluted → clean
  have hTE : Tape.TapeEquiv
      (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) M) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one :: List.replicate (M + 1) Symbol.blank))
      (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) M) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ [Symbol.one])) := by
    have h := cfgTapeOf_trailing_blank_TapeEquiv ntm.start (padTape (initTape (b :: bs)) M)
      0 (M + 1) ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ [Symbol.one])
    rwa [show ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ [Symbol.one]) ++ List.replicate (M + 1) Symbol.blank
          = (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one :: List.replicate (M + 1) Symbol.blank
          from by simp] at h
  obtain ⟨k', hk'⟩ := (accepts_TapeEquiv (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (MachineState.running (loop_with_exit (driverLoopBody D ntm) Symbol.mark).start) hTE).1 ⟨k, hk⟩
  -- the effective cert region is `(cert ++ [false,false]).map`
  have hmap : cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero] = (cert ++ [false, false]).map bitToSymbol := by
    rw [List.map_append]; rfl
  rw [hmap] at hk'
  have hP : (decodeChoiceSeq (cert ++ [false, false])).length ≤ M := by
    rw [hM, hmap, show ((cert ++ [false, false]).map bitToSymbol).length = (cert ++ [false, false]).length from by simp]
    exact decodeChoiceSeq_length_le _
  exact loop_accept_imp_nAccepts_gen D ntm (b :: bs) (cert ++ [false, false]) M 0
    hn2 hD hDf hP (config_state_accept _ hk')

/-- **Runtime-verifier-2 completeness — no `2≤|encodeChoiceSeq is|`.** The `[zero,zero]` dummies are
    two extra index-0 blocks AFTER `is`; the loop accepts on the `is` prefix, so they're harmless. -/
theorem verifierRT2_complete (D : Nat) (ntm : EffNTM n) (b : Bit) (bs : BitString) (is : List Nat)
    (hn2 : 2 ≤ n) (hiD : ∀ i ∈ is, i < D)
    (hacc_init : (ntm.runChoices (EffNTM.initConfig ntm (b :: bs)) is).state
      = MachineState.halted HaltState.accept) :
    ∃ K, (steps (verifierRT2 ntm D)
        ⟨MachineState.running (verifierRT2 ntm D).start,
          initTape (encodeSD (b :: bs) (encodeChoiceSeq is))⟩ K).state
      = MachineState.halted HaltState.accept := by
  obtain ⟨M, hM⟩ : ∃ M, M = ((encodeChoiceSeq is).map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length := ⟨_, rfl⟩
  have hP : is.length ≤ M := by
    rw [hM, show ((encodeChoiceSeq is).map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length
          = (encodeChoiceSeq is).length + 2 from by simp]
    exact Nat.le_trans (length_le_encodeChoiceSeq is) (by omega)
  obtain ⟨Mstep, ta, hloop⟩ := nAccepts_imp_loop_accept D ntm (b :: bs) is M 0
    (Symbol.zero :: Symbol.zero :: Symbol.one :: List.replicate (M + 1) Symbol.blank)
    hn2 hiD hP hacc_init
  have hchain := decodeRuntimePadSetup2_run ntm b bs (encodeChoiceSeq is)
  rw [← hM, encodeChoiceSeq_map_bitToSymbol is] at hchain
  refine seq_accept_compose (seq markedDecode (seq certPad2 (seq runtimePad (setupQ ntm.start))))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (initTape (encodeSD (b :: bs) (encodeChoiceSeq is)))
    (cfgTapeOf ntm.start (padTape (initTape (b :: bs)) M) 0
      (encSym is ++ Symbol.zero :: Symbol.zero :: Symbol.one :: List.replicate (M + 1) Symbol.blank))
    ?_ (congrArg Config.state hloop)
  -- align the cert region: (encSym is ++ [zero,zero]) ++ one :: blanks = encSym is ++ zero::zero::one::blanks
  rw [show (encSym is ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one :: List.replicate (M + 1) Symbol.blank
        = encSym is ++ Symbol.zero :: Symbol.zero :: Symbol.one :: List.replicate (M + 1) Symbol.blank
        from by simp] at hchain
  exact hchain

/-- **The verifier iff core (nice case).** For `2 ≤ n`, `input = b::bs`, `D ≥ max(fanout,1)`,
    and the poly cert-short data `q`/`hq` (from `forward_cert_short`):
    `nAccepts_eff ntm (b::bs) ↔ ∃ cert, |cert| ≤ q|input| ∧ accepts (verifierRT2 ntm D) (encodeSD …)`.
    Forward: `forward_cert_short` → `verifierRT2_complete` (cert = `encodeChoiceSeq cs`, no padding —
    `certPad2` handles `≥2` internally). Backward: `verifierRT2_sound` (ANY cert). -/
theorem verifierRT2_iff (ntm : EffNTM n) (b : Bit) (bs : BitString) (D : Nat)
    (hn2 : 2 ≤ n) (hDf : ntm.fanout ≤ D) (hD1 : 1 ≤ D)
    (q : Polynomial)
    (hq : ∀ input, nAccepts_eff ntm input →
      ∃ cs : ChoiceSeq, (encodeChoiceSeq cs).length ≤ Polynomial.eval q input.length ∧
        (∀ i ∈ cs, i < ntm.fanout) ∧
        (ntm.runChoices (EffNTM.initConfig ntm input) cs).state = MachineState.halted HaltState.accept) :
    nAccepts_eff ntm (b :: bs) ↔
      ∃ cert : BitString, cert.length ≤ Polynomial.eval q (b :: bs).length ∧
        accepts (verifierRT2 ntm D) (encodeSD (b :: bs) cert) := by
  constructor
  · intro hnacc
    obtain ⟨cs, hlen, hbnd, hrun⟩ := hq (b :: bs) hnacc
    have hiD : ∀ i ∈ cs, i < D := fun i hi => Nat.lt_of_lt_of_le (hbnd i hi) hDf
    obtain ⟨K, hK⟩ := verifierRT2_complete D ntm b bs cs hn2 hiD hrun
    exact ⟨encodeChoiceSeq cs, hlen, K, hK⟩
  · rintro ⟨cert, _, K, hK⟩
    exact verifierRT2_sound D ntm b bs cert hn2 (by omega) hDf hK

-- ============================================================================
-- §4(3) packaging — the `n < 2` edge case: lift an `EffNTM n` to `≥ 2` states
-- ============================================================================
-- The verifier iff (`verifierRT2_iff`) requires `2 ≤ n` (the unary state region
-- of the loop needs at least two states). `inNP_eff` only gives *some* `n`, so we
-- embed `EffNTM n ↪ EffNTM (n+2)` along the canonical inclusion `Fin n ↪ Fin (n+2)`;
-- the two new states are dead (no choices) and unreachable, so acceptance and
-- accepting-path length are preserved exactly.

namespace EffNTM

/-- The canonical inclusion `Fin n ↪ Fin (n+2)`. -/
def liftIdx {n : Nat} (q : Fin n) : Fin (n + 2) :=
  ⟨q.val, Nat.lt_of_lt_of_le q.isLt (by omega)⟩

/-- Lift a machine state along `liftIdx` (halts are unchanged). -/
def liftState2 {n : Nat} : MachineState n → MachineState (n + 2)
  | MachineState.running q => MachineState.running (liftIdx q)
  | MachineState.halted h  => MachineState.halted h

/-- Lift a transition by lifting its `nextState`. -/
def liftTr2 {n : Nat} (tr : Transition n) : Transition (n + 2) :=
  { nextState := liftState2 tr.nextState, write := tr.write, move := tr.move }

/-- Embed `EffNTM n` into `EffNTM (n+2)`: the original states keep their
    (lifted) transitions; the two new states `n, n+1` are dead and unreachable. -/
def lift2 {n : Nat} (M : EffNTM n) : EffNTM (n + 2) where
  start := liftIdx M.start
  choices := fun q s => if h : q.val < n then (M.choices ⟨q.val, h⟩ s).map liftTr2 else []

/-- Lift a configuration (state lifted, tape unchanged). -/
def liftConfig2 {n : Nat} (c : Config n) : Config (n + 2) :=
  { state := liftState2 c.state, tape := c.tape }

/-- A lifted state is a halt state only if the original was the same halt state. -/
theorem liftState2_halted {n : Nat} {s : MachineState n} {h : HaltState}
    (he : liftState2 s = MachineState.halted h) : s = MachineState.halted h := by
  cases s with
  | running q => simp [liftState2] at he
  | halted h' => simpa [liftState2] using he

/-- The lifted machine's choice list at an image index is the lifted original list. -/
theorem lift2_choices_liftIdx {n : Nat} {M : EffNTM n} (q : Fin n) (s : Symbol) :
    (lift2 M).choices (liftIdx q) s = (M.choices q s).map liftTr2 := by
  show (if h : (liftIdx q).val < n then (M.choices ⟨(liftIdx q).val, h⟩ s).map liftTr2 else []) = _
  rw [dif_pos (show (liftIdx q).val < n from q.isLt)]
  rfl

/-- The lifted config's state at a halted original. -/
theorem liftConfig2_state_halted {n : Nat} {c : Config n} {hh : HaltState}
    (hs : c.state = MachineState.halted hh) :
    (liftConfig2 c).state = MachineState.halted hh := by
  simp only [liftConfig2, hs, liftState2]

/-- The lifted config's state at a running original. -/
theorem liftConfig2_state_running {n : Nat} {c : Config n} {q : Fin n}
    (hs : c.state = MachineState.running q) :
    (liftConfig2 c).state = MachineState.running (liftIdx q) := by
  simp only [liftConfig2, hs, liftState2]

/-- `stepRel` characterised at a running state (for any `EffNTM`). -/
theorem stepRel_running {m : Nat} {M : EffNTM m} {c c' : Config m} {q : Fin m}
    (hs : c.state = MachineState.running q) :
    stepRel M c c' ↔ ∃ tr ∈ M.choices q c.tape.read,
      c' = ⟨tr.nextState, applyMove (c.tape.write tr.write) tr.move⟩ := by
  unfold stepRel; rw [hs]

/-- `stepRel` characterised at a halted state (for any `EffNTM`). -/
theorem stepRel_halted {m : Nat} {M : EffNTM m} {c c' : Config m} {hh : HaltState}
    (hs : c.state = MachineState.halted hh) : stepRel M c c' ↔ c' = c := by
  unfold stepRel; rw [hs]

/-- The initial configuration commutes with the lift. -/
theorem initConfig_lift2 {n : Nat} {M : EffNTM n} (input : BitString) :
    initConfig (lift2 M) input = liftConfig2 (initConfig M input) := rfl

/-- **Step simulation (forward).** A step of `M` lifts to a step of `lift2 M`. -/
theorem stepRel_lift2 {n : Nat} {M : EffNTM n} {c c' : Config n}
    (h : stepRel M c c') : stepRel (lift2 M) (liftConfig2 c) (liftConfig2 c') := by
  cases hs : c.state with
  | halted hh =>
      rw [stepRel_halted hs] at h
      rw [stepRel_halted (liftConfig2_state_halted hs), h]
  | running q =>
      rw [stepRel_running hs] at h
      obtain ⟨tr, htr, hc'⟩ := h
      rw [stepRel_running (liftConfig2_state_running hs)]
      refine ⟨liftTr2 tr, ?_, ?_⟩
      · rw [lift2_choices_liftIdx]
        exact List.mem_map_of_mem htr
      · subst hc'; rfl

/-- **Step simulation (backward).** A step of `lift2 M` out of a lifted config
    lands in a lifted config and reflects a step of `M`. -/
theorem stepRel_lift2_inv {n : Nat} {M : EffNTM n} {c : Config n} {d : Config (n + 2)}
    (h : stepRel (lift2 M) (liftConfig2 c) d) :
    ∃ c', d = liftConfig2 c' ∧ stepRel M c c' := by
  cases hs : c.state with
  | halted hh =>
      rw [stepRel_halted (liftConfig2_state_halted hs)] at h
      exact ⟨c, h, (stepRel_halted hs).2 rfl⟩
  | running q =>
      rw [stepRel_running (liftConfig2_state_running hs), lift2_choices_liftIdx] at h
      obtain ⟨tr', htr', hd⟩ := h
      rw [List.mem_map] at htr'
      obtain ⟨tr, htr, htreq⟩ := htr'
      refine ⟨⟨tr.nextState, applyMove (c.tape.write tr.write) tr.move⟩, ?_, ?_⟩
      · rw [hd, ← htreq]; rfl
      · rw [stepRel_running hs]; exact ⟨tr, htr, rfl⟩

/-- **Reachability simulation (forward).** -/
theorem reachIn_lift2 {n : Nat} {M : EffNTM n} {c c' : Config n} :
    ∀ k, reachIn M c c' k → reachIn (lift2 M) (liftConfig2 c) (liftConfig2 c') k
  | 0, h => by rw [reachIn] at h ⊢; rw [h]
  | k + 1, h => by
      obtain ⟨c'', hr, hsr⟩ := h
      exact ⟨liftConfig2 c'', reachIn_lift2 k hr, stepRel_lift2 hsr⟩

/-- **Reachability simulation (backward).** Anything reachable from a lifted
    config is itself lifted, reflecting a reachability of `M`. -/
theorem reachIn_lift2_inv {n : Nat} {M : EffNTM n} {c : Config n} {d : Config (n + 2)} :
    ∀ k, reachIn (lift2 M) (liftConfig2 c) d k → ∃ c', d = liftConfig2 c' ∧ reachIn M c c' k
  | 0, h => ⟨c, by rw [reachIn] at h; exact h, rfl⟩
  | k + 1, h => by
      obtain ⟨d', hr, hsr⟩ := h
      obtain ⟨c'', hd', hr'⟩ := reachIn_lift2_inv k hr
      subst hd'
      obtain ⟨c', hd, hsr'⟩ := stepRel_lift2_inv hsr
      exact ⟨c', hd, ⟨c'', hr', hsr'⟩⟩

/-- **Acceptance is preserved by the lift.** -/
theorem nAccepts_lift2 {n : Nat} {M : EffNTM n} (input : BitString) :
    nAccepts_eff (lift2 M) input ↔ nAccepts_eff M input := by
  constructor
  · rintro ⟨k, c, hr, hacc⟩
    rw [initConfig_lift2] at hr
    obtain ⟨c', hc, hr'⟩ := reachIn_lift2_inv k hr
    refine ⟨k, c', hr', liftState2_halted ?_⟩
    rw [hc] at hacc; exact hacc
  · rintro ⟨k, c, hr, hacc⟩
    refine ⟨k, liftConfig2 c, ?_, ?_⟩
    · rw [initConfig_lift2]; exact reachIn_lift2 k hr
    · simp only [liftConfig2, hacc, liftState2]

/-- **Poly-time is preserved by the lift** (same polynomial, same path lengths). -/
theorem nPolyTime_lift2 {n : Nat} {M : EffNTM n} (h : nPolyTime_eff M) :
    nPolyTime_eff (lift2 M) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun input hacc => ?_⟩
  obtain ⟨k, c, hr, hacc', hk⟩ := hp input ((nAccepts_lift2 input).mp hacc)
  refine ⟨k, liftConfig2 c, ?_, ?_, hk⟩
  · rw [initConfig_lift2]; exact reachIn_lift2 k hr
  · simp only [liftConfig2, hacc', liftState2]

end EffNTM

/-- **The `n < 2` lift, packaged.** An `EffNTM n` recognising `L` in poly time is
    matched by an `EffNTM (n+2)` (so `2 ≤ n+2`) with the same language and poly time. -/
theorem exists_ge2_states {L : Language} {n : Nat} (M : EffNTM n)
    (hrec : ∀ input, nAccepts_eff M input ↔ L input) (hpt : nPolyTime_eff M) :
    ∃ M' : EffNTM (n + 2),
      (∀ input, nAccepts_eff M' input ↔ L input) ∧ nPolyTime_eff M' := by
  refine ⟨EffNTM.lift2 M, fun input => ?_, EffNTM.nPolyTime_lift2 hpt⟩
  exact (EffNTM.nAccepts_lift2 input).trans (hrec input)

/-- **Verifier characterisation of `L` on nonempty inputs (any state count).** From
    `inNP_eff L` we build a concrete deterministic verifier TM (the `n < 2` lift is
    applied internally so the construction's `2 ≤ n` precondition always holds) and a
    polynomial `p` such that, for every nonempty input `b :: bs`,
    `L (b::bs) ↔ ∃ cert short ∧ accepts verifier (encodeSD (b::bs) cert)`.

    This assembles `exists_ge2_states` (the `n<2` lift) + `forward_cert_short` (the
    poly cert bound) + `verifierRT2_iff` (the verifier iff core) + `hrec`. It isolates
    the two remaining gaps for the full `inNP_eff_to_verifier_sd`: (i) `polyTime` of the
    verifier (§4(2)), and (ii) the `input = []` edge case (the layout gadgets are keyed
    to `b :: bs`). -/
theorem verifier_iff_nonempty {L : Language} (h : inNP_eff L) :
    ∃ (m : Nat) (tm : TM m) (p : Polynomial),
      ∀ (b : Bit) (bs : BitString), L (b :: bs) ↔
        ∃ cert : BitString, cert.length ≤ Polynomial.eval p (b :: bs).length ∧
          accepts tm (encodeSD (b :: bs) cert) := by
  obtain ⟨n, ntm, hrec, hpt⟩ := h
  obtain ⟨ntm', hrec', hpt'⟩ := exists_ge2_states ntm hrec hpt
  obtain ⟨q, hq⟩ := forward_cert_short ntm' hpt'
  refine ⟨_, verifierRT2 ntm' (max ntm'.fanout 1), q, fun b bs => ?_⟩
  rw [← hrec' (b :: bs)]
  exact verifierRT2_iff ntm' b bs (max ntm'.fanout 1)
    (by omega) (by omega) (by omega) q hq
