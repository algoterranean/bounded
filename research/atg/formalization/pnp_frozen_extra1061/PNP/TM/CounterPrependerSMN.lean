import PNP.TM.Combinators
import PNP.TM.TapeEquivStep
import PNP.TM.Encoding
import PNP.TM.CounterPrependerSteps
open PNP.TM PNP.TM.Encoding PNP.Strings PNP.Complexity

/-!
# counterPrepender → s-m-n behavioral bridge

Connects `counterPrependerCore_run` (the verified single-tape prepender, see
`PNP.TM.Combinators`) to the s-m-n acceptance layer. Proves the FORWARD
behavioral half of `smn_TM_exists` clause (1): if `M_e` accepts the padded
input `0^{pairCode c |x|}·x`, then the witness `seq (counterPrependerCore c) M_e`
accepts `x`. The witness composes with the ACTUAL decoded `M_e` (no UTM).

Still open for the full axiom discharge (see doc/plan/WTF/23_items_7_to_10_plan.md
§7): the BACKWARD direction (a `seq`-acceptance converse), the polynomial
step-count clause (needs step-counted phase run-forms), and the c=0 / x=[] edge
cases.
-/

namespace PNP.TM

-- ============================================================================
-- `dispatchStart A B`: route on the FIRST symbol (empty vs nonempty input)
-- ============================================================================
--
-- The s-m-n witness must handle every input `x`, but `counterPrependerCore`
-- only works on nonempty `x` (its phases read ≥1 bit). `dispatchStart A B`
-- reads the head at the start: `blank → A` (empty input handler), `zero|one → B`
-- (nonempty handler), head preserved, no move. State layout mirrors
-- `dispatch_by_bit` (A in the "zero" slot `1..nA`, B in the "one" slot
-- `1+nA..`), so the internal (state ≥1) transitions are IDENTICAL — we reuse
-- `liftStateMZero`/`liftStateMOne` and copy the dispatcher's simulation lemmas.

/-- Route on the first symbol: `blank → A.start` (empty input), `zero|one →
    B.start` (nonempty), `mark → reject`. Tape preserved, no move. -/
def dispatchStart {nA nB : Nat} (A : TM nA) (B : TM nB) : TM (1 + nA + nB) where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    have h_q_lt : q.val < 1 + nA + nB := q.isLt
    if h_q0 : q.val = 0 then
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨1 + A.start.val, by
              have := A.start.isLt; omega⟩
            write := Symbol.blank
            move := Direction.stay }
      | Symbol.zero =>
          { nextState := MachineState.running ⟨1 + nA + B.start.val, by
              have := B.start.isLt; omega⟩
            write := Symbol.zero
            move := Direction.stay }
      | Symbol.one =>
          { nextState := MachineState.running ⟨1 + nA + B.start.val, by
              have := B.start.isLt; omega⟩
            write := Symbol.one
            move := Direction.stay }
      | Symbol.mark =>
          { nextState := MachineState.halted HaltState.reject
            write := Symbol.mark
            move := Direction.stay }
    else if h_q_zero : q.val < 1 + nA then
      have h_q_pos : q.val ≥ 1 := by omega
      have h_k : q.val - 1 < nA := by omega
      let tr := A.transition ⟨q.val - 1, h_k⟩ r
      match tr.nextState with
      | MachineState.running q' =>
          { nextState := MachineState.running ⟨1 + q'.val, by
              have := q'.isLt; omega⟩
            write := tr.write
            move := tr.move }
      | MachineState.halted h =>
          { nextState := MachineState.halted h
            write := tr.write
            move := tr.move }
    else
      have h_q_ge : q.val ≥ 1 + nA := by omega
      have h_k : q.val - 1 - nA < nB := by omega
      let tr := B.transition ⟨q.val - 1 - nA, h_k⟩ r
      match tr.nextState with
      | MachineState.running q' =>
          { nextState := MachineState.running ⟨1 + nA + q'.val, by
              have := q'.isLt; omega⟩
            write := tr.write
            move := tr.move }
      | MachineState.halted h =>
          { nextState := MachineState.halted h
            write := tr.write
            move := tr.move }

/-- Dispatch reading `blank` (empty input) enters `A` (state lifted by `+1`),
    tape unchanged. -/
theorem step_dispatchStart_blank {nA nB : Nat} (A : TM nA) (B : TM nB) (t : Tape)
    (h_read : t.read = Symbol.blank) :
    step (dispatchStart A B) { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1 + A.start.val, by
                   have := A.start.isLt; omega⟩, tape := t } := by
  unfold step
  simp only
  rw [h_read]
  congr 1
  show t.write Symbol.blank = t
  rw [← h_read]; exact Tape.write_read t

/-- Dispatch reading `zero`/`one` (nonempty input) enters `B` (state lifted by
    `1 + nA`), tape unchanged. -/
theorem step_dispatchStart_bit {nA nB : Nat} (A : TM nA) (B : TM nB) (t : Tape)
    (h_read : t.read = Symbol.zero ∨ t.read = Symbol.one) :
    step (dispatchStart A B) { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1 + nA + B.start.val, by
                   have := B.start.isLt; omega⟩, tape := t } := by
  rcases h_read with h | h
  · unfold step; simp only; rw [h]; congr 1
    show t.write Symbol.zero = t
    rw [← h]; exact Tape.write_read t
  · unfold step; simp only; rw [h]; congr 1
    show t.write Symbol.one = t
    rw [← h]; exact Tape.write_read t

/-- `dispatchStart`'s transition at an `A`-lifted running state is the lifted
    `A` transition (copy of `dispatch_transition_mzero`). -/
theorem dispatchStart_transition_A {nA nB : Nat} (A : TM nA) (B : TM nB)
    (q : Fin nA) (r : Symbol) :
    (dispatchStart A B).transition ⟨1 + q.val, by have := q.isLt; omega⟩ r =
      { nextState := liftStateMZero nB (A.transition q r).nextState
        write := (A.transition q r).write
        move := (A.transition q r).move } := by
  show (if _ : (1 + q.val) = 0 then _
        else if _ : (1 + q.val) < 1 + nA then
          (match (A.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).nextState with
           | MachineState.running q' =>
               ({ nextState := MachineState.running ⟨1 + q'.val, by have := q'.isLt; omega⟩
                  write := (A.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).write
                  move := (A.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).move } : Transition (1 + nA + nB))
           | MachineState.halted h =>
               { nextState := MachineState.halted h
                 write := (A.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).write
                 move := (A.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).move })
        else _) = _
  rw [dif_neg (by omega : ¬(1 + q.val = 0)),
      dif_pos (by have := q.isLt; omega : (1 + q.val) < 1 + nA)]
  have h_idx : (⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ : Fin nA) = q := by
    apply Fin.ext
    show (1 + q.val) - 1 = q.val
    omega
  rw [h_idx]
  cases h : (A.transition q r).nextState with
  | running q' => rfl
  | halted hh => rfl

/-- `dispatchStart`'s transition at a `B`-lifted running state is the lifted
    `B` transition (copy of `dispatch_transition_mone`). -/
theorem dispatchStart_transition_B {nA nB : Nat} (A : TM nA) (B : TM nB)
    (q : Fin nB) (r : Symbol) :
    (dispatchStart A B).transition ⟨1 + nA + q.val, by have := q.isLt; omega⟩ r =
      { nextState := liftStateMOne (n_zero := nA) (B.transition q r).nextState
        write := (B.transition q r).write
        move := (B.transition q r).move } := by
  show (if _ : (1 + nA + q.val) = 0 then _
        else if _ : (1 + nA + q.val) < 1 + nA then _
        else
          (match (B.transition ⟨(1 + nA + q.val) - 1 - nA, by have := q.isLt; omega⟩ r).nextState with
           | MachineState.running q' =>
               ({ nextState := MachineState.running ⟨1 + nA + q'.val, by have := q'.isLt; omega⟩
                  write := (B.transition ⟨(1 + nA + q.val) - 1 - nA, by have := q.isLt; omega⟩ r).write
                  move := (B.transition ⟨(1 + nA + q.val) - 1 - nA, by have := q.isLt; omega⟩ r).move } : Transition (1 + nA + nB))
           | MachineState.halted h =>
               { nextState := MachineState.halted h
                 write := (B.transition ⟨(1 + nA + q.val) - 1 - nA, by have := q.isLt; omega⟩ r).write
                 move := (B.transition ⟨(1 + nA + q.val) - 1 - nA, by have := q.isLt; omega⟩ r).move })) = _
  rw [dif_neg (by omega : ¬(1 + nA + q.val = 0)),
      dif_neg (by omega : ¬(1 + nA + q.val < 1 + nA))]
  have h_idx : (⟨(1 + nA + q.val) - 1 - nA, by have := q.isLt; omega⟩ : Fin nB) = q := by
    apply Fin.ext
    show (1 + nA + q.val) - 1 - nA = q.val
    omega
  rw [h_idx]
  cases h : (B.transition q r).nextState with
  | running q' => rfl
  | halted hh => rfl

/-- **Multi-step `A` correspondence.** From an `A`-lifted config, `dispatchStart`
    runs exactly like `A` (copy of `steps_dispatch_mzero`). -/
theorem steps_dispatchStart_A {nA nB : Nat} (A : TM nA) (B : TM nB)
    (c : Config nA) (k : Nat) :
    steps (dispatchStart A B) { state := liftStateMZero nB c.state, tape := c.tape } k =
      { state := liftStateMZero nB (steps A c k).state
        tape := (steps A c k).tape } := by
  induction k with
  | zero => rfl
  | succ j ih =>
      show step (dispatchStart A B) (steps (dispatchStart A B) _ j) =
        { state := liftStateMZero nB (step A (steps A c j)).state
          tape := (step A (steps A c j)).tape }
      rw [ih]
      cases h_state : (steps A c j).state with
      | halted hs =>
          have h_halted : (steps A c j).IsHalted := ⟨hs, h_state⟩
          rw [halted_stays h_halted]
          show step (dispatchStart A B)
                  { state := liftStateMZero nB (MachineState.halted hs)
                    tape := (steps A c j).tape } = _
          rw [halted_stays (⟨hs, rfl⟩ : Config.IsHalted
                ⟨liftStateMZero nB (MachineState.halted hs), (steps A c j).tape⟩),
              h_state]
      | running q =>
          have h_stepA : step A (steps A c j) =
              { state := (A.transition q (steps A c j).tape.read).nextState
                tape := applyMove ((steps A c j).tape.write
                          (A.transition q (steps A c j).tape.read).write)
                          (A.transition q (steps A c j).tape.read).move } := by
            unfold step; rw [h_state]
          show step (dispatchStart A B)
                  { state := MachineState.running ⟨1 + q.val, by have := q.isLt; omega⟩
                    tape := (steps A c j).tape } =
                { state := liftStateMZero nB (step A (steps A c j)).state
                  tape := (step A (steps A c j)).tape }
          rw [h_stepA]
          unfold step
          simp only
          rw [dispatchStart_transition_A A B q (steps A c j).tape.read]

/-- **Multi-step `B` correspondence.** From a `B`-lifted config, `dispatchStart`
    runs exactly like `B` (copy of `steps_dispatch_mone`). -/
theorem steps_dispatchStart_B {nA nB : Nat} (A : TM nA) (B : TM nB)
    (c : Config nB) (k : Nat) :
    steps (dispatchStart A B)
        { state := liftStateMOne (n_zero := nA) c.state, tape := c.tape } k =
      { state := liftStateMOne (n_zero := nA) (steps B c k).state
        tape := (steps B c k).tape } := by
  induction k with
  | zero => rfl
  | succ j ih =>
      show step (dispatchStart A B) (steps (dispatchStart A B) _ j) =
        { state := liftStateMOne (n_zero := nA) (step B (steps B c j)).state
          tape := (step B (steps B c j)).tape }
      rw [ih]
      cases h_state : (steps B c j).state with
      | halted hs =>
          have h_halted : (steps B c j).IsHalted := ⟨hs, h_state⟩
          rw [halted_stays h_halted]
          show step (dispatchStart A B)
                  { state := liftStateMOne (n_zero := nA) (MachineState.halted hs)
                    tape := (steps B c j).tape } = _
          rw [halted_stays (⟨hs, rfl⟩ : Config.IsHalted
                ⟨liftStateMOne (n_zero := nA) (MachineState.halted hs), (steps B c j).tape⟩),
              h_state]
      | running q =>
          have h_stepB : step B (steps B c j) =
              { state := (B.transition q (steps B c j).tape.read).nextState
                tape := applyMove ((steps B c j).tape.write
                          (B.transition q (steps B c j).tape.read).write)
                          (B.transition q (steps B c j).tape.read).move } := by
            unfold step; rw [h_state]
          show step (dispatchStart A B)
                  { state := MachineState.running ⟨1 + nA + q.val, by have := q.isLt; omega⟩
                    tape := (steps B c j).tape } =
                { state := liftStateMOne (n_zero := nA) (step B (steps B c j)).state
                  tape := (step B (steps B c j)).tape }
          rw [h_stepB]
          unfold step
          simp only
          rw [dispatchStart_transition_B A B q (steps B c j).tape.read]

/-- **Run-form lift, empty branch.** If the head reads `blank` and `A` has a
    run-form (halt-accept at `NA` with output `tA`, running throughout), then
    `dispatchStart A B` reaches accept at `1 + NA` with the same output `tA`. -/
theorem dispatchStart_A_run {nA nB : Nat} (A : TM nA) (B : TM nB) (t : Tape)
    (h_read : t.read = Symbol.blank) (NA : Nat) (tA : Tape)
    (hA_halt : steps A ⟨MachineState.running A.start, t⟩ NA
        = ⟨MachineState.halted HaltState.accept, tA⟩)
    (hA_run : ∀ i < NA, ∃ q, (steps A ⟨MachineState.running A.start, t⟩ i).state
        = MachineState.running q) :
    steps (dispatchStart A B) ⟨MachineState.running (dispatchStart A B).start, t⟩ (1 + NA)
        = ⟨MachineState.halted HaltState.accept, tA⟩
    ∧ (∀ i < 1 + NA, ∃ q, (steps (dispatchStart A B)
        ⟨MachineState.running (dispatchStart A B).start, t⟩ i).state = MachineState.running q) := by
  have hstep1 : step (dispatchStart A B) ⟨MachineState.running (dispatchStart A B).start, t⟩
      = ⟨MachineState.running ⟨1 + A.start.val, by have := A.start.isLt; omega⟩, t⟩ :=
    step_dispatchStart_blank A B t h_read
  have hkey : ∀ k, steps (dispatchStart A B)
        ⟨MachineState.running (dispatchStart A B).start, t⟩ (1 + k)
      = ⟨liftStateMZero nB (steps A ⟨MachineState.running A.start, t⟩ k).state,
         (steps A ⟨MachineState.running A.start, t⟩ k).tape⟩ := by
    intro k
    rw [steps_add]
    show steps (dispatchStart A B)
        (step (dispatchStart A B) ⟨MachineState.running (dispatchStart A B).start, t⟩) k = _
    rw [hstep1]
    exact steps_dispatchStart_A A B ⟨MachineState.running A.start, t⟩ k
  refine ⟨?_, ?_⟩
  · rw [hkey NA, hA_halt]; rfl
  · intro i hi
    rcases i with _ | j
    · exact ⟨_, rfl⟩
    · have hj : j < NA := by omega
      rw [show j + 1 = 1 + j from by omega, hkey j]
      obtain ⟨q, hq⟩ := hA_run j hj
      rw [hq]
      exact ⟨⟨1 + q.val, by have := q.isLt; omega⟩, rfl⟩

/-- **Run-form lift, nonempty branch.** If the head reads `zero`/`one` and `B`
    has a run-form, then `dispatchStart A B` reaches accept at `1 + NB` with
    `B`'s output `tB`. -/
theorem dispatchStart_B_run {nA nB : Nat} (A : TM nA) (B : TM nB) (t : Tape)
    (h_read : t.read = Symbol.zero ∨ t.read = Symbol.one) (NB : Nat) (tB : Tape)
    (hB_halt : steps B ⟨MachineState.running B.start, t⟩ NB
        = ⟨MachineState.halted HaltState.accept, tB⟩)
    (hB_run : ∀ i < NB, ∃ q, (steps B ⟨MachineState.running B.start, t⟩ i).state
        = MachineState.running q) :
    steps (dispatchStart A B) ⟨MachineState.running (dispatchStart A B).start, t⟩ (1 + NB)
        = ⟨MachineState.halted HaltState.accept, tB⟩
    ∧ (∀ i < 1 + NB, ∃ q, (steps (dispatchStart A B)
        ⟨MachineState.running (dispatchStart A B).start, t⟩ i).state = MachineState.running q) := by
  have hstep1 : step (dispatchStart A B) ⟨MachineState.running (dispatchStart A B).start, t⟩
      = ⟨MachineState.running ⟨1 + nA + B.start.val, by have := B.start.isLt; omega⟩, t⟩ :=
    step_dispatchStart_bit A B t h_read
  have hkey : ∀ k, steps (dispatchStart A B)
        ⟨MachineState.running (dispatchStart A B).start, t⟩ (1 + k)
      = ⟨liftStateMOne (n_zero := nA) (steps B ⟨MachineState.running B.start, t⟩ k).state,
         (steps B ⟨MachineState.running B.start, t⟩ k).tape⟩ := by
    intro k
    rw [steps_add]
    show steps (dispatchStart A B)
        (step (dispatchStart A B) ⟨MachineState.running (dispatchStart A B).start, t⟩) k = _
    rw [hstep1]
    exact steps_dispatchStart_B A B ⟨MachineState.running B.start, t⟩ k
  refine ⟨?_, ?_⟩
  · rw [hkey NB, hB_halt]; rfl
  · intro i hi
    rcases i with _ | j
    · exact ⟨_, rfl⟩
    · have hj : j < NB := by omega
      rw [show j + 1 = 1 + j from by omega, hkey j]
      obtain ⟨q, hq⟩ := hB_run j hj
      rw [hq]
      exact ⟨⟨1 + nA + q.val, by have := q.isLt; omega⟩, rfl⟩

theorem triNat_eq_tri (n : Nat) : triNat n = tri n := by
  induction n with
  | zero => rfl
  | succ k ih => show triNat k + (k + 1) = tri k + (k + 1); rw [ih]

theorem pairCode_eq (c n : Nat) : pairCode c n = c + triNat (n + c) := by
  rw [pairCode_eq_tri, triNat_eq_tri, Nat.add_comm n c, Nat.add_comm]

-- ============================================================================
-- Encoding lower bound: every valid index e ≥ 1 (kills the c=0 e=0 corner)
-- ============================================================================

/-- **Every TM encoding is `≥ 1`.** `tmEncode ⟨n,M⟩ = pairCode n (…) = tri(n+…) + n
    ≥ n ≥ 1`, since any `TM n` has `start : Fin n`, forcing `n ≥ 1`. Hence `e = 0`
    is NOT a valid index (`tmDecode 0 = none`) — this dissolves the c=0 clause-(2)
    obstruction (the coefficient cap `(e+0+1)²+1` is `≥ 5` for every valid `e`). -/
theorem tmEncode_pos (M : Σ n, TM n) : 1 ≤ tmEncode M := by
  obtain ⟨n, tm⟩ := M
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le tm.start.val) tm.start.isLt
  show 1 ≤ Encoding.tmCode tm
  unfold Encoding.tmCode
  rw [Encoding.pairCode_eq_tri]
  omega

/-- If `tmDecode e = some M` then `e = tmEncode M` (so `e ≥ 1` by `tmEncode_pos`). -/
theorem tmEncode_of_tmDecode {e : Nat} {M : Σ n, TM n} (h : tmDecode e = some M) :
    tmEncode M = e := by
  unfold tmDecode at h
  by_cases hex : ∃ N : Σ n, TM n, tmEncode N = e
  · rw [dif_pos hex] at h
    have hM : M = Classical.choose hex := (Option.some.inj h).symm
    rw [hM]; exact Classical.choose_spec hex
  · rw [dif_neg hex] at h; exact absurd h (by simp)

/-- **Flat-4 domination for `c = 0`** (the c=0 analogue of `cpc_flat4_dominates`).
    Uses `e ≥ 1` (every valid index) in place of `c ≥ 1`: the cap `(e+1)²+1 ≥ 5`
    and the eval argument `k+e+n+1 ≥ n+3`, so a `5·(n+3)⁴` step bound is dominated. -/
theorem cpc_flat4_dominates_zero (T n e k : Nat) (he : 1 ≤ e) (hk1 : 1 ≤ k)
    (hT : T ≤ 5 * ((n + 3) * (n + 3) * (n + 3) * (n + 3))) :
    (1 + T) + k ≤ Polynomial.eval (Polynomial.flat 4 ((e + 0 + 1) * (e + 0 + 1) + 1))
              (k + e + 0 + n + 1) := by
  refine flat4_dominates ?_ ?_
  · have hBs : k + e + 0 + n + 1
        ≤ ((e + 0 + 1) * (e + 0 + 1) + 1) * (k + e + 0 + n + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have hts : n + 3 ≤ k + e + 0 + n + 1 := by omega
    have hmono : (n + 3) * (n + 3) * (n + 3) * (n + 3)
        ≤ (k + e + 0 + n + 1)
            * ((k + e + 0 + n + 1) * ((k + e + 0 + n + 1) * (k + e + 0 + n + 1))) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hts hts) hts) hts
      simpa [Nat.mul_assoc] using h
    have hB5 : 5 ≤ (e + 0 + 1) * (e + 0 + 1) + 1 := by
      have h22 : 2 * 2 ≤ (e + 0 + 1) * (e + 0 + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have key : 5 * ((n + 3) * (n + 3) * (n + 3) * (n + 3))
        ≤ ((e + 0 + 1) * (e + 0 + 1) + 1)
            * ((k + e + 0 + n + 1)
                * ((k + e + 0 + n + 1) * ((k + e + 0 + n + 1) * (k + e + 0 + n + 1)))) :=
      Nat.mul_le_mul hB5 hmono
    omega

theorem getAt_replicate_blank (m n : Nat) :
    Tape.getAt (List.replicate m Symbol.blank) n = Symbol.blank := by
  induction m generalizing n with
  | zero => cases n <;> rfl
  | succ k ih => cases n with
    | zero => rfl
    | succ n => show Tape.getAt (List.replicate k Symbol.blank) n = _; exact ih n

theorem ListEquiv_append_blanks (l : List Symbol) (m : Nat) :
    Tape.ListEquiv l (l ++ List.replicate m Symbol.blank) := by
  intro n
  induction l generalizing n with
  | nil => show Symbol.blank = Tape.getAt (List.replicate m Symbol.blank) n
           exact (getAt_replicate_blank m n).symm
  | cons a as ih => cases n with
    | zero => rfl
    | succ n => exact ih n

/-- **TapeEquiv strip**: the `counterPrependerCore` output tape is equivalent to
    `initTape (0^{pairCode c |x|} · x)` (modulo the left `[blank] ≈ []` and the
    trailing blanks). -/
theorem counterPrepender_output_TapeEquiv (c : Nat) (h_c : 0 < c) (b : Bit) (rest : List Bit)
    (cfin : List Symbol) :
    Tape.TapeEquiv
      (initTape (List.replicate (pairCode c (b :: rest).length) false ++ (b :: rest)))
      ⟨[Symbol.blank], Symbol.zero,
        List.replicate (c + triNat (((b :: rest).map bitToSymbol).length + c) - 1) Symbol.zero
          ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩ := by
  -- K = pairCode c |x| = c + triNat(|x|+c), and K ≥ 1
  have hlen : ((b :: rest).map bitToSymbol).length = (b :: rest).length := by simp
  have hK : pairCode c (b :: rest).length
      = c + triNat (((b :: rest).map bitToSymbol).length + c) := by rw [hlen, pairCode_eq]
  have hKpos : 0 < pairCode c (b :: rest).length := by
    rw [pairCode_eq]; omega
  -- expand initTape of the padded input
  obtain ⟨K, hKeq⟩ : ∃ K, pairCode c (b :: rest).length = K + 1 :=
    ⟨pairCode c (b :: rest).length - 1, by omega⟩
  rw [show List.replicate (pairCode c (b :: rest).length) false ++ (b :: rest)
        = false :: (List.replicate K false ++ (b :: rest)) from by
      rw [hKeq, List.replicate_succ]; rfl]
  show Tape.TapeEquiv ⟨[], bitToSymbol false, (List.replicate K false ++ (b :: rest)).map bitToSymbol⟩ _
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · exact Tape.ListEquiv.blank_nil.symm
  · -- rights: replicate (K) zero ++ xs  ≈  replicate (K) zero ++ xs ++ blanks
    rw [List.map_append, List.map_replicate]
    show Tape.ListEquiv (List.replicate K (bitToSymbol false) ++ (b :: rest).map bitToSymbol) _
    rw [show bitToSymbol false = Symbol.zero from rfl,
        show c + triNat (((b :: rest).map bitToSymbol).length + c) - 1 = K from by
          rw [← hK, hKeq]; omega]
    exact ListEquiv_append_blanks _ _

/-- **c = 0 output TapeEquiv** (left `[blank, blank]`, count `triNat |x|`). -/
theorem counterPrepender_output_TapeEquiv_zero (b : Bit) (rest : List Bit)
    (cfin : List Symbol) :
    Tape.TapeEquiv
      (initTape (List.replicate (pairCode 0 (b :: rest).length) false ++ (b :: rest)))
      ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
        List.replicate (triNat (((b :: rest).map bitToSymbol).length) - 1) Symbol.zero
          ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩ := by
  have hlen : ((b :: rest).map bitToSymbol).length = (b :: rest).length := by simp
  have hK : pairCode 0 (b :: rest).length = triNat (((b :: rest).map bitToSymbol).length) := by
    rw [hlen, pairCode_eq]; simp
  have hKpos : 0 < pairCode 0 (b :: rest).length := by
    rw [pairCode_eq, Nat.zero_add, Nat.add_zero, List.length_cons]
    show 0 < triNat (rest.length + 1)
    have h : triNat (rest.length + 1) = triNat rest.length + (rest.length + 1) := rfl
    omega
  obtain ⟨K, hKeq⟩ : ∃ K, pairCode 0 (b :: rest).length = K + 1 :=
    ⟨pairCode 0 (b :: rest).length - 1, by omega⟩
  rw [show List.replicate (pairCode 0 (b :: rest).length) false ++ (b :: rest)
        = false :: (List.replicate K false ++ (b :: rest)) from by
      rw [hKeq, List.replicate_succ]; rfl]
  show Tape.TapeEquiv ⟨[], bitToSymbol false, (List.replicate K false ++ (b :: rest)).map bitToSymbol⟩ _
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · exact ListEquiv_append_blanks [] 2
  · rw [List.map_append, List.map_replicate]
    show Tape.ListEquiv (List.replicate K (bitToSymbol false) ++ (b :: rest).map bitToSymbol) _
    rw [show bitToSymbol false = Symbol.zero from rfl,
        show triNat (((b :: rest).map bitToSymbol).length) - 1 = K from by
          rw [← hK, hKeq]; omega]
    exact ListEquiv_append_blanks _ _

/-- **Forward behavioral half of s-m-n.** If `M_e` accepts the padded input
    `0^{pairCode c |x|} · x`, then `seq (counterPrependerCore c) M_e` accepts `x`
    (the witness machine prepends, then runs `M_e` on the padded tape). -/
theorem counterPrepender_seq_accepts {ne : Nat} (c : Nat) (h_c : 0 < c) (M_e : TM ne)
    (b : Bit) (rest : List Bit)
    (hMe : accepts M_e (List.replicate (pairCode c (b :: rest).length) false ++ (b :: rest))) :
    accepts (seq (counterPrependerCore c) M_e) (b :: rest) := by
  obtain ⟨N, cfin, _h_cfin, hcfg, hrun⟩ := counterPrependerCore_run c h_c b rest
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => rw [steps_zero] at hcfg; exact absurd (congrArg Config.state hcfg) (by simp)
    | succ N => exact ⟨N, rfl⟩
  -- M_e accepts from the prepender's output tape (via TapeEquiv)
  have hTE := counterPrepender_output_TapeEquiv c h_c b rest cfin
  have hM₂ : acceptsFromConfig M_e
      ⟨MachineState.running M_e.start,
        (steps (counterPrependerCore c)
          (initConfig (counterPrependerCore c) (b :: rest)) (N' + 1)).tape⟩ := by
    rw [show (steps (counterPrependerCore c)
          (initConfig (counterPrependerCore c) (b :: rest)) (N' + 1)).tape
        = (⟨[Symbol.blank], Symbol.zero,
            List.replicate (c + triNat (((b :: rest).map bitToSymbol).length + c) - 1) Symbol.zero
              ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩ : Tape)
        from congrArg Config.tape hcfg]
    exact (accepts_TapeEquiv M_e (MachineState.running M_e.start) hTE).mp hMe
  refine seq_accepts_of_chain (counterPrependerCore c) M_e (b :: rest) N' ?_ ?_ hM₂
  · intro i hi; exact hrun i (by omega)
  · exact congrArg Config.state hcfg

/-- **Step-counted forward s-m-n.** If `M_e` accepts the padded input within `k`
    steps, then `seq (counterPrependerCore c) M_e` accepts `x = b :: rest` within
    `B + k` steps, where `B` bounds the prepender's overhead (`counterPrependerCore_steps_le`).
    The step-counted clause-(2) input for the `smn_TM_exists` discharge. -/
theorem counterPrepender_seq_acceptsIn {ne : Nat} (c : Nat) (h_c : 0 < c) (M_e : TM ne)
    (b : Bit) (rest : List Bit) (k : Nat) {B : Nat}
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
          + triNat (rest.length + c + 1) + 23) ≤ B)
    (hMe : acceptsIn M_e
      (List.replicate (pairCode c (b :: rest).length) false ++ (b :: rest)) k) :
    acceptsIn (seq (counterPrependerCore c) M_e) (b :: rest) (B + k) := by
  obtain ⟨N, cfin, _h_cfin, hcfg, hNle, hrun⟩ :=
    counterPrependerCore_steps_le c h_c b rest (hB := hB)
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => rw [steps_zero] at hcfg; exact absurd (congrArg Config.state hcfg) (by simp)
    | succ N => exact ⟨N, rfl⟩
  have hTE := counterPrepender_output_TapeEquiv c h_c b rest cfin
  have hM₂In : acceptsFromConfigIn M_e
      ⟨MachineState.running M_e.start,
        (steps (counterPrependerCore c)
          (initConfig (counterPrependerCore c) (b :: rest)) (N' + 1)).tape⟩ k := by
    rw [show (steps (counterPrependerCore c)
          (initConfig (counterPrependerCore c) (b :: rest)) (N' + 1)).tape
        = (⟨[Symbol.blank], Symbol.zero,
            List.replicate (c + triNat (((b :: rest).map bitToSymbol).length + c) - 1) Symbol.zero
              ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩ : Tape)
        from congrArg Config.tape hcfg]
    exact acceptsFromConfigIn_TapeEquiv M_e (MachineState.running M_e.start) hTE k
      (acceptsIn_iff_acceptsFromConfigIn.mp hMe)
  have hseq := seq_acceptsIn_of_chain (counterPrependerCore c) M_e (b :: rest) N'
    (fun i hi => hrun i (by omega)) (congrArg Config.state hcfg) k hM₂In
  exact acceptsIn_mono (by omega) hseq

/-- **Step-counted forward s-m-n, flat-4 form** (the `smn_TM_exists` clause-(2) bound
    for the main case `x = b :: rest`, `c ≥ 1`). If `M_e` accepts the padded input
    within `k ≥ 1` steps, then `seq (counterPrependerCore c) M_e` accepts `x` within
    `eval (flat 4 ((e+c+1)²+1)) (k+e+c+|x|)` steps — combining
    `counterPrepender_seq_acceptsIn` with `cpc_flat4_dominates`. -/
theorem counterPrepender_seq_acceptsIn_flat4 {ne : Nat} (c : Nat) (h_c : 0 < c) (M_e : TM ne)
    (b : Bit) (rest : List Bit) (k e : Nat) (hk1 : 1 ≤ k)
    (hMe : acceptsIn M_e
      (List.replicate (pairCode c (b :: rest).length) false ++ (b :: rest)) k) :
    acceptsIn (seq (counterPrependerCore c) M_e) (b :: rest)
      (Polynomial.eval (Polynomial.flat 4 ((e + c + 1) * (e + c + 1) + 1))
        (k + e + c + (b :: rest).length)) := by
  have hstep := counterPrepender_seq_acceptsIn c h_c M_e b rest k (Nat.le_refl _) hMe
  refine acceptsIn_mono ?_ hstep
  exact cpc_flat4_dominates _ c rest.length e k (by omega) hk1
    (cpcStepBound_le c rest.length (by omega))


/-- **Backward direction of seq acceptance** (companion to `seq_accepts_of_chain`).
    If `M₁` runs for all `i ≤ j` and halt-accepts at `j+1`, then any acceptance
    of `seq M₁ M₂` must pass through `M₂` started on `M₁`'s output tape. -/
theorem seq_accepts_imp {n m : Nat} (M₁ : TM n) (M₂ : TM m) (x : BitString) (j : Nat)
    (h_run : ∀ i ≤ j, ∃ q, (steps M₁ (initConfig M₁ x) i).state = MachineState.running q)
    (h_acc_next : (steps M₁ (initConfig M₁ x) (j + 1)).state = MachineState.halted HaltState.accept)
    (h_seq : accepts (seq M₁ M₂) x) :
    acceptsFromConfig M₂ ⟨MachineState.running M₂.start, (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ := by
  obtain ⟨P, hP⟩ := h_seq
  have h_init : initConfig (seq M₁ M₂) x
      = ⟨liftStateLeft m (initConfig M₁ x).state, (initConfig M₁ x).tape⟩ := rfl
  rw [h_init] at hP
  rcases Nat.lt_or_ge P (j + 1) with hlt | hge
  · exfalso
    have hPj : P ≤ j := by omega
    rw [steps_seq_left_match M₁ M₂ (initConfig M₁ x) P (fun i hi => h_run i (Nat.le_trans hi hPj))] at hP
    obtain ⟨q, hq⟩ := h_run P hPj
    rw [hq] at hP
    exact absurd hP (by simp [liftStateLeft])
  obtain ⟨r, rfl⟩ : ∃ r, P = (j + 1) + r := ⟨P - (j + 1), by omega⟩
  rw [steps_add, steps_seq_redirect_config M₁ M₂ (initConfig M₁ x) _ j h_run h_acc_next rfl,
      show (⟨MachineState.running (liftFinRight n M₂.start),
            (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ : Config (n + m))
          = ⟨liftStateRight n (⟨MachineState.running M₂.start,
              (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ : Config m).state,
             (⟨MachineState.running M₂.start,
              (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ : Config m).tape⟩ from rfl,
      steps_seq_right_match M₁ M₂
        ⟨MachineState.running M₂.start, (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ r] at hP
  refine ⟨r, ?_⟩
  cases h : (steps M₂ ⟨MachineState.running M₂.start,
      (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ r).state with
  | running q => rw [h] at hP; simp [liftStateRight] at hP
  | halted hs => rw [h] at hP; simp [liftStateRight] at hP; rw [hP]

/-- **Behavioral correctness of the s-m-n witness** (IFF). The witness machine
    `seq (counterPrependerCore c) M_e` accepts `x = b::rest` iff `M_e` accepts
    the padded input `0^{pairCode c |x|} · x`. (Forward + backward; `c ≥ 1`.) -/
theorem counterPrepender_seq_accepts_iff {ne : Nat} (c : Nat) (h_c : 0 < c) (M_e : TM ne)
    (b : Bit) (rest : List Bit) :
    accepts (seq (counterPrependerCore c) M_e) (b :: rest)
      ↔ accepts M_e (List.replicate (pairCode c (b :: rest).length) false ++ (b :: rest)) := by
  constructor
  · intro h_seq
    obtain ⟨N, cfin, _h_cfin, hcfg, hrun⟩ := counterPrependerCore_run c h_c b rest
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
      cases N with
      | zero => rw [steps_zero] at hcfg; exact absurd (congrArg Config.state hcfg) (by simp)
      | succ N => exact ⟨N, rfl⟩
    have hM₂ := seq_accepts_imp (counterPrependerCore c) M_e (b :: rest) N'
      (fun i hi => hrun i (by omega)) (congrArg Config.state hcfg) h_seq
    rw [show (steps (counterPrependerCore c)
          (initConfig (counterPrependerCore c) (b :: rest)) (N' + 1)).tape
        = (⟨[Symbol.blank], Symbol.zero,
            List.replicate (c + triNat (((b :: rest).map bitToSymbol).length + c) - 1) Symbol.zero
              ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩ : Tape)
        from congrArg Config.tape hcfg] at hM₂
    exact (accepts_TapeEquiv M_e (MachineState.running M_e.start)
      (counterPrepender_output_TapeEquiv c h_c b rest cfin)).mpr hM₂
  · exact counterPrepender_seq_accepts c h_c M_e b rest

-- ============================================================================
-- Edge case: empty input `x = []`
-- ============================================================================
--
-- The main-case witness `seq (counterPrependerCore c) M_e` requires a nonempty
-- input `b :: rest` (its phase1/phase3a phases read at least one bit). On the
-- empty input the prepend count `pairCode c 0 = c + tri(c)` is a CONSTANT (it
-- does not depend on the input), so the empty case is handled by the static
-- gadget `prependKZeros (pairCode c 0)` — no input-driven counter needed. These
-- lemmas are the empty-input analogues of `counterPrepender_output_TapeEquiv`
-- and `counterPrepender_seq_accepts_iff`, and feed the empty branch of the
-- top-level dispatch witness (see doc/plan/WTF/26_edge_case_discharge.md).

/-- **Empty-input const-prepend bridge (output tape).** On the empty input,
    `prependKZeros K` (`K ≥ 1`) produces a tape equivalent to `initTape (0^K)`
    (the prepended zeros, modulo the one preserved trailing blank). -/
theorem prependKZeros_empty_output_TapeEquiv (K : Nat) (hK : 0 < K) :
    Tape.TapeEquiv (initTape (List.replicate K false))
      ⟨[], Symbol.zero, List.replicate (K - 1) Symbol.zero ++ [Symbol.blank]⟩ := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  show Tape.TapeEquiv
    (⟨[], bitToSymbol false, (List.replicate K' false).map bitToSymbol⟩ : Tape) _
  rw [List.map_replicate]
  refine ⟨rfl, fun _ => rfl, ?_⟩
  show Tape.ListEquiv (List.replicate K' (bitToSymbol false))
    (List.replicate (K' + 1 - 1) Symbol.zero ++ [Symbol.blank])
  rw [show bitToSymbol false = Symbol.zero from rfl, Nat.add_sub_cancel]
  exact ListEquiv_append_blanks _ 1

/-- **Empty-input s-m-n behavioral bridge (IFF).** The static witness
    `seq (prependKZeros K) M_e` accepts the empty input iff `M_e` accepts `0^K`.
    With `K := pairCode c 0` this is the empty-input clause-(1) for `smn_TM_exists`
    (it holds for every `c`: `K = 0` degenerates `prependKZeros 0` to a no-op and
    `0^0 = []`, but the substantive case is `K ≥ 1`). -/
theorem prependKZeros_seq_accepts_empty_iff {ne : Nat} (K : Nat) (hK : 0 < K) (M_e : TM ne) :
    accepts (seq (prependKZeros K) M_e) []
      ↔ accepts M_e (List.replicate K false) := by
  constructor
  · intro h_seq
    obtain ⟨N, hcfg, hrun⟩ := prependKZeros_run K hK [] Symbol.blank []
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
      cases N with
      | zero => rw [steps_zero] at hcfg
                exact absurd (congrArg Config.state hcfg) (by simp)
      | succ N => exact ⟨N, rfl⟩
    simp only [List.drop_nil] at hcfg
    have hM₂ := seq_accepts_imp (prependKZeros K) M_e [] N'
      (fun i hi => hrun i (by omega)) (congrArg Config.state hcfg) h_seq
    rw [show (steps (prependKZeros K) (initConfig (prependKZeros K) []) (N' + 1)).tape
          = (⟨[], Symbol.zero, List.replicate (K - 1) Symbol.zero ++ [Symbol.blank]⟩ : Tape)
        from congrArg Config.tape hcfg] at hM₂
    exact (accepts_TapeEquiv M_e (MachineState.running M_e.start)
      (prependKZeros_empty_output_TapeEquiv K hK)).mpr hM₂
  · intro hMe
    obtain ⟨N, hcfg, hrun⟩ := prependKZeros_run K hK [] Symbol.blank []
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
      cases N with
      | zero => rw [steps_zero] at hcfg
                exact absurd (congrArg Config.state hcfg) (by simp)
      | succ N => exact ⟨N, rfl⟩
    simp only [List.drop_nil] at hcfg
    have hM₂ : acceptsFromConfig M_e
        ⟨MachineState.running M_e.start,
          (steps (prependKZeros K) (initConfig (prependKZeros K) []) (N' + 1)).tape⟩ := by
      rw [show (steps (prependKZeros K) (initConfig (prependKZeros K) []) (N' + 1)).tape
            = (⟨[], Symbol.zero, List.replicate (K - 1) Symbol.zero ++ [Symbol.blank]⟩ : Tape)
          from congrArg Config.tape hcfg]
      exact (accepts_TapeEquiv M_e (MachineState.running M_e.start)
        (prependKZeros_empty_output_TapeEquiv K hK)).mp hMe
    refine seq_accepts_of_chain (prependKZeros K) M_e [] N' ?_ ?_ hM₂
    · intro i hi; exact hrun i (by omega)
    · exact congrArg Config.state hcfg

-- ============================================================================
-- Combined behavioral correctness through the dispatcher (clause (1), c ≥ 1)
-- ============================================================================

/-- **Generic seq bridge from a run-form.** If `P` reaches halt-accept at step
    `N` with output tape `tP` (running throughout), then `seq P M_e` accepts `x`
    iff `M_e` accepts from `⟨running M_e.start, tP⟩`. Packages
    `seq_accepts_imp` (forward) + `seq_accepts_of_chain` (backward). -/
theorem seq_accepts_iff_run {n m : Nat} (P : TM n) (M_e : TM m) (x : BitString)
    (N : Nat) (tP : Tape)
    (h_halt : steps P (initConfig P x) N
        = ⟨MachineState.halted HaltState.accept, tP⟩)
    (h_run : ∀ i < N, ∃ q, (steps P (initConfig P x) i).state = MachineState.running q) :
    accepts (seq P M_e) x ↔ acceptsFromConfig M_e ⟨MachineState.running M_e.start, tP⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at h_halt
              exact absurd (congrArg Config.state h_halt) (by simp [initConfig])
    | succ j => exact ⟨j, rfl⟩
  constructor
  · intro h_seq
    have h := seq_accepts_imp P M_e x j (fun i hi => h_run i (by omega))
      (congrArg Config.state h_halt) h_seq
    rwa [show (steps P (initConfig P x) (j + 1)).tape = tP
          from congrArg Config.tape h_halt] at h
  · intro h_M₂
    refine seq_accepts_of_chain P M_e x j (fun i hi => h_run i (by omega))
      (congrArg Config.state h_halt) ?_
    rw [show (steps P (initConfig P x) (j + 1)).tape = tP
          from congrArg Config.tape h_halt]
    exact h_M₂

/-- **Behavioral correctness of the dispatch witness** (clause (1) of
    `smn_TM_exists`, `c ≥ 1`, ALL inputs `x`). The witness
    `seq (dispatchStart (prependKZeros (pairCode c 0)) (counterPrependerCore c)) M_e`
    accepts `x` iff `M_e` accepts the padded input `0^{pairCode c |x|} · x` — the
    empty branch (`x = []`) via the static `prependKZeros`, the nonempty branch
    (`x = b::rest`) via `counterPrependerCore`. -/
theorem dispatch_seq_accepts_iff {ne : Nat} (c : Nat) (h_c : 0 < c) (M_e : TM ne)
    (x : BitString) :
    accepts (seq (dispatchStart (prependKZeros (pairCode c 0)) (counterPrependerCore c)) M_e) x
      ↔ accepts M_e (List.replicate (pairCode c x.length) false ++ x) := by
  cases x with
  | nil =>
    have hK : 0 < pairCode c 0 := by rw [pairCode_eq]; omega
    obtain ⟨NA, hAhalt, hArun⟩ := prependKZeros_run (pairCode c 0) hK [] Symbol.blank []
    simp only [List.drop_nil] at hAhalt
    obtain ⟨hPhalt, hPrun⟩ := dispatchStart_A_run (prependKZeros (pairCode c 0))
      (counterPrependerCore c) (initTape []) rfl NA
      ⟨[], Symbol.zero, List.replicate (pairCode c 0 - 1) Symbol.zero ++ [Symbol.blank]⟩
      hAhalt hArun
    rw [seq_accepts_iff_run _ M_e [] (1 + NA) _ hPhalt hPrun]
    simp only [List.length_nil, List.append_nil]
    exact (accepts_TapeEquiv M_e (MachineState.running M_e.start)
      (prependKZeros_empty_output_TapeEquiv (pairCode c 0) hK)).symm
  | cons b rest =>
    obtain ⟨NB, cfin, _h_cfin, hBhalt, hBrun⟩ := counterPrependerCore_run c h_c b rest
    have h_read : (initTape (b :: rest)).read = Symbol.zero ∨
        (initTape (b :: rest)).read = Symbol.one := by
      cases b with
      | false => exact Or.inl rfl
      | true => exact Or.inr rfl
    obtain ⟨hPhalt, hPrun⟩ := dispatchStart_B_run (prependKZeros (pairCode c 0))
      (counterPrependerCore c) (initTape (b :: rest)) h_read NB
      ⟨[Symbol.blank], Symbol.zero,
        List.replicate (c + triNat (((b :: rest).map bitToSymbol).length + c) - 1) Symbol.zero
          ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩
      hBhalt hBrun
    rw [seq_accepts_iff_run _ M_e (b :: rest) (1 + NB) _ hPhalt hPrun]
    exact (accepts_TapeEquiv M_e (MachineState.running M_e.start)
      (counterPrepender_output_TapeEquiv c h_c b rest cfin)).symm

/-- **Behavioral correctness of the dispatch witness for `c = 0`** (clause (1),
    ALL `x`). The witness uses `prependKZeros 0` (empty branch, `pairCode 0 0 = 0`,
    a no-op) and `counterPrependerCore 0` (nonempty branch, via the c=0
    cleanup-tail run-form). -/
theorem dispatch_seq_accepts_iff_zero {ne : Nat} (M_e : TM ne) (x : BitString) :
    accepts (seq (dispatchStart (prependKZeros 0) (counterPrependerCore 0)) M_e) x
      ↔ accepts M_e (List.replicate (pairCode 0 x.length) false ++ x) := by
  have hp00 : pairCode 0 0 = 0 := by rw [pairCode_eq]; rfl
  cases x with
  | nil =>
    obtain ⟨NA, hAhalt, hArun⟩ := prependKZeros_zero_run' (initTape [])
    obtain ⟨hPhalt, hPrun⟩ := dispatchStart_A_run (prependKZeros 0)
      (counterPrependerCore 0) (initTape []) rfl NA (initTape []) hAhalt hArun
    rw [seq_accepts_iff_run _ M_e [] (1 + NA) _ hPhalt hPrun]
    simp only [List.length_nil, hp00, List.replicate_zero, List.nil_append]
    exact Iff.rfl
  | cons b rest =>
    obtain ⟨NB, cfin, _h_cfin, hBhalt, hBrun⟩ := counterPrependerCore_run_zero b rest
    have h_read : (initTape (b :: rest)).read = Symbol.zero ∨
        (initTape (b :: rest)).read = Symbol.one := by
      cases b with
      | false => exact Or.inl rfl
      | true => exact Or.inr rfl
    obtain ⟨hPhalt, hPrun⟩ := dispatchStart_B_run (prependKZeros 0)
      (counterPrependerCore 0) (initTape (b :: rest)) h_read NB
      ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
        List.replicate (triNat (((b :: rest).map bitToSymbol).length) - 1) Symbol.zero
          ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩
      hBhalt hBrun
    rw [seq_accepts_iff_run _ M_e (b :: rest) (1 + NB) _ hPhalt hPrun]
    exact (accepts_TapeEquiv M_e (MachineState.running M_e.start)
      (counterPrepender_output_TapeEquiv_zero b rest cfin)).symm

-- ============================================================================
-- Combined step-count (clause (2), c ≥ 1) through the dispatcher
-- ============================================================================

/-- **Generic step-counted seq bridge from a run-form.** If `P` reaches
    halt-accept at step `N` with output `tP` and `M_e` accepts from
    `⟨running M_e.start, tP⟩` in `k` steps, then `seq P M_e` accepts `x` in
    `N + k` steps. (Step-counted `seq_accepts_iff_run`.) -/
theorem seq_acceptsIn_run {n m : Nat} (P : TM n) (M_e : TM m) (x : BitString)
    (N k : Nat) (tP : Tape)
    (h_halt : steps P (initConfig P x) N
        = ⟨MachineState.halted HaltState.accept, tP⟩)
    (h_run : ∀ i < N, ∃ q, (steps P (initConfig P x) i).state = MachineState.running q)
    (h_M₂ : acceptsFromConfigIn M_e ⟨MachineState.running M_e.start, tP⟩ k) :
    acceptsIn (seq P M_e) x (N + k) := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at h_halt
              exact absurd (congrArg Config.state h_halt) (by simp [initConfig])
    | succ j => exact ⟨j, rfl⟩
  refine seq_acceptsIn_of_chain P M_e x j (fun i hi => h_run i (by omega))
    (congrArg Config.state h_halt) k ?_
  rw [show (steps P (initConfig P x) (j + 1)).tape = tP
        from congrArg Config.tape h_halt]
  exact h_M₂

/-- Flat-4 domination with one extra dispatch step folded in (`1 + T`): the
    leading `+1` is absorbed by the `B + B·s² + B·s³` slack of `flat4_dominates`
    (since `B ≥ 1`). Used for the nonempty dispatcher branch. -/
theorem cpc_flat4_dominates_succ (T c n e k : Nat) (hc : 1 ≤ c) (hk1 : 1 ≤ k)
    (hT : T ≤ 5 * ((c + n + 2) * (c + n + 2) * (c + n + 2) * (c + n + 2))) :
    (1 + T) + k ≤ Polynomial.eval (Polynomial.flat 4 ((e + c + 1) * (e + c + 1) + 1))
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

/-- Flat-4 domination for the empty branch: the static `prependKZeros (pairCode
    c 0)` + 1 dispatch step (`pairCode c 0 + 2` total) plus `k` is dominated by
    `eval q_smn (k+e+c)` — note the eval argument is `k+e+c` (`|x|=0`), not
    `k+e+c+n+1`. -/
theorem prepend_empty_flat4_dominates (c e k : Nat) (hc : 1 ≤ c) (hk1 : 1 ≤ k) :
    (pairCode c 0 + 2) + k
      ≤ Polynomial.eval (Polynomial.flat 4 ((e + c + 1) * (e + c + 1) + 1)) (k + e + c) := by
  refine flat4_dominates ?_ ?_
  · have hBs : k + e + c ≤ ((e + c + 1) * (e + c + 1) + 1) * (k + e + c) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have hpc : pairCode c 0 = c + triNat c := by rw [pairCode_eq, Nat.zero_add]
    have htri : triNat c ≤ c * c := triNat_le_sq c
    have hexp : (c + 1) * (c + 1) = c * c + c + (c + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    have hcs : c + 1 ≤ k + e + c := by omega
    have hsq : (c + 1) * (c + 1) ≤ (k + e + c) * (k + e + c) := Nat.mul_le_mul hcs hcs
    have hBs2 : (k + e + c) * (k + e + c)
        ≤ ((e + c + 1) * (e + c + 1) + 1) * ((k + e + c) * (k + e + c)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- **Step-count correctness of the dispatch witness, flat-4 form** (clause (2)
    of `smn_TM_exists`, `c ≥ 1`, ALL inputs `x`, `k ≥ 1`). If `M_e` accepts the
    padded input within `k` steps, the witness accepts `x` within
    `eval (flat 4 ((e+c+1)²+1)) (k+e+c+|x|)` steps. -/
theorem dispatch_seq_acceptsIn_flat4 {ne : Nat} (c : Nat) (h_c : 0 < c) (M_e : TM ne)
    (x : BitString) (k e : Nat) (hk1 : 1 ≤ k)
    (hMe : acceptsIn M_e (List.replicate (pairCode c x.length) false ++ x) k) :
    acceptsIn (seq (dispatchStart (prependKZeros (pairCode c 0)) (counterPrependerCore c)) M_e) x
      (Polynomial.eval (Polynomial.flat 4 ((e + c + 1) * (e + c + 1) + 1))
        (k + e + c + x.length)) := by
  cases x with
  | nil =>
    have hK : 0 < pairCode c 0 := by rw [pairCode_eq]; omega
    simp only [List.length_nil, List.append_nil] at hMe
    obtain ⟨NA, hAhalt, hArun⟩ := prependKZeros_run (pairCode c 0) hK [] Symbol.blank []
    simp only [List.drop_nil] at hAhalt
    obtain ⟨hPhalt, hPrun⟩ := dispatchStart_A_run (prependKZeros (pairCode c 0))
      (counterPrependerCore c) (initTape []) rfl NA
      ⟨[], Symbol.zero, List.replicate (pairCode c 0 - 1) Symbol.zero ++ [Symbol.blank]⟩
      hAhalt hArun
    have hM₂ : acceptsFromConfigIn M_e ⟨MachineState.running M_e.start,
        ⟨[], Symbol.zero, List.replicate (pairCode c 0 - 1) Symbol.zero ++ [Symbol.blank]⟩⟩ k :=
      acceptsFromConfigIn_TapeEquiv M_e (MachineState.running M_e.start)
        (prependKZeros_empty_output_TapeEquiv (pairCode c 0) hK) k
        (acceptsIn_iff_acceptsFromConfigIn.mp hMe)
    have hseq := seq_acceptsIn_run _ M_e [] (1 + NA) k _ hPhalt hPrun hM₂
    have hNA : NA ≤ pairCode c 0 + 1 :=
      run_count_le_runBounded (prependKZeros (pairCode c 0))
        (prependKZeros_runBounded (pairCode c 0) hK [] Symbol.blank [] (Nat.le_refl _))
        (congrArg Config.state hAhalt) hArun
    refine acceptsIn_mono ?_ hseq
    have hdom := prepend_empty_flat4_dominates c e k h_c hk1
    simp only [List.length_nil, Nat.add_zero]
    omega
  | cons b rest =>
    obtain ⟨NB, cfin, _h_cfin, hBhalt, hBrun⟩ := counterPrependerCore_run c h_c b rest
    have h_read : (initTape (b :: rest)).read = Symbol.zero ∨
        (initTape (b :: rest)).read = Symbol.one := by
      cases b with
      | false => exact Or.inl rfl
      | true => exact Or.inr rfl
    obtain ⟨hPhalt, hPrun⟩ := dispatchStart_B_run (prependKZeros (pairCode c 0))
      (counterPrependerCore c) (initTape (b :: rest)) h_read NB
      ⟨[Symbol.blank], Symbol.zero,
        List.replicate (c + triNat (((b :: rest).map bitToSymbol).length + c) - 1) Symbol.zero
          ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩
      hBhalt hBrun
    have hM₂ : acceptsFromConfigIn M_e ⟨MachineState.running M_e.start,
        ⟨[Symbol.blank], Symbol.zero,
          List.replicate (c + triNat (((b :: rest).map bitToSymbol).length + c) - 1) Symbol.zero
            ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩⟩ k :=
      acceptsFromConfigIn_TapeEquiv M_e (MachineState.running M_e.start)
        (counterPrepender_output_TapeEquiv c h_c b rest cfin) k
        (acceptsIn_iff_acceptsFromConfigIn.mp hMe)
    have hseq := seq_acceptsIn_run _ M_e (b :: rest) (1 + NB) k _ hPhalt hPrun hM₂
    have hNB : NB ≤ 5 * ((c + rest.length + 2) * (c + rest.length + 2)
        * (c + rest.length + 2) * (c + rest.length + 2)) := by
      obtain ⟨Ns, cfins, _, hScfg, hSle, hSrun⟩ :=
        counterPrependerCore_steps_le c h_c b rest (hB := cpcStepBound_le c rest.length h_c)
      exact run_count_le_runBounded (counterPrependerCore c)
        (⟨Ns, hSle, hScfg, hSrun⟩ : RunBounded (counterPrependerCore c)
          (initTape (b :: rest)) _ _)
        (congrArg Config.state hBhalt) hBrun
    refine acceptsIn_mono ?_ hseq
    have hdom := cpc_flat4_dominates_succ NB c rest.length e k h_c hk1 hNB
    rw [show k + e + c + (b :: rest).length = k + e + c + rest.length + 1 from rfl]
    omega

-- ============================================================================
-- Piece C: `prependKZeros 0` no-op bridge (c=0 empty quadrant)
-- ============================================================================

/-- **`prependKZeros 0` is a tape-preserving 1-step accept.** (Run-form: the
    no-op writes the head symbol back and stays.) -/
theorem prependKZeros_zero_run (t : Tape) :
    steps (prependKZeros 0) ⟨MachineState.running (prependKZeros 0).start, t⟩ 1
      = ⟨MachineState.halted HaltState.accept, t⟩ := by
  show step (prependKZeros 0) ⟨MachineState.running (prependKZeros 0).start, t⟩ = _
  unfold step
  simp [prependKZeros, applyMove, Tape.write_read]

/-- **Empty-input s-m-n bridge, ALL `K`** (generalizes
    `prependKZeros_seq_accepts_empty_iff` to `K = 0`). With `K := pairCode c 0`
    this is the empty-input clause (1) for EVERY `c` (the `c = 0` case uses the
    `prependKZeros 0` no-op: `0^{pairCode 0 0} = 0^0 = []`). -/
theorem prependKZeros_seq_accepts_empty_iff_gen {ne : Nat} (K : Nat) (M_e : TM ne) :
    accepts (seq (prependKZeros K) M_e) []
      ↔ accepts M_e (List.replicate K false) := by
  cases K with
  | zero =>
    rw [seq_accepts_iff_run (prependKZeros 0) M_e [] 1 (initTape [])
        (prependKZeros_zero_run (initTape []))
        (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0
          exact ⟨(prependKZeros 0).start, rfl⟩)]
    exact Iff.rfl
  | succ K' =>
    exact prependKZeros_seq_accepts_empty_iff (K' + 1) (Nat.succ_pos K') M_e

/-- **Step-count correctness of the dispatch witness for `c = 0`** (clause (2),
    ALL `x`). Requires `e ≥ 1` (every valid index, `tmEncode_pos`) and `k ≥ 1` —
    the `e ≥ 1` provides the coefficient-cap room that `c ≥ 1` gives in the main
    case (`cpc_flat4_dominates_zero`). Uses `counterPrependerCore_steps_le_zero`. -/
theorem dispatch_seq_acceptsIn_flat4_zero {ne : Nat} (M_e : TM ne)
    (x : BitString) (k e : Nat) (he : 1 ≤ e) (hk1 : 1 ≤ k)
    (hMe : acceptsIn M_e (List.replicate (pairCode 0 x.length) false ++ x) k) :
    acceptsIn (seq (dispatchStart (prependKZeros 0) (counterPrependerCore 0)) M_e) x
      (Polynomial.eval (Polynomial.flat 4 ((e + 0 + 1) * (e + 0 + 1) + 1))
        (k + e + 0 + x.length)) := by
  have hp00 : pairCode 0 0 = 0 := by rw [pairCode_eq]; rfl
  cases x with
  | nil =>
    simp only [List.length_nil, hp00, List.replicate_zero, List.nil_append] at hMe
    obtain ⟨hPhalt, hPrun⟩ := dispatchStart_A_run (prependKZeros 0)
      (counterPrependerCore 0) (initTape []) rfl 1 (initTape [])
      (prependKZeros_zero_run (initTape []))
      (fun i hi => by have hi0 : i = 0 := by omega
                      subst hi0; exact ⟨(prependKZeros 0).start, rfl⟩)
    have hM₂ : acceptsFromConfigIn M_e ⟨MachineState.running M_e.start, initTape []⟩ k :=
      acceptsIn_iff_acceptsFromConfigIn.mp hMe
    have hseq := seq_acceptsIn_run _ M_e [] (1 + 1) k _ hPhalt hPrun hM₂
    refine acceptsIn_mono ?_ hseq
    simp only [List.length_nil]
    refine flat4_dominates ?_ ?_
    · have : k + e + 0 + 0 ≤ ((e + 0 + 1) * (e + 0 + 1) + 1) * (k + e + 0 + 0) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have hB5 : 5 ≤ (e + 0 + 1) * (e + 0 + 1) + 1 := by
        have h22 : 2 * 2 ≤ (e + 0 + 1) * (e + 0 + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      omega
  | cons b rest =>
    obtain ⟨NB, cfin, _h_cfin, hBhalt, hNBle, hBrun⟩ :=
      counterPrependerCore_steps_le_zero b rest (hB := cpcStepBound_le_zero rest.length)
    have h_read : (initTape (b :: rest)).read = Symbol.zero ∨
        (initTape (b :: rest)).read = Symbol.one := by
      cases b with
      | false => exact Or.inl rfl
      | true => exact Or.inr rfl
    obtain ⟨hPhalt, hPrun⟩ := dispatchStart_B_run (prependKZeros 0)
      (counterPrependerCore 0) (initTape (b :: rest)) h_read NB
      ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
        List.replicate (triNat (((b :: rest).map bitToSymbol).length) - 1) Symbol.zero
          ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩
      hBhalt hBrun
    have hM₂ : acceptsFromConfigIn M_e ⟨MachineState.running M_e.start,
        ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
          List.replicate (triNat (((b :: rest).map bitToSymbol).length) - 1) Symbol.zero
            ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩⟩ k :=
      acceptsFromConfigIn_TapeEquiv M_e (MachineState.running M_e.start)
        (counterPrepender_output_TapeEquiv_zero b rest cfin) k
        (acceptsIn_iff_acceptsFromConfigIn.mp hMe)
    have hseq := seq_acceptsIn_run _ M_e (b :: rest) (1 + NB) k _ hPhalt hPrun hM₂
    refine acceptsIn_mono ?_ hseq
    have hdom := cpc_flat4_dominates_zero NB rest.length e k he hk1 hNBle
    rw [show k + e + 0 + (b :: rest).length = k + e + 0 + rest.length + 1 from rfl]
    omega

-- ============================================================================
-- Piece F (c ≥ 1 case): the `smn_TM_exists` witness spec, all 4 clauses
-- ============================================================================

/-- A TM never accepts at step 0, so any `acceptsIn` bound is `≥ 1`. -/
theorem acceptsIn_pos {n : Nat} {tm : TM n} {input : BitString} {k : Nat}
    (h : acceptsIn tm input k) : 1 ≤ k := by
  obtain ⟨j, hjk, hj⟩ := h
  cases j with
  | zero => rw [steps_zero] at hj; exact absurd hj (by simp [initConfig])
  | succ j => omega

/-- **The `smn_TM_exists` witness specification for `c ≥ 1` and a valid index
    `e`** (all four clauses). The witness is
    `seq (dispatchStart (prependKZeros (pairCode c 0)) (counterPrependerCore c)) M_e`
    and `q_smn = flat 4 ((e+c+1)²+1)`. This is the full Piece-F assembly for the
    main case; the remaining work for the axiom is the `c = 0` quadrant and the
    `tmDecode e = none` branch. -/
theorem smn_witness_spec_pos (e c : Nat) (h_c : 0 < c) (Me : Σ n, TM n)
    (hMe : tmDecode e = some Me) :
    ∃ (M : Σ n, TM n) (q_smn : Polynomial),
      (∀ x : BitString,
        (∃ k, (steps M.2 (initConfig M.2 x) k).state =
               MachineState.halted HaltState.accept) ↔
        ∃ M_e : Σ n, TM n, tmDecode e = some M_e ∧
          ∃ k, (steps M_e.2 (initConfig M_e.2
               (List.replicate (pairCode c x.length) false ++ x)) k).state =
               MachineState.halted HaltState.accept) ∧
      (∀ (x : BitString) (k : Nat) (M_e : Σ n, TM n),
        tmDecode e = some M_e →
        acceptsIn M_e.2 (List.replicate (pairCode c x.length) false ++ x) k →
        acceptsIn M.2 x (Polynomial.eval q_smn (k + e + c + x.length))) ∧
      q_smn.length ≤ 5 ∧
      (∀ i, Polynomial.coef q_smn i ≤ (e + c + 1) * (e + c + 1) + 1) := by
  obtain ⟨ne, M_e⟩ := Me
  refine ⟨⟨_, seq (dispatchStart (prependKZeros (pairCode c 0))
      (counterPrependerCore c)) M_e⟩,
    Polynomial.flat 4 ((e + c + 1) * (e + c + 1) + 1), ?_, ?_, ?_, ?_⟩
  · -- clause (1): behavioral correctness
    intro x
    show accepts (seq (dispatchStart (prependKZeros (pairCode c 0))
      (counterPrependerCore c)) M_e) x ↔ _
    rw [dispatch_seq_accepts_iff c h_c M_e x]
    constructor
    · intro ha; exact ⟨⟨ne, M_e⟩, hMe, ha⟩
    · rintro ⟨M_e', hM_e', ha⟩
      have heq : M_e' = ⟨ne, M_e⟩ := Option.some.inj (hM_e'.symm.trans hMe)
      rw [heq] at ha; exact ha
  · -- clause (2): step-count overhead
    intro x k M_e' hM_e' hacc
    have heq : M_e' = ⟨ne, M_e⟩ := Option.some.inj (hM_e'.symm.trans hMe)
    rw [heq] at hacc
    exact dispatch_seq_acceptsIn_flat4 c h_c M_e x k e (acceptsIn_pos hacc) hacc
  · -- clause (3): length ≤ 5
    simp [Polynomial.flat_length]
  · -- clause (4): coefficient bound
    intro i
    rw [Polynomial.coef_flat]
    split <;> omega

-- ============================================================================
-- Piece F (tmDecode e = none case): a trivial always-rejecting witness
-- ============================================================================

/-- A 1-state TM that immediately halt-rejects on any input. -/
def rejAll : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ _ =>
    { nextState := MachineState.halted HaltState.reject
      write := Symbol.blank
      move := Direction.stay }

theorem rejAll_state_succ (x : BitString) (j : Nat) :
    (steps rejAll (initConfig rejAll x) (j + 1)).state
      = MachineState.halted HaltState.reject := by
  induction j with
  | zero => rfl
  | succ j ih => rw [steps_succ, halted_stays ⟨_, ih⟩]; exact ih

theorem rejAll_never_accepts (x : BitString) :
    ¬ ∃ k, (steps rejAll (initConfig rejAll x) k).state
        = MachineState.halted HaltState.accept := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => rw [steps_zero] at hk; simp [initConfig] at hk
  | succ j => rw [rejAll_state_succ] at hk; exact absurd hk (by simp)

/-- **The `smn_TM_exists` witness specification when `tmDecode e = none`.** Both
    sides of clause (1) are false (the RHS needs `tmDecode e = some M_e`), so the
    always-rejecting `rejAll` works; clause (2) is vacuous. -/
theorem smn_witness_spec_none (e c : Nat) (hMe : tmDecode e = none) :
    ∃ (M : Σ n, TM n) (q_smn : Polynomial),
      (∀ x : BitString,
        (∃ k, (steps M.2 (initConfig M.2 x) k).state =
               MachineState.halted HaltState.accept) ↔
        ∃ M_e : Σ n, TM n, tmDecode e = some M_e ∧
          ∃ k, (steps M_e.2 (initConfig M_e.2
               (List.replicate (pairCode c x.length) false ++ x)) k).state =
               MachineState.halted HaltState.accept) ∧
      (∀ (x : BitString) (k : Nat) (M_e : Σ n, TM n),
        tmDecode e = some M_e →
        acceptsIn M_e.2 (List.replicate (pairCode c x.length) false ++ x) k →
        acceptsIn M.2 x (Polynomial.eval q_smn (k + e + c + x.length))) ∧
      q_smn.length ≤ 5 ∧
      (∀ i, Polynomial.coef q_smn i ≤ (e + c + 1) * (e + c + 1) + 1) := by
  refine ⟨⟨1, rejAll⟩, Polynomial.flat 4 ((e + c + 1) * (e + c + 1) + 1),
    ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro ha; exact absurd ha (rejAll_never_accepts x)
    · rintro ⟨M_e, hM_e, _⟩; rw [hMe] at hM_e; exact absurd hM_e (by simp)
  · intro x k M_e hM_e _; rw [hMe] at hM_e; exact absurd hM_e (by simp)
  · simp [Polynomial.flat_length]
  · intro i; rw [Polynomial.coef_flat]; split <;> omega

-- ============================================================================
-- Piece F (final reduction): smn_TM_exists ⇐ the single c=0 nonempty lemma
-- ============================================================================

/-- The `smn_TM_exists` existential spec (abstracted over `e, c`), matching the
    `private axiom smn_TM_exists` in `PNP.TM.SMN` verbatim. -/
def SmnSpec (e c : Nat) : Prop :=
  ∃ (M : Σ n, TM n) (q_smn : Polynomial),
    (∀ x : BitString,
      (∃ k, (steps M.2 (initConfig M.2 x) k).state =
             MachineState.halted HaltState.accept) ↔
      ∃ M_e : Σ n, TM n, tmDecode e = some M_e ∧
        ∃ k, (steps M_e.2 (initConfig M_e.2
             (List.replicate (pairCode c x.length) false ++ x)) k).state =
             MachineState.halted HaltState.accept) ∧
    (∀ (x : BitString) (k : Nat) (M_e : Σ n, TM n),
      tmDecode e = some M_e →
      acceptsIn M_e.2 (List.replicate (pairCode c x.length) false ++ x) k →
      acceptsIn M.2 x (Polynomial.eval q_smn (k + e + c + x.length))) ∧
    q_smn.length ≤ 5 ∧
    (∀ i, Polynomial.coef q_smn i ≤ (e + c + 1) * (e + c + 1) + 1)

/-- **The `smn_TM_exists` witness spec for `c = 0` and a valid index `e`** (all
    four clauses). Same dispatch witness as the main case but with
    `counterPrependerCore 0` (behavioral via `dispatch_seq_accepts_iff_zero`,
    step-count via `dispatch_seq_acceptsIn_flat4_zero`). The clause-(2) coefficient
    cap is large enough because every valid index `e = tmEncode M_e ≥ 1`
    (`tmEncode_pos` + `tmEncode_of_tmDecode`) — the c=0 e=0 corner is vacuous. -/
theorem smn_witness_spec_zero (e : Nat) (Me : Σ n, TM n) (hMe : tmDecode e = some Me) :
    SmnSpec e 0 := by
  obtain ⟨ne, M_e⟩ := Me
  have he : 1 ≤ e := by
    have hee := tmEncode_of_tmDecode hMe
    rw [← hee]; exact tmEncode_pos ⟨ne, M_e⟩
  refine ⟨⟨_, seq (dispatchStart (prependKZeros 0) (counterPrependerCore 0)) M_e⟩,
    Polynomial.flat 4 ((e + 0 + 1) * (e + 0 + 1) + 1), ?_, ?_, ?_, ?_⟩
  · intro x
    show accepts (seq (dispatchStart (prependKZeros 0) (counterPrependerCore 0)) M_e) x ↔ _
    rw [dispatch_seq_accepts_iff_zero M_e x]
    constructor
    · intro ha; exact ⟨⟨ne, M_e⟩, hMe, ha⟩
    · rintro ⟨M_e', hM_e', ha⟩
      have heq : M_e' = ⟨ne, M_e⟩ := Option.some.inj (hM_e'.symm.trans hMe)
      rw [heq] at ha; exact ha
  · intro x k M_e' hM_e' hacc
    have heq : M_e' = ⟨ne, M_e⟩ := Option.some.inj (hM_e'.symm.trans hMe)
    rw [heq] at hacc
    exact dispatch_seq_acceptsIn_flat4_zero M_e x k e he (acceptsIn_pos hacc) hacc
  · simp [Polynomial.flat_length]
  · intro i; rw [Polynomial.coef_flat]; split <;> omega

/-- **The `smn_TM_exists` existential spec holds for ALL `e, c`** — composes
    `smn_witness_spec_none` (decode = none), `smn_witness_spec_zero` (`c = 0`,
    valid index), and `smn_witness_spec_pos` (`c ≥ 1`). This is exactly the body
    of the `private axiom smn_TM_exists` (SMN.lean:85), so the axiom is now a
    theorem and can be deleted. -/
theorem smn_spec_all (e c : Nat) : SmnSpec e c := by
  rcases h : tmDecode e with _ | Me
  · exact smn_witness_spec_none e c h
  · rcases Nat.eq_zero_or_pos c with rfl | hpos
    · exact smn_witness_spec_zero e Me h
    · exact smn_witness_spec_pos e c hpos Me h

-- ============================================================================
-- Piece G: the COMPUTABLE s-m-n witness (validity-checked via `tmDecode'`)
-- ============================================================================

/-- **Computable s-m-n witness machine.** Decodes `e` with the *computable*
    `tmDecode'`. Because `tmDecode'` returns a spurious TM on a non-encoding `e`
    (whereas the spec is phrased over the noncomputable `tmDecode`), it re-checks
    `tmEncode Me = e`; this guard exactly recovers `tmDecode e = some Me` (the
    validity bridge `smnWitness_some` / `smnWitness_none`). On a valid index it is
    the dispatch+prepend s-m-n machine over the decoded `M_e`; otherwise it
    rejects everything. This makes `smn` (its encoding) genuinely computable, so a
    universal machine can compute `smn n n` on its tape (UTM prerequisite). -/
def smnWitness (e c : Nat) : Σ n, TM n :=
  match tmDecode' e with
  | some Me =>
      if tmEncode Me = e then
        ⟨_, seq (dispatchStart (prependKZeros (pairCode c 0)) (counterPrependerCore c)) Me.2⟩
      else ⟨1, rejAll⟩
  | none => ⟨1, rejAll⟩

/-- On a valid index (`tmDecode e = some Me`), `smnWitness` is the dispatch
    witness over `Me`. Bridges the computable `tmDecode'` to the noncomputable
    `tmDecode` via the `tmEncode Me = e` re-check. -/
theorem smnWitness_some (e c : Nat) (Me : Σ n, TM n) (hMe : tmDecode e = some Me) :
    smnWitness e c =
      ⟨_, seq (dispatchStart (prependKZeros (pairCode c 0)) (counterPrependerCore c)) Me.2⟩ := by
  have he : tmEncode Me = e := tmEncode_of_tmDecode hMe
  have hd' : tmDecode' e = some Me := by rw [← he]; exact tmDecode'_tmEncode Me
  simp only [smnWitness, hd']
  rw [if_pos he]

/-- On a non-index (`tmDecode e = none`), `smnWitness` rejects everything. -/
theorem smnWitness_none (e c : Nat) (hMe : tmDecode e = none) :
    smnWitness e c = ⟨1, rejAll⟩ := by
  rcases hd' : tmDecode' e with _ | Me'
  · simp only [smnWitness, hd']
  · have hne : tmEncode Me' ≠ e := by
      intro h
      rw [← h, tmDecode_tmEncode] at hMe
      exact absurd hMe (by simp)
    simp only [smnWitness, hd', if_neg hne]

end PNP.TM
