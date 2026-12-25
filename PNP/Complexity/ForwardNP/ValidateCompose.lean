import PNP.Complexity.NTMCombinators
import PNP.Complexity.ForwardNP.Validate
import PNP.Complexity.ForwardNP.Resolve

/-!
# Validator composition (poly-time front-end, run-form bridge)

`Validate.lean` proves the validator's *logical* spec (totality, accepts-valid,
accepts-only-valid) in terms of raw `steps`. To compose `validateSD` in front of the
verifier (`seq validateSD resetToStart`), we need its accepting scan in the **run-form**
`RunTo` (halts-accept leaving a tape, *running throughout*) that `RunTo.seq` /
`seq_run_compose` consume.

This file lifts the scan to `RunTo` (`validateSD_scan_run`). The reset gadget and the
full front-end composition (re-proving the verifier iff for `verifierFull`) build on top.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM

/-- **Prepend two running steps to a `RunTo`.** If the first step stays running and two
    steps return to the start state on tape `t'`, a `RunTo` from `t'` extends to one from
    `t` (with `2` more steps, still running throughout). -/
theorem runTo_prepend2 {n : Nat} {M : TM n} {t t' tout : Tape}
    (hstep1 : ∃ q, (steps M ⟨MachineState.running M.start, t⟩ 1).state = MachineState.running q)
    (h2 : steps M ⟨MachineState.running M.start, t⟩ 2 = ⟨MachineState.running M.start, t'⟩)
    (hcont : RunTo M t' tout) : RunTo M t tout := by
  obtain ⟨N', hacc, hrun⟩ := hcont
  refine ⟨2 + N', ?_, ?_⟩
  · rw [steps_add, h2]; exact hacc
  · intro i hi
    rcases Nat.lt_or_ge i 2 with hlt | hge
    · match i, hlt with
      | 0, _ => exact ⟨M.start, rfl⟩
      | 1, _ => exact hstep1
      | k + 2, hk => exact absurd hk (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2 + j := ⟨i - 2, by omega⟩
      rw [steps_add, h2]
      exact hrun j (by omega)

/-- **The validator scan as a `RunTo`.** From a tape whose forward content is
    `(dbl x).map ++ zero :: one :: rest`, `validateSD` halt-accepts (running throughout)
    with the head on the separator `one`. This is `validateSD_scan` strengthened to the
    run-form that `RunTo.seq` composes. -/
theorem validateSD_scan_run (x : BitString) :
    ∀ (L rest : List Symbol) (h : Symbol) (t : List Symbol),
      h :: t = (dbl x).map bitToSymbol ++ Symbol.zero :: Symbol.one :: rest →
      RunTo validateSD ⟨L, h, t⟩
        ⟨Symbol.zero :: ((dbl x).map bitToSymbol).reverse ++ L, Symbol.one, rest⟩ := by
  induction x with
  | nil =>
      intro L rest h t hc
      simp only [dbl, List.map_nil, List.nil_append] at hc
      obtain ⟨rfl, rfl⟩ := List.cons.inj hc
      refine ⟨2, ?_, ?_⟩
      · show steps validateSD ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.zero, Symbol.one :: rest⟩⟩ 2
            = ⟨MachineState.halted HaltState.accept, ⟨Symbol.zero :: L, Symbol.one, rest⟩⟩
        rfl
      · intro i hi
        match i, hi with
        | 0, _ => exact ⟨_, rfl⟩
        | 1, _ => exact ⟨_, rfl⟩
        | k + 2, h => exact absurd h (by omega)
  | cons b bs ih =>
      intro L rest h t hc
      simp only [dbl, List.map_cons, List.cons_append] at hc
      obtain ⟨rfl, rfl⟩ := List.cons.inj hc
      obtain ⟨z0, Z', hZ⟩ : ∃ z0 Z',
          (dbl bs).map bitToSymbol ++ Symbol.zero :: Symbol.one :: rest = z0 :: Z' := by
        cases (dbl bs).map bitToSymbol with
        | nil => exact ⟨_, _, rfl⟩
        | cons a as => exact ⟨_, _, rfl⟩
      rw [show (⟨Symbol.zero :: ((dbl (b :: bs)).map bitToSymbol).reverse ++ L, Symbol.one, rest⟩ : Tape)
            = ⟨Symbol.zero :: ((dbl bs).map bitToSymbol).reverse ++ bitToSymbol b :: bitToSymbol b :: L,
                Symbol.one, rest⟩ from by
          simp only [dbl, List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
            List.nil_append]]
      refine runTo_prepend2 ?_ ?_ (ih (bitToSymbol b :: bitToSymbol b :: L) rest z0 Z' hZ.symm)
      · cases b <;> exact ⟨_, rfl⟩
      · show steps validateSD ⟨MachineState.running ⟨0, by omega⟩,
              ⟨L, bitToSymbol b,
                bitToSymbol b :: ((dbl bs).map bitToSymbol ++ Symbol.zero :: Symbol.one :: rest)⟩⟩ 2
            = ⟨MachineState.running ⟨0, by omega⟩, ⟨bitToSymbol b :: bitToSymbol b :: L, z0, Z'⟩⟩
        rw [hZ, validateSD_pair b L z0 Z']

-- ============================================================================
-- The head-reset gadget (walk back to position 0 after the scan)
-- ============================================================================

/-- `walkLeftToBlank` as a `RunTo`: from `⟨left, head, right⟩` (nonblank head/left) it
    walks left to the far-left blank, leaving `⟨[], blank, left.reverse ++ [head] ++ right⟩`. -/
theorem walkLeftToBlank_runTo (left right : List Symbol) (head : Symbol)
    (hhead : head ≠ Symbol.blank) (hleft : ∀ s ∈ left, s ≠ Symbol.blank) :
    RunTo walkLeftToBlank ⟨left, head, right⟩
      ⟨[], Symbol.blank, left.reverse ++ [head] ++ right⟩ :=
  run_of_parts walkLeftToBlank ⟨MachineState.running walkLeftToBlank.start, ⟨left, head, right⟩⟩
    (left.length + 2) ⟨[], Symbol.blank, left.reverse ++ [head] ++ right⟩
    (walkLeftToBlank_acceptsAt left hhead hleft)
    (walkLeftToBlank_tape_at left hhead hleft)
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToBlank_running_at i left right head hhead hleft (by omega)⟩)

/-- **The head-reset gadget**: walk left to the boundary, then one step right — returns the
    head to position 0 (leaving a stray boundary `blank` in the left list, `TapeEquiv` to the
    real start). `= seq walkLeftToBlank moveRightOnce`. -/
def resetToStart : TM (1 + 1) := seq walkLeftToBlank moveRightOnce

/-- `resetToStart` as a `RunTo`. -/
theorem resetToStart_run (left right : List Symbol) (head : Symbol)
    (hhead : head ≠ Symbol.blank) (hleft : ∀ s ∈ left, s ≠ Symbol.blank) :
    RunTo resetToStart ⟨left, head, right⟩
      (⟨[], Symbol.blank, left.reverse ++ [head] ++ right⟩ : Tape).moveRight :=
  RunTo.seq (walkLeftToBlank_runTo left right head hhead hleft)
    (RunTo.ofStep moveRightOnce (step_moveRightOnce _))

-- ============================================================================
-- The full front-end on valid inputs: scan + reset = identity up to TapeEquiv
-- ============================================================================

/-- **The front-end on a valid encoding.** `seq validateSD resetToStart` carries
    `initTape (encodeSD x cert)` to `moveRight (moveLeft (initTape …))` — i.e. it
    halt-accepts leaving the original tape with a single stray boundary `blank` in the
    left list (running throughout). -/
theorem frontend_run (x cert : BitString) :
    RunTo (seq validateSD resetToStart) (initTape (encodeSD x cert))
      (Tape.moveLeft (initTape (encodeSD x cert))).moveRight := by
  obtain ⟨a, l', hal⟩ : ∃ a l', encodeSD x cert = a :: l' := by
    unfold encodeSD
    cases dbl x with
    | nil => exact ⟨false, true :: cert, rfl⟩
    | cons e es => exact ⟨e, es ++ false :: true :: cert, rfl⟩
  have hcontent : bitToSymbol a :: l'.map bitToSymbol
      = (dbl x).map bitToSymbol ++ Symbol.zero :: Symbol.one :: cert.map bitToSymbol := by
    have h := congrArg (List.map bitToSymbol) hal
    rw [show encodeSD x cert = dbl x ++ false :: true :: cert from rfl] at h
    simpa only [List.map_cons, List.map_append] using h.symm
  have hinit : initTape (encodeSD x cert) = ⟨[], bitToSymbol a, l'.map bitToSymbol⟩ := by
    rw [hal]; rfl
  have hscan := validateSD_scan_run x [] (cert.map bitToSymbol)
    (bitToSymbol a) (l'.map bitToSymbol) hcontent
  simp only [List.append_nil] at hscan
  rw [← hinit] at hscan
  have hleft' : ∀ s ∈ Symbol.zero :: ((dbl x).map bitToSymbol).reverse, s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_cons.1 hs with h | h
    · rw [h]; decide
    · rw [List.mem_reverse, List.mem_map] at h; obtain ⟨y, _, rfl⟩ := h; cases y <;> decide
  have hreset := resetToStart_run (Symbol.zero :: ((dbl x).map bitToSymbol).reverse)
    (cert.map bitToSymbol) Symbol.one (by decide) hleft'
  rw [show (⟨[], Symbol.blank,
        (Symbol.zero :: ((dbl x).map bitToSymbol).reverse).reverse ++ [Symbol.one]
          ++ cert.map bitToSymbol⟩ : Tape)
        = Tape.moveLeft (initTape (encodeSD x cert)) from by
      rw [hinit]
      show (⟨[], Symbol.blank,
          (Symbol.zero :: ((dbl x).map bitToSymbol).reverse).reverse ++ [Symbol.one]
            ++ cert.map bitToSymbol⟩ : Tape)
          = ⟨[], Symbol.blank, bitToSymbol a :: l'.map bitToSymbol⟩
      congr 1
      rw [hcontent]
      simp only [List.reverse_cons, List.reverse_reverse, List.append_assoc, List.cons_append,
        List.nil_append]] at hreset
  exact RunTo.seq hscan hreset

/-- **Front-end = identity up to `TapeEquiv`.** There is a `RunTo` of the front-end from
    `initTape (encodeSD x cert)` to a tape `TapeEquiv` to it. This is the bridge that lets
    `seq frontend verifierRT2` reproduce `verifierRT2`'s acceptance on valid inputs (via
    `seq_accept_{compose,decompose}` + `accepts_TapeEquiv`). -/
theorem frontend_run_tapeEquiv (x cert : BitString) :
    ∃ tmid, RunTo (seq validateSD resetToStart) (initTape (encodeSD x cert)) tmid
      ∧ Tape.TapeEquiv tmid (initTape (encodeSD x cert)) :=
  ⟨_, frontend_run x cert, Tape.moveRight_moveLeft _⟩

-- ============================================================================
-- The total verifier: front-end + verifierRT2, and its iff on valid inputs
-- ============================================================================

/-- **The total (always-halting) verifier.** The validator front-end + the simulation
    verifier. On a malformed input the front-end halt-rejects fast (so the non-terminating
    `verifierRT2` never runs); on a valid `encodeSD` input the front-end is identity-up-to-
    `TapeEquiv`, so it accepts iff `verifierRT2` does. -/
def verifierFull {n : Nat} (ntm : EffNTM n) (D : Nat) :=
  seq (seq validateSD resetToStart) (verifierRT2 ntm D)

/-- **`verifierFull` accepts a valid encoding iff `verifierRT2` does.** The front-end is
    identity-up-to-`TapeEquiv` on valid inputs, so prepending it preserves acceptance. -/
theorem verifierFull_accepts_iff {n : Nat} (ntm : EffNTM n) (D : Nat) (x cert : BitString) :
    accepts (verifierFull ntm D) (encodeSD x cert)
      ↔ accepts (verifierRT2 ntm D) (encodeSD x cert) := by
  obtain ⟨tmid, hrun, hTE⟩ := frontend_run_tapeEquiv x cert
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨k', hk'⟩ := seq_accept_decompose (seq validateSD resetToStart) (verifierRT2 ntm D)
      (initTape (encodeSD x cert)) tmid hrun hK
    exact (accepts_TapeEquiv (verifierRT2 ntm D)
      (MachineState.running (verifierRT2 ntm D).start) hTE).1 ⟨k', hk'⟩
  · intro hacc
    obtain ⟨k', hk'⟩ := (accepts_TapeEquiv (verifierRT2 ntm D)
      (MachineState.running (verifierRT2 ntm D).start) hTE).2 hacc
    exact seq_accept_compose (seq validateSD resetToStart) (verifierRT2 ntm D)
      (initTape (encodeSD x cert)) tmid hrun hk'

/-- **Verifier characterisation with a TOTAL verifier (nonempty inputs).** Same as
    `verifier_iff_nonempty` but the witness verifier is `verifierFull` — which provably halts
    on *every* input (`validateSD_haltsIn`). So the characterisation now holds for an
    always-halting verifier; the only piece left for `inNP_verifier_sd` (nonempty inputs) is
    the polynomial *bound* on that halting (the `RunBounded` chain). -/
theorem verifier_iff_nonempty_full {L : Problems.Language} (h : inNP_eff L) :
    ∃ (m : Nat) (tm : TM m) (p : Polynomial),
      ∀ (b : Bit) (bs : BitString), L (b :: bs) ↔
        ∃ cert : BitString, cert.length ≤ Polynomial.eval p (b :: bs).length ∧
          accepts tm (encodeSD (b :: bs) cert) := by
  obtain ⟨n, ntm, hrec, hpt⟩ := h
  obtain ⟨ntm', hrec', hpt'⟩ := exists_ge2_states ntm hrec hpt
  obtain ⟨q, hq⟩ := forward_cert_short ntm' hpt'
  refine ⟨_, verifierFull ntm' (max ntm'.fanout 1), q, fun b bs => ?_⟩
  rw [← hrec' (b :: bs),
    verifierRT2_iff ntm' b bs (max ntm'.fanout 1) (by omega) (by omega) (by omega) q hq]
  constructor
  · rintro ⟨cert, hlen, hacc⟩
    exact ⟨cert, hlen, (verifierFull_accepts_iff ntm' (max ntm'.fanout 1) (b :: bs) cert).2 hacc⟩
  · rintro ⟨cert, hlen, hacc⟩
    exact ⟨cert, hlen, (verifierFull_accepts_iff ntm' (max ntm'.fanout 1) (b :: bs) cert).1 hacc⟩

-- ============================================================================
-- A `haltsIn` (not accept-only) composition for `seq` — the poly-time core tool.
-- `RunBounded`/`RunTo` are accept-only; poly-time needs HALTING (accept OR reject).
-- ============================================================================

/-- A non-halted config is running. -/
theorem running_of_not_halted {n : Nat} {c : Config n}
    (h : ¬ Config.IsHalted c) : ∃ q, c.state = MachineState.running q := by
  cases hs : c.state with
  | running q => exact ⟨q, rfl⟩
  | halted hh => exact absurd ⟨hh, hs⟩ h

/-- **First halt extraction.** If `M` is halted at step `B`, there is a least step `j ≤ B`
    at which it halts (running at every earlier step). -/
theorem exists_first_halt {n : Nat} (M : TM n) (c : Config n) :
    ∀ B, Config.IsHalted (steps M c B) →
      ∃ j, j ≤ B ∧ Config.IsHalted (steps M c j) ∧
        ∀ i, i < j → ¬ Config.IsHalted (steps M c i)
  | 0, h => ⟨0, Nat.le_refl 0, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | B + 1, h => by
      by_cases h0 : Config.IsHalted (steps M c 0)
      · exact ⟨0, Nat.zero_le _, h0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      · have hshift : ∀ k, steps M c (k + 1) = steps M (step M c) k := by
          intro k; rw [show k + 1 = 1 + k from by omega, steps_add]; rfl
        rw [hshift B] at h
        obtain ⟨j', hj'B, hj'halt, hj'run⟩ := exists_first_halt M (step M c) B h
        refine ⟨j' + 1, by omega, ?_, ?_⟩
        · rw [hshift j']; exact hj'halt
        · intro i hi
          cases i with
          | zero => exact h0
          | succ i' => rw [hshift i']; exact hj'run i' (by omega)

/-- `seq M₁ M₂` halt-rejects when `M₁` halt-rejects (running before). Mirror of
    `steps_seq_redirect_config` for the reject branch. -/
theorem steps_seq_reject_config {n m : Nat} (M₁ : TM n) (M₂ : TM m) (c : Config n) (j : Nat)
    (h_run : ∀ i ≤ j, ∃ q, (steps M₁ c i).state = MachineState.running q)
    (h_rej : (steps M₁ c (j + 1)).state = MachineState.halted HaltState.reject) :
    (steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ (j + 1)).state
      = MachineState.halted HaltState.reject := by
  have h_match_j := steps_seq_left_match M₁ M₂ c j h_run
  obtain ⟨q_j, hq_j⟩ := h_run j (Nat.le_refl j)
  have h_step_M₁ : step M₁ (steps M₁ c j) =
      { state := (M₁.transition q_j (steps M₁ c j).tape.read).nextState
        tape := applyMove ((steps M₁ c j).tape.write (M₁.transition q_j (steps M₁ c j).tape.read).write)
                  (M₁.transition q_j (steps M₁ c j).tape.read).move } := by
    unfold step; rw [hq_j]
  have h_rej_at : (M₁.transition q_j (steps M₁ c j).tape.read).nextState
      = MachineState.halted HaltState.reject := by
    have h : (step M₁ (steps M₁ c j)).state = MachineState.halted HaltState.reject := h_rej
    rw [h_step_M₁] at h; exact h
  show (step (seq M₁ M₂) (steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ j)).state = _
  rw [h_match_j, hq_j]
  show (step (seq M₁ M₂) ⟨MachineState.running (liftFinLeft m q_j), (steps M₁ c j).tape⟩).state = _
  rw [step_seq_left M₁ M₂ q_j (steps M₁ c j).tape]
  simp only [liftTransitionLeftRedirect, h_rej_at, liftStateLeft]

/-- **`haltsIn` composition for `seq`.** If `M₁` (from `t`) halts within `B₁`, and whenever
    `M₁` halt-ACCEPTS within `B₁` leaving `tmid` the machine `M₂` (from `tmid`) halts within
    `B₂`, then `seq M₁ M₂` (from `t`) halts within `B₁ + B₂`. Covers the reject branch
    (`M₁` rejects ⇒ `seq` rejects) that `RunBounded`/`seq_runBounded_compose` cannot. -/
theorem seq_haltsIn {n m : Nat} (M₁ : TM n) (M₂ : TM m) (t : Tape) (B₁ B₂ : Nat)
    (h1 : Config.IsHalted (steps M₁ ⟨MachineState.running M₁.start, t⟩ B₁))
    (h2 : ∀ tmid, ∀ j ≤ B₁, steps M₁ ⟨MachineState.running M₁.start, t⟩ j
            = ⟨MachineState.halted HaltState.accept, tmid⟩ →
          Config.IsHalted (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ B₂)) :
    Config.IsHalted (steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ (B₁ + B₂)) := by
  obtain ⟨j, hjB, hjhalt, hjrun⟩ :=
    exists_first_halt M₁ ⟨MachineState.running M₁.start, t⟩ B₁ h1
  have hc0_run : ¬ Config.IsHalted (steps M₁ ⟨MachineState.running M₁.start, t⟩ 0) := by
    rintro ⟨hh, hs⟩
    simp only [steps_zero] at hs
    exact MachineState.noConfusion hs
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0; exact absurd hjhalt hc0_run
    · exact ⟨j - 1, by omega⟩
  have hrun' : ∀ i ≤ j',
      ∃ q, (steps M₁ ⟨MachineState.running M₁.start, t⟩ i).state = MachineState.running q :=
    fun i hi => running_of_not_halted (hjrun i (by omega))
  obtain ⟨hs, hstate⟩ := hjhalt
  cases hs with
  | reject =>
      have hseqrej := steps_seq_reject_config M₁ M₂ ⟨MachineState.running M₁.start, t⟩ j' hrun' hstate
      exact isHalted_steps_mono (by omega) ⟨HaltState.reject, hseqrej⟩
  | accept =>
      have hM2 : Config.IsHalted (steps M₂
          ⟨MachineState.running M₂.start,
            (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j' + 1)).tape⟩ B₂) := by
        refine h2 _ (j' + 1) hjB ?_
        rw [show steps M₁ ⟨MachineState.running M₁.start, t⟩ (j' + 1)
              = ⟨(steps M₁ ⟨MachineState.running M₁.start, t⟩ (j' + 1)).state,
                  (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j' + 1)).tape⟩ from rfl, hstate]
      obtain ⟨hs2, hs2state⟩ := hM2
      refine isHalted_steps_mono (show (j' + 1) + B₂ ≤ B₁ + B₂ by omega) ⟨hs2, ?_⟩
      rw [steps_add,
        show (⟨MachineState.running (seq M₁ M₂).start, t⟩ : Config (n + m))
            = ⟨liftStateLeft m (⟨MachineState.running M₁.start, t⟩ : Config n).state,
                (⟨MachineState.running M₁.start, t⟩ : Config n).tape⟩ from rfl,
        steps_seq_redirect_config M₁ M₂ ⟨MachineState.running M₁.start, t⟩
          (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j' + 1)).tape j' hrun' hstate rfl,
        show (⟨MachineState.running (liftFinRight n M₂.start),
              (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j' + 1)).tape⟩ : Config (n + m))
            = ⟨liftStateRight n (MachineState.running M₂.start),
                (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j' + 1)).tape⟩ from rfl,
        steps_seq_right_match M₁ M₂
          ⟨MachineState.running M₂.start, (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j' + 1)).tape⟩ B₂,
        hs2state]
      rfl

-- ============================================================================
-- Front-end totality (the linear `B₁` half of poly-time)
-- ============================================================================

/-- `walkLeftToBlank` halts on EVERY tape within `left.length + 2` steps (it walks left
    until it reads a blank — either an interior blank or the boundary). The committed
    `walkLeftToBlank_acceptsAt` assumes a nonblank head/left; this drops that. -/
theorem walkLeftToBlank_haltsIn_any : ∀ (left : List Symbol) (head : Symbol) (right : List Symbol),
    Config.IsHalted (steps walkLeftToBlank
      ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩ (left.length + 2)) := by
  intro left
  induction left with
  | nil =>
      intro head right
      by_cases hb : head = Symbol.blank
      · refine isHalted_steps_mono (show 1 ≤ ([] : List Symbol).length + 2 by omega)
          ⟨HaltState.accept, ?_⟩
        show (step walkLeftToBlank ⟨MachineState.running ⟨0, by omega⟩, ⟨[], head, right⟩⟩).state = _
        rw [step_walkLeftToBlank_blank ⟨[], head, right⟩ hb]
      · refine isHalted_steps_mono (show 2 ≤ ([] : List Symbol).length + 2 by omega)
          ⟨HaltState.accept, ?_⟩
        rw [show (2 : Nat) = 1 + 1 from rfl, steps_add,
          show steps walkLeftToBlank ⟨MachineState.running ⟨0, by omega⟩, ⟨[], head, right⟩⟩ 1
            = step walkLeftToBlank ⟨MachineState.running ⟨0, by omega⟩, ⟨[], head, right⟩⟩ from rfl,
          step_walkLeftToBlank_nonblank ⟨[], head, right⟩ hb,
          show (⟨[], head, right⟩ : Tape).moveLeft = ⟨[], Symbol.blank, head :: right⟩ from rfl]
        show (step walkLeftToBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨[], Symbol.blank, head :: right⟩⟩).state = _
        rw [step_walkLeftToBlank_blank ⟨[], Symbol.blank, head :: right⟩ rfl]
  | cons l rest ih =>
      intro head right
      by_cases hb : head = Symbol.blank
      · refine isHalted_steps_mono (show 1 ≤ (l :: rest).length + 2 by simp) ⟨HaltState.accept, ?_⟩
        show (step walkLeftToBlank ⟨MachineState.running ⟨0, by omega⟩, ⟨l :: rest, head, right⟩⟩).state = _
        rw [step_walkLeftToBlank_blank ⟨l :: rest, head, right⟩ hb]
      · refine isHalted_steps_mono
          (show 1 + (rest.length + 2) ≤ (l :: rest).length + 2 by simp; omega) ?_
        rw [steps_add,
          show steps walkLeftToBlank ⟨MachineState.running ⟨0, by omega⟩, ⟨l :: rest, head, right⟩⟩ 1
            = step walkLeftToBlank ⟨MachineState.running ⟨0, by omega⟩, ⟨l :: rest, head, right⟩⟩ from rfl,
          step_walkLeftToBlank_nonblank ⟨l :: rest, head, right⟩ hb,
          show (⟨l :: rest, head, right⟩ : Tape).moveLeft = ⟨rest, l, head :: right⟩ from rfl]
        exact ih l (head :: right)

/-- `resetToStart` halts on EVERY tape within `t.left.length + 3` steps. -/
theorem resetToStart_haltsIn_any (t : Tape) :
    Config.IsHalted (steps resetToStart ⟨MachineState.running resetToStart.start, t⟩
      (t.left.length + 2 + 1)) := by
  refine seq_haltsIn walkLeftToBlank moveRightOnce t (t.left.length + 2) 1 ?_ ?_
  · exact walkLeftToBlank_haltsIn_any t.left t.head t.right
  · intro tmid j _ _
    refine ⟨HaltState.accept, ?_⟩
    show (step moveRightOnce ⟨MachineState.running ⟨0, by omega⟩, tmid⟩).state = _
    rw [step_moveRightOnce]

/-- One move grows the left list by at most one cell. -/
theorem applyMove_left_length_le : ∀ (t : Tape) (d : Direction),
    (applyMove t d).left.length ≤ t.left.length + 1
  | ⟨L, h, R⟩, Direction.stay => by simp only [applyMove]; omega
  | ⟨[], h, R⟩, Direction.left => by simp only [applyMove, Tape.moveLeft]; omega
  | ⟨s :: L, h, R⟩, Direction.left => by simp only [applyMove, Tape.moveLeft, List.length_cons]; omega
  | ⟨L, h, []⟩, Direction.right => by simp only [applyMove, Tape.moveRight, List.length_cons]; omega
  | ⟨L, h, r :: R⟩, Direction.right => by simp only [applyMove, Tape.moveRight, List.length_cons]; omega

/-- After `k` steps the left list has grown by at most `k` cells. -/
theorem tape_left_length_le {n : Nat} (M : TM n) (c : Config n) :
    ∀ k, (steps M c k).tape.left.length ≤ c.tape.left.length + k
  | 0 => by simp only [steps_zero]; omega
  | k + 1 => by
      rw [steps_succ]
      have hstep : (step M (steps M c k)).tape.left.length
          ≤ (steps M c k).tape.left.length + 1 := by
        unfold step
        cases hs : (steps M c k).state with
        | halted h => simp only [hs]; omega
        | running q => simp only [hs]; exact applyMove_left_length_le _ _
      have ih := tape_left_length_le M c k
      omega

/-- **Halting transports across `TapeEquiv`.** Started in the same state on equivalent tapes,
    the configurations at every step have equal `state`, so one is halted iff the other is. The
    halting analog of `accepts_TapeEquiv` — needed to carry `verifierRT2`'s halting bound from
    `initTape (encodeSD …)` onto the front-end's output tape (equivalent up to a boundary blank). -/
theorem isHalted_steps_TapeEquiv {n : Nat} (tm : TM n) (s : MachineState n) {t₁ t₂ : Tape}
    (h : Tape.TapeEquiv t₁ t₂) (k : Nat)
    (hh : Config.IsHalted (steps tm ⟨s, t₁⟩ k)) :
    Config.IsHalted (steps tm ⟨s, t₂⟩ k) := by
  obtain ⟨hres, hst⟩ := hh
  exact ⟨hres, by rw [← (steps_TapeEquiv tm s h k).1]; exact hst⟩

/-- **Front-end totality (the linear `B₁`).** `seq validateSD resetToStart` halts on EVERY
    input within `(|input|+2) + (|input|+5)` steps: `validateSD` halts within `|input|+2`
    (`validateSD_haltsIn`); when it accepts leaving `tmid`, the head has moved right ≤ `|input|+2`
    times so `tmid.left.length ≤ |input|+2`, and `resetToStart` halts within `tmid.left.length+3`. -/
theorem frontend_haltsIn (input : BitString) :
    Config.IsHalted (steps (seq validateSD resetToStart)
      ⟨MachineState.running (seq validateSD resetToStart).start, initTape input⟩
      ((input.length + 2) + (input.length + 2 + 3))) := by
  have hinitL : (initTape input).left = [] := by cases input <;> rfl
  refine seq_haltsIn validateSD resetToStart (initTape input)
    (input.length + 2) (input.length + 2 + 3) ?_ ?_
  · exact validateSD_haltsIn input
  · intro tmid j hj hacc
    have hb := tape_left_length_le validateSD
      ⟨MachineState.running validateSD.start, initTape input⟩ j
    rw [hacc] at hb
    simp only [hinitL, List.length_nil, Nat.zero_add] at hb
    exact isHalted_steps_mono (show tmid.left.length + 2 + 1 ≤ input.length + 2 + 3 by omega)
      (resetToStart_haltsIn_any tmid)

-- ============================================================================
-- B_pre, stage 1: `markedDecode` step-bound (accept-only, valid layout)
-- ============================================================================

/-- `psym.flatMap encCell` doubles the length (`encCell σ = [σ,σ]`). -/
theorem flatMap_encCell_length (psym : List Symbol) :
    (psym.flatMap encCell).length = 2 * psym.length := by
  induction psym with
  | nil => rfl
  | cons σ ps ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp only [encCell, List.length_cons, List.length_nil, List.length_cons]
      omega

/-- **`markedDecode` step-bound.** On the decode-shaped tape (`h0 :: R0 = psym.flatMap encCell
    ++ sepPair ++ CC`), `markedDecode` halt-accepts within `4·|psym| + 10` steps. Mirror of
    `markedDecode_run` with `RunBounded` leaves (`seq_runBounded_compose`). First stage of `B_pre`. -/
theorem markedDecode_runBounded (psym CC : List Symbol) (h0 : Symbol) (R0 : List Symbol)
    (hnm : ∀ c ∈ psym.flatMap encCell, c ≠ Symbol.mark)
    (hcells : h0 :: R0 = psym.flatMap encCell ++ sepPair ++ CC) :
    RunBounded markedDecode ⟨[], h0, R0⟩
      ⟨[], Symbol.mark, psym.flatMap encCell ++ (Symbol.blank :: Symbol.blank :: CC)⟩
      (4 * psym.length + 10) := by
  have h_h : Symbol.blank ≠ Symbol.mark := by decide
  have h_pre : ∀ s ∈ (psym.flatMap encCell).reverse, s ≠ Symbol.mark :=
    fun s hs => hnm s (List.mem_reverse.mp hs)
  have hrev : (psym.flatMap encCell).reverse.length = 2 * psym.length := by
    rw [List.length_reverse, flatMap_encCell_length]
  have rA := runBounded_of_step moveLeftOnce ⟨[], h0, R0⟩ ⟨[], Symbol.blank, h0 :: R0⟩ 1
    (step_moveLeftOnce _) (Nat.le_refl 1)
  have rB := runBounded_of_step (writeAndHalt Symbol.mark Direction.stay)
    ⟨[], Symbol.blank, h0 :: R0⟩ ⟨[], Symbol.mark, h0 :: R0⟩ 1 (step_writeAndHalt _ _ _) (Nat.le_refl 1)
  have rC := runBounded_of_step moveRightOnce ⟨[], Symbol.mark, h0 :: R0⟩ ⟨[Symbol.mark], h0, R0⟩ 1
    (step_moveRightOnce _) (Nat.le_refl 1)
  have rD := walkRightToSep_runBounded psym [Symbol.mark] CC h0 R0 hcells
  have rE := runBounded_of_step (writeAndHalt Symbol.blank Direction.stay)
    ⟨Symbol.zero :: (psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.one, CC⟩
    ⟨Symbol.zero :: (psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.blank, CC⟩ 1
    (step_writeAndHalt _ _ _) (Nat.le_refl 1)
  have rF := runBounded_of_step moveLeftOnce
    ⟨Symbol.zero :: (psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.blank, CC⟩
    ⟨(psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.zero, Symbol.blank :: CC⟩ 1
    (step_moveLeftOnce _) (Nat.le_refl 1)
  have rG := runBounded_of_step (writeAndHalt Symbol.blank Direction.stay)
    ⟨(psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.zero, Symbol.blank :: CC⟩
    ⟨(psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.blank, Symbol.blank :: CC⟩ 1
    (step_writeAndHalt _ _ _) (Nat.le_refl 1)
  have rH := walkLeftToMark_runBounded (psym.flatMap encCell).reverse (Symbol.blank :: CC)
    Symbol.blank [] h_h h_pre (Nat.le_refl ((psym.flatMap encCell).reverse.length + 2))
  rw [List.reverse_reverse] at rH
  refine runBounded_mono ?_
    (seq_runBounded_compose _ _ _ _ _ _ _ rA
      (seq_runBounded_compose _ _ _ _ _ _ _ rB
        (seq_runBounded_compose _ _ _ _ _ _ _ rC
          (seq_runBounded_compose _ _ _ _ _ _ _ rD
            (seq_runBounded_compose _ _ _ _ _ _ _ rE
              (seq_runBounded_compose _ _ _ _ _ _ _ rF
                (seq_runBounded_compose _ _ _ _ _ _ _ rG rH)))))))
  omega

-- ============================================================================
-- B_pre, stage 2: `certPad2` step-bound
-- ============================================================================

/-- **`certPad2` step-bound.** Appends `[zero,zero]` to the cert region within
    `2·|codes| + 2·|cert| + 14` steps. Mirror of `certPad2_run` with `RunBounded` leaves. -/
theorem certPad2_runBounded (codes cert : List Symbol)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark) :
    RunBounded certPad2 ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank ::
          (cert ++ [Symbol.zero, Symbol.zero])⟩
      (2 * codes.length + 2 * cert.length + 14) := by
  have rs1 := walkRightToBlank_interior_runBounded codes [] (Symbol.blank :: cert) Symbol.mark
    (by decide) hcodesb (Nat.le_refl (codes.length + 2))
  have rs2 := runBounded_of_step moveRightOnce ⟨codes.reverse ++ [Symbol.mark], Symbol.blank, Symbol.blank :: cert⟩
    ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, cert⟩ 1 (step_moveRightOnce _) (Nat.le_refl 1)
  have rs34 : RunBounded (seq moveRightOnce walkRightToBlank)
      ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, cert⟩
      ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, []⟩
      (cert.length + 3) := by
    cases cert with
    | nil =>
        refine runBounded_mono (show 1 + 1 ≤ ([] : List Symbol).length + 3 by omega) ?_
        refine seq_runBounded_compose _ _ _ _ _ _ _
          (runBounded_of_step moveRightOnce _
            ⟨Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, []⟩ 1
            (step_moveRightOnce _) (Nat.le_refl 1)) ?_
        exact runBounded_of_step walkRightToBlank _
          ⟨Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, []⟩ 1 rfl (Nat.le_refl 1)
    | cons c0 cs =>
        have hc0b : c0 ≠ Symbol.blank := hcertb c0 (by simp)
        have hcsb : ∀ s ∈ cs, s ≠ Symbol.blank := fun s hs => hcertb s (by simp [hs])
        refine runBounded_mono (show 1 + (cs.length + 2) ≤ (c0 :: cs).length + 3 by
          simp only [List.length_cons]; omega) ?_
        refine seq_runBounded_compose _ _ _ _ _ _ _
          (runBounded_of_step moveRightOnce _
            ⟨Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), c0, cs⟩ 1
            (step_moveRightOnce _) (Nat.le_refl 1)) ?_
        have hw := walkRightToBlank_runBounded (Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]))
          cs c0 hc0b hcsb (Nat.le_refl (cs.length + 2))
        rw [show cs.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]))
              = (c0 :: cs).reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark])
              from by simp] at hw
        exact hw
  have rs5 := runBounded_of_step (writeAndHalt Symbol.zero Direction.stay)
    ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank, []⟩
    ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.zero, []⟩ 1
    (step_writeAndHalt _ _ _) (Nat.le_refl 1)
  have rs6 := runBounded_of_step moveRightOnce
    ⟨cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.zero, []⟩
    ⟨Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark])), Symbol.blank, []⟩ 1
    (step_moveRightOnce _) (Nat.le_refl 1)
  have rs7 := runBounded_of_step (writeAndHalt Symbol.zero Direction.stay)
    ⟨Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark])), Symbol.blank, []⟩
    ⟨Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark])), Symbol.zero, []⟩ 1
    (step_writeAndHalt _ _ _) (Nat.le_refl 1)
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
  have rs8' := walkLeftToMark_runBounded
    (Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)) [] Symbol.zero []
    (by decide) hpre_m
    (Nat.le_refl ((Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)).length + 2))
  rw [show (Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)) ++ Symbol.mark :: []
        = Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: (codes.reverse ++ [Symbol.mark]))
        from by simp,
    show (Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)).reverse ++ Symbol.zero :: []
        = codes ++ Symbol.blank :: Symbol.blank :: (cert ++ [Symbol.zero, Symbol.zero])
        from by simp [List.reverse_append, List.append_assoc]] at rs8'
  have hlenpre : (Symbol.zero :: (cert.reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)).length
      = cert.length + codes.length + 3 := by
    simp only [List.length_cons, List.length_append, List.length_reverse]; omega
  refine runBounded_mono ?_
    (seq_runBounded_compose _ _ _ _ _ _ _ rs1
      (seq_runBounded_compose _ _ _ _ _ _ _ rs2
        (seq_runBounded_compose _ _ _ _ _ _ _ rs34
          (seq_runBounded_compose _ _ _ _ _ _ _ rs5
            (seq_runBounded_compose _ _ _ _ _ _ _ rs6
              (seq_runBounded_compose _ _ _ _ _ _ _ rs7 rs8'))))))
  rw [hlenpre]; omega

-- ============================================================================
-- B_pre, stage 3: `setupQ` step-bound — leaf bounds first
-- ============================================================================

/-- `idTMn` halts in one step. -/
theorem idTMn_runBounded (k : Nat) (t : Tape) : RunBounded (idTMn k) t t 1 := by
  refine runBounded_of_step (idTMn k) t t 1 ?_ (Nat.le_refl 1)
  show (⟨MachineState.halted HaltState.accept, applyMove (t.write t.read) Direction.stay⟩ : Config (k + 1))
      = ⟨MachineState.halted HaltState.accept, t⟩
  rw [show applyMove (t.write t.read) Direction.stay = t.write t.read from rfl, Tape.write_read]

/-- `walkLeftN k` halts within `k + 1` steps. -/
theorem walkLeftN_runBounded : ∀ (k : Nat) (R : List Symbol),
    RunBounded (walkLeftN k) ⟨[], Symbol.blank, R⟩
      ⟨[], Symbol.blank, List.replicate k Symbol.blank ++ R⟩ (k + 1)
  | 0, R => by
      show RunBounded (idTMn 0) ⟨[], Symbol.blank, R⟩ ⟨[], Symbol.blank, List.replicate 0 Symbol.blank ++ R⟩ 1
      simp only [List.replicate_zero, List.nil_append]
      exact idTMn_runBounded 0 _
  | k + 1, R => by
      have m1 := runBounded_of_step moveLeftOnce ⟨[], Symbol.blank, R⟩ ⟨[], Symbol.blank, Symbol.blank :: R⟩ 1
        (step_moveLeftOnce _) (Nat.le_refl 1)
      have h2 := walkLeftN_runBounded k (Symbol.blank :: R)
      rw [show List.replicate k Symbol.blank ++ (Symbol.blank :: R)
          = List.replicate (k + 1) Symbol.blank ++ R from by
        rw [List.replicate_succ']; simp [List.append_assoc]] at h2
      exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ m1 h2)

/-- `writeOnes k` halts within `k + 1` steps. -/
theorem writeOnes_runBounded : ∀ (k : Nat) (L xs : List Symbol), k ≤ xs.length →
    RunBounded (writeOnes k) (headAt L xs)
      (headAt (List.replicate k Symbol.one ++ L) (xs.drop k)) (k + 1)
  | 0, L, xs, _ => by
      show RunBounded (idTMn 0) (headAt L xs) (headAt (List.replicate 0 Symbol.one ++ L) (xs.drop 0)) 1
      simp only [List.replicate_zero, List.nil_append, List.drop_zero]
      exact idTMn_runBounded 0 _
  | k + 1, L, xs, hk => by
      obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x :: xs' := by
        cases xs with | nil => simp at hk | cons x xs' => exact ⟨x, xs', rfl⟩
      have hmr : applyMove ((headAt L (x :: xs')).write Symbol.one) Direction.right
          = headAt (Symbol.one :: L) xs' := by
        cases xs' with
        | nil => simp [headAt, applyMove, Tape.write, Tape.moveRight]
        | cons y ys => simp [headAt, applyMove, Tape.write, Tape.moveRight]
      have w1 := runBounded_of_step (writeAndHalt Symbol.one Direction.right) (headAt L (x :: xs'))
        (headAt (Symbol.one :: L) xs') 1 (by rw [← hmr]; exact step_writeAndHalt Symbol.one Direction.right _)
        (Nat.le_refl 1)
      have hih := writeOnes_runBounded k (Symbol.one :: L) xs' (by simp only [List.length_cons] at hk; omega)
      have he : headAt (List.replicate k Symbol.one ++ (Symbol.one :: L)) (xs'.drop k)
          = headAt (List.replicate (k + 1) Symbol.one ++ L) ((x :: xs').drop (k + 1)) := by
        simp only [List.drop_succ_cons]; rw [List.replicate_succ', List.append_assoc]; rfl
      rw [← he]
      exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ w1 hih)

/-- `writeZerosN k` halts within `k + 1` steps. -/
theorem writeZerosN_runBounded : ∀ (k : Nat) (L xs : List Symbol), k ≤ xs.length →
    RunBounded (writeZerosN k) (headAt L xs)
      (headAt (List.replicate k Symbol.zero ++ L) (xs.drop k)) (k + 1)
  | 0, L, xs, _ => by
      show RunBounded (idTMn 0) (headAt L xs) (headAt (List.replicate 0 Symbol.zero ++ L) (xs.drop 0)) 1
      simp only [List.replicate_zero, List.nil_append, List.drop_zero]
      exact idTMn_runBounded 0 _
  | k + 1, L, xs, hk => by
      obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x :: xs' := by
        cases xs with | nil => simp at hk | cons x xs' => exact ⟨x, xs', rfl⟩
      have hmr : applyMove ((headAt L (x :: xs')).write Symbol.zero) Direction.right
          = headAt (Symbol.zero :: L) xs' := by
        cases xs' with
        | nil => simp [headAt, applyMove, Tape.write, Tape.moveRight]
        | cons y ys => simp [headAt, applyMove, Tape.write, Tape.moveRight]
      have w1 := runBounded_of_step (writeAndHalt Symbol.zero Direction.right) (headAt L (x :: xs'))
        (headAt (Symbol.zero :: L) xs') 1 (by rw [← hmr]; exact step_writeAndHalt Symbol.zero Direction.right _)
        (Nat.le_refl 1)
      have hih := writeZerosN_runBounded k (Symbol.zero :: L) xs' (by simp only [List.length_cons] at hk; omega)
      have he : headAt (List.replicate k Symbol.zero ++ (Symbol.zero :: L)) (xs'.drop k)
          = headAt (List.replicate (k + 1) Symbol.zero ++ L) ((x :: xs').drop (k + 1)) := by
        simp only [List.drop_succ_cons]; rw [List.replicate_succ', List.append_assoc]; rfl
      rw [← he]
      exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ w1 hih)

/-- `writeQInit q` halts within `n + 2` steps. -/
theorem writeQInit_runBounded (q : Nat) (L rest : List Symbol) (hq : q ≤ n) :
    RunBounded (@writeQInit n q) (headAt L (List.replicate (n + 1) Symbol.blank ++ rest))
      (headAt (List.replicate (n - q) Symbol.zero ++ (List.replicate q Symbol.one ++ L))
        (Symbol.blank :: rest)) (n + 2) := by
  have h1 := writeOnes_runBounded q L (List.replicate (n + 1) Symbol.blank ++ rest)
    (by rw [List.length_append, List.length_replicate]; omega)
  rw [show (List.replicate (n + 1) Symbol.blank ++ rest).drop q
      = List.replicate (n + 1 - q) Symbol.blank ++ rest from by
    rw [List.drop_append_of_le_length (by rw [List.length_replicate]; omega), List.drop_replicate]] at h1
  have h2 := writeZerosN_runBounded (n - q) (List.replicate q Symbol.one ++ L)
    (List.replicate (n + 1 - q) Symbol.blank ++ rest)
    (by rw [List.length_append, List.length_replicate]; omega)
  rw [show (List.replicate (n + 1 - q) Symbol.blank ++ rest).drop (n - q) = Symbol.blank :: rest from by
      rw [List.drop_append_of_le_length (by rw [List.length_replicate]; omega), List.drop_replicate,
        show n + 1 - q - (n - q) = 1 from by omega]; rfl] at h2
  exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ h1 h2)

/-- `toQRegionStart` (implicit boundary) halts within `qr.length + 3` steps. -/
theorem toQRegionStart_runBounded' (qr R : List Symbol)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hne : qr ≠ []) :
    RunBounded toQRegionStart ⟨qr.reverse, Symbol.blank, R⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: R)) (qr.length + 3) := by
  obtain ⟨e0, es, hqrev⟩ := List.exists_cons_of_ne_nil
    (show qr.reverse ≠ [] by simp [hne])
  obtain ⟨c0, cs, hqrc⟩ := List.exists_cons_of_ne_nil hne
  have he0 : e0 ≠ Symbol.blank := hqr e0 (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_self ..)
  have hes : ∀ s ∈ es, s ≠ Symbol.blank :=
    fun s hs => hqr s (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_of_mem e0 hs)
  have hqr_eq : es.reverse ++ [e0] = qr := by
    rw [← List.reverse_cons, ← hqrev, List.reverse_reverse]
  have hlen : es.length + 1 = qr.length := by
    rw [← hqr_eq]; simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have s1 : RunBounded moveLeftOnce ⟨qr.reverse, Symbol.blank, R⟩ ⟨es, e0, Symbol.blank :: R⟩ 1 := by
    rw [hqrev]
    exact runBounded_of_step moveLeftOnce ⟨e0 :: es, Symbol.blank, R⟩ ⟨es, e0, Symbol.blank :: R⟩ 1
      (by rw [show (⟨es, e0, Symbol.blank :: R⟩ : Tape) = (⟨e0 :: es, Symbol.blank, R⟩ : Tape).moveLeft from by
        simp [Tape.moveLeft]]; exact step_moveLeftOnce _) (Nat.le_refl 1)
  have s2 : RunBounded walkLeftToBlank ⟨es, e0, Symbol.blank :: R⟩
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩ (es.length + 2) := by
    have h := walkLeftToBlank_runBounded es (Symbol.blank :: R) e0 he0 hes (Nat.le_refl (es.length + 2))
    rw [show es.reverse ++ [e0] ++ (Symbol.blank :: R) = qr ++ Symbol.blank :: R from by
      rw [hqr_eq]] at h
    exact h
  have s3 : RunBounded moveRightOnce ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: R)) 1 :=
    runBounded_of_step moveRightOnce ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: R)) 1
      (by rw [show headAt [Symbol.blank] (qr ++ Symbol.blank :: R)
          = (⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩ : Tape).moveRight from by
        rw [hqrc]; simp [Tape.moveRight, headAt]]; exact step_moveRightOnce _) (Nat.le_refl 1)
  refine runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ s1
    (seq_runBounded_compose _ _ _ _ _ _ _ s2 s3))

/-- **`setupQ` step-bound.** Writes the q-region + repositions the head within
    `|lc| + 3n + 8` steps. Mirror of `setupQ_run` with `RunBounded` leaves. B_pre stage 3. -/
theorem setupQ_runBounded (q : Fin n) (lc rc cert : List Symbol) (hd : Symbol)
    (hlc : ∀ s ∈ lc, s ≠ Symbol.blank) :
    RunBounded (setupQ q)
      ⟨lc.reverse, Symbol.mark, code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert⟩
      (cfgTape q lc hd rc 0 cert)
      (lc.length + 3 * n + 8) := by
  have hqlt : q.val < n := q.isLt
  have hlcrev : ∀ s ∈ lc.reverse, s ≠ Symbol.blank := fun s hs => hlc s (List.mem_reverse.1 hs)
  have s1 : RunBounded walkLeftToBlank
      ⟨lc.reverse, Symbol.mark, code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨[], Symbol.blank, lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert)⟩
      (lc.length + 2) := by
    have h := walkLeftToBlank_runBounded lc.reverse (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert)
      Symbol.mark (by decide) hlcrev (Nat.le_of_eq (by rw [List.length_reverse]))
    rw [show lc.reverse.reverse ++ [Symbol.mark] ++ (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert)
        = lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert) from by
      rw [List.reverse_reverse, List.append_assoc]; rfl] at h
    exact h
  have s2 := walkLeftN_runBounded n
    (lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert))
  have s3 := writeQInit_runBounded q.val []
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
  have hther_len : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).length = n := by
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  have s4 := toQRegionStart_runBounded'
    (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero)
    (lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert)) hther_nb hther_ne
  rw [show (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).reverse
      = List.replicate (n - q.val) Symbol.zero ++ List.replicate q.val Symbol.one from by
    rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]] at s4
  have hchain := seq_runBounded_compose _ _ _ _ _ _ _ s1
    (seq_runBounded_compose _ _ _ _ _ _ _ s2 (seq_runBounded_compose _ _ _ _ _ _ _ s3 s4))
  have hcfglist : (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero)
      ++ Symbol.blank :: (lc ++ Symbol.mark :: (code hd ++ rc ++ Symbol.blank :: Symbol.blank :: cert))
      = cfgList q lc hd rc 0 cert := by
    unfold cfgList; simp [List.append_assoc]
  rw [hcfglist] at hchain
  exact runBounded_mono (by rw [hther_len] at hchain ⊢ <;> omega) hchain

-- ============================================================================
-- B_pre stage 4 — the `runtimePad` loop family (RunBounded)
--
-- Single-step leaf helpers + `tallyBranchM_runBounded` (mirror of
-- `tallyBranchM_drive`) → `tallyBodyM` per-iteration bound → `tallyLoopM`/
-- `tallyCertM` via the generic `loop_with_exit_runBounded`.
-- ============================================================================

/-- `writeAndHalt` as a one-step `RunBounded`. -/
theorem writeAndHalt_runBounded (s : Symbol) (d : Direction) (t : Tape) :
    RunBounded (writeAndHalt s d) t (applyMove (t.write s) d) 1 :=
  runBounded_of_step (writeAndHalt s d) t _ 1 (step_writeAndHalt s d t) (Nat.le_refl 1)

/-- `moveRightOnce` as a one-step `RunBounded`. -/
theorem moveRightOnce_runBounded (t : Tape) :
    RunBounded moveRightOnce t t.moveRight 1 :=
  runBounded_of_step moveRightOnce t _ 1 (step_moveRightOnce t) (Nat.le_refl 1)

/-- `moveLeftOnce` as a one-step `RunBounded`. -/
theorem moveLeftOnce_runBounded (t : Tape) :
    RunBounded moveLeftOnce t t.moveLeft 1 :=
  runBounded_of_step moveLeftOnce t _ 1 (step_moveLeftOnce t) (Nat.le_refl 1)

/-- `walkRightToBlank` to the implicit list-end blank, step-bounded mirror of
    `walkRightToBlank_run_gen`. -/
theorem walkRightToBlank_run_gen_runBounded (left right : List Symbol) (head : Symbol)
    (h_head : head ≠ Symbol.blank) (h_right : ∀ s ∈ right, s ≠ Symbol.blank) {B : Nat}
    (hB : right.length + 2 ≤ B) :
    RunBounded walkRightToBlank ⟨left, head, right⟩
      ⟨right.reverse ++ [head] ++ left, Symbol.blank, []⟩ B :=
  runBounded_of_parts walkRightToBlank _ (right.length + 2) _ B
    (walkRightToBlank_acceptsAt right h_head h_right)
    (walkRightToBlank_tape_at right h_head h_right)
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToBlank_running_at i left right head h_head h_right (by omega)⟩)
    hB

/-- **`dispatch_zero_runBounded`** — step-bounded mirror of `dispatch_zero_run`
    (the dispatch costs one extra step). -/
theorem dispatch_zero_runBounded {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (t tout : Tape) (B : Nat) (hread : t.read = Symbol.zero) (hrun : RunBounded m_zero t tout B) :
    RunBounded (dispatch_by_bit m_zero m_one) t tout (B + 1) := by
  obtain ⟨N, hNB, hhalt, hrunning⟩ := hrun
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
  refine ⟨j + 2, by omega, ?_, ?_⟩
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

/-- **`dispatch_one_runBounded`** — step-bounded mirror of `dispatch_one_run`. -/
theorem dispatch_one_runBounded {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (t tout : Tape) (B : Nat) (hread : t.read = Symbol.one) (hrun : RunBounded m_one t tout B) :
    RunBounded (dispatch_by_bit m_zero m_one) t tout (B + 1) := by
  obtain ⟨N, hNB, hhalt, hrunning⟩ := hrun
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
  refine ⟨j + 2, by omega, ?_, ?_⟩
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

/-- **`tallyBranchM_runBounded`** — the step-bounded mirror of `tallyBranchM_drive`.
    The branch (mark cursor · walk right to bmark · write tally one · move bmark right ·
    walk left to cursor · restore `v` · final move) runs within `2·|ss| + 2·k + B6 + 15`
    steps, where `B6` bounds the caller-supplied final `moveLeftOnce`. -/
theorem tallyBranchM_runBounded (v : Symbol) (left' ss : List Symbol) (s0 : Symbol) (k : Nat)
    (tF : Tape) (B6 : Nat) (hs0m : s0 ≠ Symbol.mark) (hssm : ∀ s ∈ ss, s ≠ Symbol.mark)
    (h6 : RunBounded moveLeftOnce
        ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
        tF B6) :
    RunBounded (tallyBranchM v)
      ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
      tF (2 * ss.length + 2 * k + B6 + 15) := by
  have hpre_nm : ∀ s ∈ ss ++ Symbol.blank :: List.replicate k Symbol.one, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hssm s h
    · rcases List.mem_cons.1 h with h' | h'
      · rw [h']; decide
      · rw [List.eq_of_mem_replicate h']; decide
  -- h1: mark the cursor
  have h1 : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.mark Direction.stay
      ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
    rwa [show applyMove ((⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩ : Tape).write Symbol.mark) Direction.stay
        = ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
        from by simp [Tape.write, applyMove]] at h
  -- h2: move right off the cursor onto s0
  have h2 : RunBounded moveRightOnce
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
      ⟨Symbol.mark :: left', s0, ss ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩ 1 := by
    have h := moveRightOnce_runBounded
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
    rwa [show (⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩ : Tape).moveRight
        = ⟨Symbol.mark :: left', s0, ss ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
        from by simp [Tape.moveRight]] at h
  -- h3: walk right to the boundary mark
  have h3 : RunBounded walkRightToMark
      ⟨Symbol.mark :: left', s0, ss ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark])⟩
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left',
        Symbol.mark, []⟩ (ss.length + k + 3) := by
    have h := walkRightToMark_runBounded (Symbol.mark :: left') (ss ++ Symbol.blank :: List.replicate k Symbol.one)
      s0 [] hs0m hpre_nm (B := ss.length + k + 3)
      (by rw [List.length_append, List.length_cons, List.length_replicate]; omega)
    rwa [show (ss ++ Symbol.blank :: List.replicate k Symbol.one) ++ Symbol.mark :: []
          = ss ++ Symbol.blank :: (List.replicate k Symbol.one ++ [Symbol.mark]) from by simp] at h
  -- h4: write a tally one over the old bmark
  have h4 : RunBounded (writeAndHalt Symbol.one Direction.stay)
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.one Direction.stay
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩
    rwa [show applyMove ((⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩
        from by simp [Tape.write, applyMove]] at h
  -- h5: move right onto the implicit blank
  have h5 : RunBounded moveRightOnce
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩ 1 := by
    have h := moveRightOnce_runBounded
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩
    rwa [show (⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, []⟩ : Tape).moveRight
        = ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩
        from by simp [Tape.moveRight]] at h
  -- h6': write the new boundary mark
  have h6' : RunBounded (writeAndHalt Symbol.mark Direction.stay)
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.mark Direction.stay
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩
    rwa [show applyMove ((⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.blank, []⟩ : Tape).write Symbol.mark) Direction.stay
        = ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩
        from by simp [Tape.write, applyMove]] at h
  -- h7: step left back onto the just-written one
  have h7 : RunBounded moveLeftOnce
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, [Symbol.mark]⟩ 1 := by
    have h := moveLeftOnce_runBounded
      ⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩
    rwa [show (⟨Symbol.one :: (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.mark, []⟩ : Tape).moveLeft
        = ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, [Symbol.mark]⟩
        from by simp [Tape.moveLeft]] at h
  -- h8: walk left back to the cursor
  have h8 : RunBounded walkLeftToMark
      ⟨(ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left', Symbol.one, [Symbol.mark]⟩
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
      (ss.length + k + 4) := by
    have hpm : ∀ s ∈ (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ [s0], s ≠ Symbol.mark := by
      intro s hs; rcases List.mem_append.1 hs with h | h
      · exact hpre_nm s (List.mem_reverse.1 h)
      · rw [List.mem_singleton] at h; rw [h]; exact hs0m
    have h := walkLeftToMark_runBounded ((ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ [s0])
      [Symbol.mark] Symbol.one left' (by decide) hpm
      (B := ss.length + k + 4)
      (by rw [List.length_append, List.length_reverse, List.length_append, List.length_cons,
            List.length_replicate, List.length_singleton]; omega)
    rw [show ((ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ [s0]) ++ Symbol.mark :: left'
          = (ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ s0 :: Symbol.mark :: left' from by simp] at h
    rwa [show ((ss ++ Symbol.blank :: List.replicate k Symbol.one).reverse ++ [s0]).reverse ++ Symbol.one :: [Symbol.mark]
          = (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark]) from by
        rw [List.replicate_succ']
        simp [List.reverse_append, List.reverse_reverse, List.append_assoc]] at h
  -- h9: restore the cell to v
  have h9 : RunBounded (writeAndHalt v Direction.stay)
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
      ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ 1 := by
    have h := writeAndHalt_runBounded v Direction.stay
      ⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
    rwa [show applyMove ((⟨left', Symbol.mark, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ : Tape).write v) Direction.stay
        = ⟨left', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
        from by simp [Tape.write, applyMove]] at h
  have hchain := seq_runBounded_compose _ _ _ _ _ _ _ h1 (seq_runBounded_compose _ _ _ _ _ _ _ h2
    (seq_runBounded_compose _ _ _ _ _ _ _ h3 (seq_runBounded_compose _ _ _ _ _ _ _ h4
      (seq_runBounded_compose _ _ _ _ _ _ _ h5 (seq_runBounded_compose _ _ _ _ _ _ _ h6'
        (seq_runBounded_compose _ _ _ _ _ _ _ h7 (seq_runBounded_compose _ _ _ _ _ _ _ h8
          (seq_runBounded_compose _ _ _ _ _ _ _ h9 h6))))))))
  exact runBounded_mono (by omega) hchain

/-- Per-iteration body bound (continuing): one `tallyBodyM` iteration counts `cur`,
    restores it in place, and shifts the cursor left, within `2·|scanned| + 2·k + 15` steps. -/
theorem tallyBodyM_runBounded_step (left'' scanned : List Symbol) (cur nextCur : Symbol) (k : Nat)
    (hscanned : scanned ≠ []) (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hscm : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    RunBounded tallyBodyM (tallyInvM (nextCur :: left'') scanned cur k)
      (tallyInvM left'' (cur :: scanned) nextCur (k + 1))
      (2 * scanned.length + 2 * k + 15) := by
  obtain ⟨s0, ss, rfl⟩ := List.exists_cons_of_ne_nil hscanned
  have hs0m : s0 ≠ Symbol.mark := hscm s0 (List.mem_cons_self ..)
  have hssm : ∀ s ∈ ss, s ≠ Symbol.mark := fun s hs => hscm s (List.mem_cons_of_mem _ hs)
  have hml : ∀ (v : Symbol), RunBounded moveLeftOnce
      ⟨nextCur :: left'', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
      (tallyInvM left'' (v :: (s0 :: ss)) nextCur (k + 1)) 1 := by
    intro v
    have h := moveLeftOnce_runBounded
      ⟨nextCur :: left'', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
    rwa [show (⟨nextCur :: left'', v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ : Tape).moveLeft
        = tallyInvM left'' (v :: (s0 :: ss)) nextCur (k + 1) from by simp [tallyInvM, Tape.moveLeft]] at h
  rcases hcur_bit with h | h
  · subst h
    exact runBounded_mono (by simp only [List.length_cons]; omega)
      (dispatch_zero_runBounded (tallyBranchM Symbol.zero) (tallyBranchM Symbol.one) _ _ _ rfl
        (tallyBranchM_runBounded Symbol.zero (nextCur :: left'') ss s0 k _ 1 hs0m hssm (hml _)))
  · subst h
    exact runBounded_mono (by simp only [List.length_cons]; omega)
      (dispatch_one_runBounded (tallyBranchM Symbol.zero) (tallyBranchM Symbol.one) _ _ _ rfl
        (tallyBranchM_runBounded Symbol.one (nextCur :: left'') ss s0 k _ 1 hs0m hssm (hml _)))

/-- Per-iteration body bound (final iteration): the last `tallyBodyM` iteration counts
    `cur`, restoring it, and lands on the separator blank, within `2·|scanned| + 2·k + 15`. -/
theorem tallyBodyM_runBounded_last (rest scanned : List Symbol) (cur : Symbol) (k : Nat)
    (hscanned : scanned ≠ []) (hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one)
    (hscm : ∀ s ∈ scanned, s ≠ Symbol.mark) :
    RunBounded tallyBodyM (tallyInvM (Symbol.blank :: rest) scanned cur k)
      (tallyFinM rest (cur :: scanned) (k + 1))
      (2 * scanned.length + 2 * k + 15) := by
  obtain ⟨s0, ss, rfl⟩ := List.exists_cons_of_ne_nil hscanned
  have hs0m : s0 ≠ Symbol.mark := hscm s0 (List.mem_cons_self ..)
  have hssm : ∀ s ∈ ss, s ≠ Symbol.mark := fun s hs => hscm s (List.mem_cons_of_mem _ hs)
  have hml : ∀ (v : Symbol), RunBounded moveLeftOnce
      ⟨Symbol.blank :: rest, v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
      (tallyFinM rest (v :: (s0 :: ss)) (k + 1)) 1 := by
    intro v
    have h := moveLeftOnce_runBounded
      ⟨Symbol.blank :: rest, v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩
    rwa [show (⟨Symbol.blank :: rest, v, (s0 :: ss) ++ Symbol.blank :: (List.replicate (k + 1) Symbol.one ++ [Symbol.mark])⟩ : Tape).moveLeft
        = tallyFinM rest (v :: (s0 :: ss)) (k + 1) from by simp [tallyFinM, Tape.moveLeft]] at h
  rcases hcur_bit with h | h
  · subst h
    exact runBounded_mono (by simp only [List.length_cons]; omega)
      (dispatch_zero_runBounded (tallyBranchM Symbol.zero) (tallyBranchM Symbol.one) _ _ _ rfl
        (tallyBranchM_runBounded Symbol.zero (Symbol.blank :: rest) ss s0 k _ 1 hs0m hssm (hml _)))
  · subst h
    exact runBounded_mono (by simp only [List.length_cons]; omega)
      (dispatch_one_runBounded (tallyBranchM Symbol.zero) (tallyBranchM Symbol.one) _ _ _ rfl
        (tallyBranchM_runBounded Symbol.one (Symbol.blank :: rest) ss s0 k _ 1 hs0m hssm (hml _)))

/-- **`tallyLoopM_runBounded`** — the step-bounded mirror of `tallyLoopM_run`. Reuses the
    exact `tallyLoopM_run` construction (via `tallyBodyM_running_{step,last}`) and bounds each
    body iteration's halt time by the uniform `B_body` (its growth `≤ |u|` per side is absorbed
    into `B_body`). Total `≤ (|u|+1)·B_body + 1`. -/
theorem tallyLoopM_runBounded (rest : List Symbol) :
    ∀ (u scanned : List Symbol) (cur : Symbol) (k B_body : Nat),
      scanned ≠ [] → (cur = Symbol.zero ∨ cur = Symbol.one) →
      (∀ s ∈ u, s = Symbol.zero ∨ s = Symbol.one) → (∀ s ∈ scanned, s ≠ Symbol.mark) →
      2 * (scanned.length + u.length) + 2 * (k + u.length) + 15 ≤ B_body →
      RunBounded tallyLoopM (tallyInvM (u ++ Symbol.blank :: rest) scanned cur k)
        (tallyFinM rest ((cur :: u).reverse ++ scanned) (k + u.length + 1))
        ((u.length + 1) * B_body + 1) := by
  intro u
  induction u with
  | nil =>
      intro scanned cur k B_body hsne hcb _ hscm hB
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := tallyBodyM_running_last rest scanned cur k hsne hcb hscm
      have hNbnd : N' + 1 ≤ B_body := by
        have hle := run_count_le_runBounded tallyBodyM
          (tallyBodyM_runBounded_last rest scanned cur k hsne hcb hscm)
          (A := N' + 1) (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
        omega
      show RunBounded (loop_with_exit tallyBodyM Symbol.blank) _ _ _
      refine ⟨(N' + 1) + 1, by simp only [List.length_nil]; omega, ?_, ?_⟩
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
      intro scanned cur k B_body hsne hcb hub hscm hB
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
      have hNbnd : N' + 1 ≤ B_body := by
        have hle := run_count_le_runBounded tallyBodyM
          (tallyBodyM_runBounded_step (u' ++ Symbol.blank :: rest) scanned cur nc k hsne hcb hscm)
          (A := N' + 1) (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
        simp only [List.length_cons] at hB; omega
      have hBih : 2 * ((cur :: scanned).length + u'.length) + 2 * ((k + 1) + u'.length) + 15 ≤ B_body := by
        simp only [List.length_cons] at hB ⊢; omega
      obtain ⟨Mt, hMtB, hMhalt, hMrun⟩ := ih (cur :: scanned) nc (k + 1) B_body hsne' hncbit hu'bit hscm' hBih
      show RunBounded (loop_with_exit tallyBodyM Symbol.blank) _ _ _
      have h_iter : steps (loop_with_exit tallyBodyM Symbol.blank)
          ⟨MachineState.running tallyBodyM.start, tallyInvM (nc :: (u' ++ Symbol.blank :: rest)) scanned cur k⟩ (N' + 1)
          = ⟨MachineState.running tallyBodyM.start, tallyInvM (u' ++ Symbol.blank :: rest) (cur :: scanned) nc (k + 1)⟩ := by
        rw [loop_with_exit_runs_body_then_loops tallyBodyM Symbol.blank _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + Mt, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hMtB ⊢
        have : (u'.length + 1 + 1) * B_body = (u'.length + 1) * B_body + B_body := by rw [Nat.succ_mul]
        omega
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

/-- **Shared tail of `tallyCertM_runBounded`** (`s3`–`s9`): from the post-walk intermediate
    `⟨blob, blank, blank::cert⟩` (head on the 1st separator blank; `blob` = the codes/mark
    left-context, treated as opaque — the codes never re-enter), navigate past `cert`, write the
    `one`/`mark` seed and step back, then run `tallyLoopM`. Independent of `blob`, so it serves
    both the empty- and nonempty-codes prefixes. -/
theorem tallyCertM_tail_runBounded (blob cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunBounded
      (seq moveRightOnce (seq moveRightOnce (seq walkRightToBlank
        (seq moveRightOnce (seq (writeAndHalt Symbol.one Direction.stay) (seq moveRightOnce
          (seq (writeAndHalt Symbol.mark Direction.stay)
            (seq moveLeftOnce (seq moveLeftOnce (seq moveLeftOnce (seq moveLeftOnce tallyLoopM)))))))))))
      ⟨blob, Symbol.blank, Symbol.blank :: cert⟩
      ⟨Symbol.blank :: blob, Symbol.blank,
        cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark])⟩
      (cert.length + (cert.length + 1) * (4 * cert.length + 19) + 16) := by
  obtain ⟨d, ct, rfl⟩ : ∃ d ct, cert = d :: ct := by
    rcases cert with _ | ⟨d, ct⟩
    · simp at hcr
    · exact ⟨d, ct, rfl⟩
  have hdb : d ≠ Symbol.blank := hcertb d (List.mem_cons_self ..)
  have hctb : ∀ s ∈ ct, s ≠ Symbol.blank := fun s hs => hcertb s (List.mem_cons_of_mem _ hs)
  have hctd : ct.reverse ++ [d] = cur :: cur' :: w := by rw [← List.reverse_cons]; exact hcr
  have hcur'_bit : cur' = Symbol.zero ∨ cur' = Symbol.one :=
    hcertbit cur' (by rw [← List.mem_reverse, hcr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcur_bit : cur = Symbol.zero ∨ cur = Symbol.one :=
    hcertbit cur (by rw [← List.mem_reverse, hcr]; exact List.mem_cons_self ..)
  have hw_bit : ∀ s ∈ w, s = Symbol.zero ∨ s = Symbol.one :=
    fun s hs => hcertbit s (by rw [← List.mem_reverse, hcr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
  have hwlen : w.length + 2 = (d :: ct).length := by
    have : (d :: ct).length = (cur :: cur' :: w).length := by rw [← hcr, List.length_reverse]
    rw [this]; simp only [List.length_cons]
  -- one-step leaf helpers
  have mk : ∀ (cfg out : Tape), out = cfg.moveRight → RunBounded moveRightOnce cfg out 1 :=
    fun cfg out h => by subst h; exact moveRightOnce_runBounded cfg
  have ml : ∀ (cfg out : Tape), out = cfg.moveLeft → RunBounded moveLeftOnce cfg out 1 :=
    fun cfg out h => by subst h; exact moveLeftOnce_runBounded cfg
  have wr : ∀ (x : Symbol) (cfg out : Tape), out = applyMove (cfg.write x) Direction.stay →
      RunBounded (writeAndHalt x Direction.stay) cfg out 1 :=
    fun x cfg out h => by subst h; exact writeAndHalt_runBounded x Direction.stay cfg
  -- s3: step onto the 2nd separator blank
  have s3 : RunBounded moveRightOnce
      ⟨blob, Symbol.blank, Symbol.blank :: (d :: ct)⟩
      ⟨Symbol.blank :: blob, Symbol.blank, d :: ct⟩ 1 :=
    mk _ _ (by simp [Tape.moveRight])
  have s4 : RunBounded moveRightOnce
      ⟨Symbol.blank :: blob, Symbol.blank, d :: ct⟩
      ⟨Symbol.blank :: Symbol.blank :: blob, d, ct⟩ 1 :=
    mk _ _ (by simp [Tape.moveRight])
  have s5 : RunBounded walkRightToBlank
      ⟨Symbol.blank :: Symbol.blank :: blob, d, ct⟩
      ⟨cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.blank, []⟩ (ct.length + 2) := by
    have h := walkRightToBlank_run_gen_runBounded
      (Symbol.blank :: Symbol.blank :: blob) ct d hdb hctb (Nat.le_refl _)
    rw [show ct.reverse ++ [d] ++ (Symbol.blank :: Symbol.blank :: blob)
          = (ct.reverse ++ [d]) ++ (Symbol.blank :: Symbol.blank :: blob)
        from rfl, hctd] at h
    exact h
  have sm1 := mk ⟨cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.blank, []⟩
      ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.blank, []⟩ (by simp [Tape.moveRight])
  have sm2 := wr Symbol.one ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.blank, []⟩
      ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.one, []⟩ (by simp [Tape.write, applyMove])
  have sm3 := mk ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.one, []⟩
      ⟨Symbol.one :: Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.blank, []⟩ (by simp [Tape.moveRight])
  have sm4 := wr Symbol.mark ⟨Symbol.one :: Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.blank, []⟩
      ⟨Symbol.one :: Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.mark, []⟩ (by simp [Tape.write, applyMove])
  have sm5 := ml ⟨Symbol.one :: Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.mark, []⟩
      ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.one, [Symbol.mark]⟩ (by simp [Tape.moveLeft])
  have sm6 := ml ⟨Symbol.blank :: cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.one, [Symbol.mark]⟩
      ⟨cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.blank, [Symbol.one, Symbol.mark]⟩ (by simp [Tape.moveLeft])
  have sm7 := ml ⟨cur :: cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), Symbol.blank, [Symbol.one, Symbol.mark]⟩
      ⟨cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), cur, [Symbol.blank, Symbol.one, Symbol.mark]⟩ (by simp [Tape.moveLeft])
  have sm8 := ml ⟨cur' :: (w ++ Symbol.blank :: Symbol.blank :: blob), cur, [Symbol.blank, Symbol.one, Symbol.mark]⟩
      (tallyInvM (w ++ Symbol.blank :: Symbol.blank :: blob) [cur] cur' 1) (by simp [tallyInvM, Tape.moveLeft])
  have hscm_cur : ∀ s ∈ ([cur] : List Symbol), s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_singleton] at hs; subst hs
    rcases hcur_bit with h' | h' <;> rw [h'] <;> decide
  have s9 := tallyLoopM_runBounded (Symbol.blank :: blob) w [cur] cur' 1
    (4 * (d :: ct).length + 19) (by simp) hcur'_bit hw_bit hscm_cur
    (by simp only [List.length_singleton]; omega)
  have hfin1 : (cur' :: w).reverse ++ [cur] = d :: ct := by
    have : (cur :: cur' :: w).reverse = d :: ct := by rw [← hcr, List.reverse_reverse]
    rwa [List.reverse_cons] at this
  have hfin2 : 1 + w.length + 1 = (d :: ct).length := by
    have : (d :: ct).length = (cur :: cur' :: w).length := by rw [← hcr, List.length_reverse]
    rw [this]; simp [List.length_cons]; omega
  rw [hfin1, hfin2] at s9
  have hchain := seq_runBounded_compose _ _ _ _ _ _ _ s3 (seq_runBounded_compose _ _ _ _ _ _ _ s4
    (seq_runBounded_compose _ _ _ _ _ _ _ s5 (seq_runBounded_compose _ _ _ _ _ _ _ sm1
      (seq_runBounded_compose _ _ _ _ _ _ _ sm2 (seq_runBounded_compose _ _ _ _ _ _ _ sm3
        (seq_runBounded_compose _ _ _ _ _ _ _ sm4 (seq_runBounded_compose _ _ _ _ _ _ _ sm5
          (seq_runBounded_compose _ _ _ _ _ _ _ sm6 (seq_runBounded_compose _ _ _ _ _ _ _ sm7
            (seq_runBounded_compose _ _ _ _ _ _ _ sm8 s9))))))))))
  refine runBounded_mono ?_ hchain
  have hQ : (w.length + 1) * (4 * (d :: ct).length + 19)
      ≤ ((d :: ct).length + 1) * (4 * (d :: ct).length + 19) :=
    Nat.mul_le_mul (by simp only [List.length_cons] at hwlen ⊢; omega) (Nat.le_refl _)
  simp only [List.length_cons] at hwlen hQ ⊢
  omega

/-- **`tallyCertM_runBounded`** — step-bounded mirror of `tallyCertM_run`, **general in `codes`
    (incl. `codes = []`, the empty-input case).** The preamble (`moveRightOnce` + `walkRightToBlank`)
    reaches the common intermediate `⟨codes.reverse ++ [mark], blank, blank::cert⟩` whether `codes`
    is empty (head lands directly on the separator blank, the walk is a no-op) or not (the walk
    crosses the codes); `tallyCertM_tail_runBounded` finishes. Bound is a degree-2 polynomial. -/
theorem tallyCertM_runBounded (codes cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunBounded tallyCertM ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank,
        cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark])⟩
      (codes.length + cert.length + (cert.length + 1) * (4 * cert.length + 19) + 18) := by
  cases codes with
  | nil =>
      have htail := tallyCertM_tail_runBounded [Symbol.mark] cert cur cur' w hcr hcertb hcertbit
      have s1 : RunBounded moveRightOnce
          ⟨[], Symbol.mark, [] ++ Symbol.blank :: Symbol.blank :: cert⟩
          ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cert⟩ 1 := by
        have h := moveRightOnce_runBounded ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cert⟩
        rwa [show (⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cert⟩ : Tape).moveRight
            = ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cert⟩ from by simp [Tape.moveRight]] at h
      have s2 : RunBounded walkRightToBlank
          ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cert⟩
          ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cert⟩ 1 :=
        runBounded_of_step walkRightToBlank _ _ 1 rfl (Nat.le_refl 1)
      rw [show (Symbol.blank :: (([] : List Symbol).reverse ++ [Symbol.mark]) : List Symbol)
            = Symbol.blank :: [Symbol.mark] from by simp]
      refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ s1
        (seq_runBounded_compose _ _ _ _ _ _ _ s2 htail))
      simp only [List.length_nil]; omega
  | cons c0 cs =>
      have htail := tallyCertM_tail_runBounded (cs.reverse ++ c0 :: [Symbol.mark]) cert cur cur' w hcr hcertb hcertbit
      have hc0b : c0 ≠ Symbol.blank := hcodesb c0 (by simp)
      have hcsb : ∀ s ∈ cs, s ≠ Symbol.blank := fun s hs => hcodesb s (by simp [hs])
      have s1 : RunBounded moveRightOnce
          ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩
          ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: cert⟩ 1 := by
        have h := moveRightOnce_runBounded ⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩
        rwa [show (⟨[], Symbol.mark, (c0 :: cs) ++ Symbol.blank :: Symbol.blank :: cert⟩ : Tape).moveRight
            = ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: cert⟩ from by
          simp [Tape.moveRight, List.cons_append]] at h
      have s2 : RunBounded walkRightToBlank
          ⟨[Symbol.mark], c0, cs ++ Symbol.blank :: Symbol.blank :: cert⟩
          ⟨cs.reverse ++ c0 :: [Symbol.mark], Symbol.blank, Symbol.blank :: cert⟩ (cs.length + 2) :=
        walkRightToBlank_interior_runBounded cs [Symbol.mark] (Symbol.blank :: cert) c0 hc0b hcsb (Nat.le_refl _)
      rw [show (Symbol.blank :: ((c0 :: cs).reverse ++ [Symbol.mark]) : List Symbol)
            = Symbol.blank :: (cs.reverse ++ c0 :: [Symbol.mark]) from by simp]
      refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ s1
        (seq_runBounded_compose _ _ _ _ _ _ _ s2 htail))
      simp only [List.length_cons]; omega

-- ============================================================================
-- B_pre stage 4 (cont.) — the `padBothLoop` family (RunBounded)
--
-- bubbleTM ripple-insert → padInsertStep → padLTail → padBothBody → padBothLoop.
-- ============================================================================

/-- `padCodesL P` has length `2P` (each of the `P` blank cells encodes to a 2-cell `code`). -/
theorem padCodesL_length (P : Nat) : (padCodesL P).length = 2 * P := by
  unfold padCodesL
  induction P with
  | zero => rfl
  | succ P ih =>
      rw [List.replicate_succ, List.flatMap_cons, List.length_append, ih,
        show (code Symbol.blank).length = 2 from rfl]
      omega

/-- **`bubbleTM` ripple bound** — step-bounded mirror of `bubbleTM_run`. The ripple from
    carry-state `c` over `w` halts within `|w| + 2` steps. -/
theorem bubbleTM_runBounded_gen : ∀ (w : List Symbol) (c : Symbol) (L : List Symbol),
    c ≠ Symbol.mark → (∀ s ∈ w, s ≠ Symbol.mark) →
    ∃ N, N ≤ w.length + 2 ∧
      steps bubbleTM
        ⟨MachineState.running (symIdx c),
          ⟨L, (w ++ [Symbol.mark]).headD Symbol.blank, (w ++ [Symbol.mark]).tail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨w.reverse ++ c :: L, Symbol.mark, []⟩⟩
    ∧ ∀ i < N, ∃ q, (steps bubbleTM
        ⟨MachineState.running (symIdx c),
          ⟨L, (w ++ [Symbol.mark]).headD Symbol.blank, (w ++ [Symbol.mark]).tail⟩⟩ i).state
        = MachineState.running q
  | [], c, L, hc, _ => by
      simp only [List.nil_append, List.headD_cons, List.tail_cons]
      refine ⟨2, by simp, ?_, ?_⟩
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
      obtain ⟨N, hNb, hN, hpre⟩ := bubbleTM_runBounded_gen w' a (c :: L) ha hw'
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
      refine ⟨N + 1, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [show N + 1 = 1 + N from by omega, steps_add, hstep1, hN]
        show (⟨MachineState.halted HaltState.accept, ⟨w'.reverse ++ a :: c :: L, Symbol.mark, []⟩⟩ : Config 4) = _
        simp [List.reverse_cons, List.append_assoc]
      · intro i hi
        match i with
        | 0 => exact ⟨symIdx c, rfl⟩
        | j + 1 =>
            rw [show j + 1 = 1 + j from by omega, steps_add, hstep1]
            exact hpre j (by omega)

/-- `bubbleInsertSym` as a `RunBounded` (bound `|w| + 2`). -/
theorem bubbleInsertSym_runBounded (v : Symbol) (w L : List Symbol)
    (hv : v ≠ Symbol.mark) (hw : ∀ s ∈ w, s ≠ Symbol.mark) :
    RunBounded (bubbleInsertSym v)
      ⟨L, (w ++ [Symbol.mark]).headD Symbol.blank, (w ++ [Symbol.mark]).tail⟩
      ⟨w.reverse ++ v :: L, Symbol.mark, []⟩ (w.length + 2) := by
  obtain ⟨N, hNb, hN, hpre⟩ := bubbleTM_runBounded_gen w v L hv hw
  refine ⟨N, hNb, ?_, ?_⟩
  · rw [show (bubbleInsertSym v).start = symIdx v from rfl, steps_bubbleInsertSym]; exact hN
  · intro i hi
    rw [show (bubbleInsertSym v).start = symIdx v from rfl, steps_bubbleInsertSym]
    exact hpre i hi

/-- `returnToMark` as a `RunBounded` (bound `|X| + 2`). -/
theorem returnToMark_runBounded (X flagLeft : List Symbol)
    (hX : ∀ s ∈ X, s ≠ Symbol.mark) (hXne : X ≠ []) :
    RunBounded returnToMark ⟨X ++ Symbol.mark :: flagLeft, Symbol.mark, []⟩
      ⟨flagLeft, Symbol.mark, X.reverse ++ [Symbol.mark]⟩ (X.length + 2) := by
  obtain ⟨s0, srest, rfl⟩ := List.exists_cons_of_ne_nil hXne
  have hs0 : s0 ≠ Symbol.mark := hX s0 (by simp)
  have hsrest : ∀ s ∈ srest, s ≠ Symbol.mark := fun s hs => hX s (by simp [hs])
  have m1 : RunBounded moveLeftOnce ⟨(s0 :: srest) ++ Symbol.mark :: flagLeft, Symbol.mark, []⟩
      ⟨srest ++ Symbol.mark :: flagLeft, s0, [Symbol.mark]⟩ 1 := by
    have h := moveLeftOnce_runBounded ⟨(s0 :: srest) ++ Symbol.mark :: flagLeft, Symbol.mark, []⟩
    rwa [show (⟨(s0 :: srest) ++ Symbol.mark :: flagLeft, Symbol.mark, []⟩ : Tape).moveLeft
        = ⟨srest ++ Symbol.mark :: flagLeft, s0, [Symbol.mark]⟩ from by simp [Tape.moveLeft]] at h
  have w := walkLeftToMark_runBounded srest [Symbol.mark] s0 flagLeft hs0 hsrest (B := srest.length + 2) (Nat.le_refl _)
  rw [show srest.reverse ++ s0 :: [Symbol.mark] = (s0 :: srest).reverse ++ [Symbol.mark] from by
    simp [List.reverse_cons]] at w
  exact runBounded_mono (by simp only [List.length_cons]; omega)
    (seq_runBounded_compose _ _ _ _ _ _ _ m1 w)

/-- `padInsertStep` as a `RunBounded` (bound `2|pre| + 2|rest| + 11`). -/
theorem padInsertStep_runBounded (v : Symbol) (flagLeft pre rest : List Symbol)
    (hv : v ≠ Symbol.mark)
    (hpreb : ∀ s ∈ pre, s ≠ Symbol.blank) (hprem : ∀ s ∈ pre, s ≠ Symbol.mark)
    (hrestm : ∀ s ∈ rest, s ≠ Symbol.mark) :
    RunBounded (padInsertStep v)
      ⟨flagLeft, Symbol.mark, pre ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩
      ⟨flagLeft, Symbol.mark, pre ++ v :: Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩
      (2 * pre.length + 2 * rest.length + 11) := by
  have s1 : RunBounded walkRightToBlank
      ⟨flagLeft, Symbol.mark, pre ++ Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark])⟩
      ⟨pre.reverse ++ Symbol.mark :: flagLeft, Symbol.blank, Symbol.blank :: (rest ++ [Symbol.mark])⟩
      (pre.length + 2) :=
    walkRightToBlank_interior_runBounded pre flagLeft (Symbol.blank :: (rest ++ [Symbol.mark])) Symbol.mark
      (by decide) hpreb (Nat.le_refl _)
  have hw : ∀ s ∈ Symbol.blank :: Symbol.blank :: rest, s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | h1
    · decide
    · rcases List.mem_cons.1 h1 with rfl | h2
      · decide
      · exact hrestm s h2
  have s2 := bubbleInsertSym_runBounded v (Symbol.blank :: Symbol.blank :: rest)
    (pre.reverse ++ Symbol.mark :: flagLeft) hv hw
  rw [show (Symbol.blank :: Symbol.blank :: rest ++ [Symbol.mark]).headD Symbol.blank = Symbol.blank from rfl,
      show (Symbol.blank :: Symbol.blank :: rest ++ [Symbol.mark]).tail = Symbol.blank :: (rest ++ [Symbol.mark]) from rfl] at s2
  have hXm : ∀ s ∈ (Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse, s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact hw s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with rfl | h2
      · exact hv
      · exact hprem s (List.mem_reverse.1 h2)
  have hXne : (Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse ≠ [] := by
    simp [List.reverse_cons]
  have s3 := returnToMark_runBounded ((Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse)
    flagLeft hXm hXne
  rw [show (Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: (pre.reverse ++ Symbol.mark :: flagLeft)
        = ((Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse) ++ Symbol.mark :: flagLeft
      from by simp [List.append_assoc]] at s2
  rw [show ((Symbol.blank :: Symbol.blank :: rest).reverse ++ v :: pre.reverse).reverse ++ [Symbol.mark]
        = pre ++ v :: Symbol.blank :: Symbol.blank :: (rest ++ [Symbol.mark]) from by
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]] at s3
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ s1 (seq_runBounded_compose _ _ _ _ _ _ _ s2 s3))
  simp only [List.length_append, List.length_reverse, List.length_cons]
  omega

/-- `padLeftStep` (boundary variant) as a `RunBounded` (4 single steps). -/
theorem padLeftStepB_runBounded (h : Symbol) (R : List Symbol) :
    RunBounded padLeftStep ⟨[Symbol.blank], h, R⟩ ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ 4 := by
  have sa : RunBounded moveLeftOnce ⟨[Symbol.blank], h, R⟩ ⟨[], Symbol.blank, h :: R⟩ 1 := by
    have hh := moveLeftOnce_runBounded ⟨[Symbol.blank], h, R⟩
    rwa [show (⟨[Symbol.blank], h, R⟩ : Tape).moveLeft = ⟨[], Symbol.blank, h :: R⟩
      from by simp [Tape.moveLeft]] at hh
  have sb : RunBounded (writeAndHalt Symbol.one Direction.stay) ⟨[], Symbol.blank, h :: R⟩
      ⟨[], Symbol.one, h :: R⟩ 1 := by
    have hh := writeAndHalt_runBounded Symbol.one Direction.stay ⟨[], Symbol.blank, h :: R⟩
    rwa [show applyMove ((⟨[], Symbol.blank, h :: R⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨[], Symbol.one, h :: R⟩ from by simp [Tape.write, applyMove]] at hh
  have sc : RunBounded moveLeftOnce ⟨[], Symbol.one, h :: R⟩ ⟨[], Symbol.blank, Symbol.one :: h :: R⟩ 1 := by
    have hh := moveLeftOnce_runBounded ⟨[], Symbol.one, h :: R⟩
    rwa [show (⟨[], Symbol.one, h :: R⟩ : Tape).moveLeft = ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
      from by simp [Tape.moveLeft]] at hh
  have sd : RunBounded (writeAndHalt Symbol.zero Direction.stay) ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
      ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ 1 := by
    have hh := writeAndHalt_runBounded Symbol.zero Direction.stay ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
    rwa [show applyMove ((⟨[], Symbol.blank, Symbol.one :: h :: R⟩ : Tape).write Symbol.zero) Direction.stay
        = ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ from by simp [Tape.write, applyMove]] at hh
  exact runBounded_mono (by omega)
    (seq_runBounded_compose _ _ _ _ _ _ _ sa (seq_runBounded_compose _ _ _ _ _ _ _ sb
      (seq_runBounded_compose _ _ _ _ _ _ _ sc sd)))

/-- **`padLTail_runBounded`** — step-bounded mirror of `padLTail_drive` (the LEFT-pad tail:
    navigate to the far-left boundary, prepend a `[zero,one]` pad pair, navigate back across
    the new pad cells, flag, `D`, separator, and cert to the gap). Bound
    `4k' + |D| + |ctl| + B8 + 21`, where `B8` bounds the caller-supplied final walk `h8`. -/
theorem padLTail_runBounded (D : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (k' g t : Nat) (tF : Tape) (B8 : Nat)
    (hDb : ∀ s ∈ D, s ≠ Symbol.blank) (hDm : ∀ s ∈ D, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunBounded walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF B8) :
    RunBounded padLTail
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      tF (4 * k' + D.length + ctl.length + B8 + 21) := by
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
  have hprestlen : prest.length = 2 * k' + 1 := by
    have := congrArg List.length hprev
    rw [List.length_reverse, padCodesL_length] at this
    simp only [List.length_cons] at this; omega
  -- b3a: move left onto the leftmost pad cell.
  have hb3a : RunBounded moveLeftOnce
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨prest, p0, Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ 1 := by
    have h := moveLeftOnce_runBounded ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
    rwa [show (⟨(padCodesL (k' + 1)).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ : Tape).moveLeft
          = ⟨prest, p0, Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
          from by rw [Tape.moveLeft, hprev]] at h
  -- b3b: walk left over the rest of the pad cells to the far-left boundary.
  have hb3b : RunBounded walkLeftToBlank
      ⟨prest, p0, Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      (prest.length + 2) := by
    have h := walkLeftToBlank_runBounded prest
      (Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])))
      p0 hp0b hprestb (Nat.le_refl _)
    rwa [show prest.reverse ++ [p0] ++ (Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])))
          = padCodesL (k' + 1) ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          from by rw [show prest.reverse ++ [p0] = (p0 :: prest).reverse from by simp,
            ← hprev, List.reverse_reverse]] at h
  -- b3c: move right onto the leftmost pad cell, leaving one boundary blank.
  have hb3c : RunBounded moveRightOnce
      ⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨[Symbol.blank], Symbol.zero, (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ 1 := by
    have h := moveRightOnce_runBounded ⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
    rwa [show (⟨[], Symbol.blank, padCodesL (k' + 1) ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ : Tape).moveRight
          = ⟨[Symbol.blank], Symbol.zero, (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
          from by rw [hpc_eq]; simp only [Tape.moveRight, List.cons_append]] at h
  -- b4: prepend a new `[zero,one]` pad pair (boundary variant).
  have hb4 : RunBounded padLeftStep
      ⟨[Symbol.blank], Symbol.zero, (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨[], Symbol.zero, Symbol.one :: Symbol.zero :: (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ 4 :=
    padLeftStepB_runBounded Symbol.zero ((Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])))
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
  -- b5: walk right over the pad cells back to the flag `mark`.
  have hb5 : RunBounded walkRightToMark
      ⟨[], Symbol.zero, Symbol.one :: Symbol.zero :: (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨(padCodesL (k' + 2)).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      (2 * k' + 5) := by
    have h := walkRightToMark_runBounded [] (Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k') Symbol.zero
      (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      (by decide) hb5pre_m (B := 2 * k' + 5)
      (by simp only [List.length_cons, padCodesL_length]; omega)
    rw [show Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k' ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = Symbol.one :: Symbol.zero :: (Symbol.one :: padCodesL k') ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          from rfl] at h
    rwa [show (Symbol.one :: Symbol.zero :: Symbol.one :: padCodesL k').reverse ++ Symbol.zero :: []
          = (padCodesL (k' + 2)).reverse from by rw [hpc2_eq]; simp] at h
  -- b6: walk right over the flag and `D` to the first separator blank.
  have hb6 : RunBounded walkRightToBlank
      ⟨(padCodesL (k' + 2)).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      (D.length + 2) := by
    have h := walkRightToBlank_interior_runBounded D ((padCodesL (k' + 2)).reverse)
      (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      Symbol.mark (by decide) hDb (Nat.le_refl _)
    rwa [show D ++ Symbol.blank :: (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = D ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from rfl] at h
  -- b7: skip the 2nd separator blank → cert[0] = ce.
  have hb7 : RunBounded walkRightToNonblank
      ⟨D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ 3 := by
    have h := walkRightToNonblank_runBounded (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)
      (ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) 1 ce hceb (Nat.le_refl _)
    rwa [show List.replicate 1 Symbol.blank ++ [ce] ++ (ctl ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from by simp [List.append_assoc]] at h
  -- b8: walk right over `cert` to the leftmost gap blank.
  have hb8 : RunBounded walkRightToBlank
      ⟨List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse),
        Symbol.blank,
        List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩
      (ctl.length + 2) := by
    have h := walkRightToBlank_interior_runBounded ctl
      (List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
      (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) ce hceb hctlb (Nat.le_refl _)
    rwa [show ctl ++ Symbol.blank :: (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]
          from by rw [List.replicate_succ]; simp [List.append_assoc],
        show ctl.reverse ++ ce :: (List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
          = (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (D.reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)
          from by simp [List.reverse_cons, List.append_assoc]] at h
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ hb3a (seq_runBounded_compose _ _ _ _ _ _ _ hb3b
    (seq_runBounded_compose _ _ _ _ _ _ _ hb3c (seq_runBounded_compose _ _ _ _ _ _ _ hb4
      (seq_runBounded_compose _ _ _ _ _ _ _ hb5 (seq_runBounded_compose _ _ _ _ _ _ _ hb6
        (seq_runBounded_compose _ _ _ _ _ _ _ hb7 (seq_runBounded_compose _ _ _ _ _ _ _ hb8 h8))))))))
  omega

/-- **`padBothBody_runBounded`** — step-bounded mirror of `padBothBody_drive` (generic in the
    final walk `h8`). Bound `16k' + 6|codes| + 6|ctl| + 5g + 4t + B8 + 75`. -/
theorem padBothBody_runBounded (codes : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (k' g t : Nat) (tF : Tape) (B8 : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunBounded walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF B8) :
    RunBounded padBothBody (padBothInv codes (ce :: ctl) (k' + 1) g t) tF
      (16 * k' + 6 * codes.length + 6 * ctl.length + 5 * g + 4 * t + B8 + 75) := by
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
  have hcertm : ∀ s ∈ (ce :: ctl), s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hcem
    · exact hctlm s h
  have hbackapp : padCodesL (k' + 1) ++ [Symbol.zero, Symbol.one] = padCodesL (k' + 2) := by
    rw [padCodesL_comm]; exact (padCodesL_succ (k' + 1)).symm
  -- b1: consume the head tally `one`.
  have hb1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      (padBothInv codes (ce :: ctl) (k' + 1) g t)
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          ((codes ++ padCodesL (k' + 1)).reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.blank Direction.stay (padBothInv codes (ce :: ctl) (k' + 1) g t)
    rwa [show applyMove ((padBothInv codes (ce :: ctl) (k' + 1) g t).write Symbol.blank) Direction.stay
        = (⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              ((codes ++ padCodesL (k' + 1)).reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse),
            Symbol.blank, List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
        from by simp [padBothInv, Tape.write, applyMove]] at h
  -- b2: walk left to the flag `mark`.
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
  have hb2 : RunBounded walkLeftToMark
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          ((codes ++ padCodesL (k' + 1)).reverse ++ Symbol.mark :: (padCodesL (k' + 1)).reverse),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(padCodesL (k' + 1)).reverse, Symbol.mark,
        (codes ++ padCodesL (k' + 1)) ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ((List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes ++ padCodesL (k' + 1)).reverse).length + 2) := by
    have h := walkLeftToMark_runBounded
      (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (codes ++ padCodesL (k' + 1)).reverse)
      (List.replicate t Symbol.one ++ [Symbol.mark]) Symbol.blank ((padCodesL (k' + 1)).reverse)
      (by decide) hpre_mark_free (Nat.le_refl _)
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
            simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.reverse_reverse]
            rw [List.replicate_succ']
            simp [List.append_assoc]] at h
  -- Ri0, Ri1: insert the two right pad cells.
  have hRi0 := padInsertStep_runBounded Symbol.zero ((padCodesL (k' + 1)).reverse) (codes ++ padCodesL (k' + 1))
    ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one)
    (by decide) hE1b hE1m
    (by
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hcertm s h
        · rw [List.eq_of_mem_replicate h]; decide
      · rw [List.eq_of_mem_replicate h]; decide)
  have hRi1 := padInsertStep_runBounded Symbol.one ((padCodesL (k' + 1)).reverse)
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
  have htail := padLTail_runBounded (codes ++ padCodesL (k' + 2)) ce ctl k' g t tF B8 hE2b hE2m
    hceb hcem hctlb hctlm h8
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ hb1 (seq_runBounded_compose _ _ _ _ _ _ _ hb2
    (seq_runBounded_compose _ _ _ _ _ _ _ hRi0 (seq_runBounded_compose _ _ _ _ _ _ _ hRi1 htail))))
  simp only [List.length_append, List.length_reverse, List.length_replicate, List.length_cons,
    List.length_nil, padCodesL_length]
  omega

/-- Per-iteration `padBothBody` bound (continuing). -/
theorem padBothBody_runBounded_step (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunBounded padBothBody (padBothInv codes (ce :: ctl) (k' + 1) g (t + 1))
      (padBothInv codes (ce :: ctl) (k' + 2) (g + 1) t)
      (16 * k' + 6 * codes.length + 6 * ctl.length + 6 * g + 4 * t + 81) := by
  have h8 := walkRightToNonblank_runBounded
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
    (List.replicate t Symbol.one ++ [Symbol.mark]) g Symbol.one (by decide) (Nat.le_refl _)
  rw [show List.replicate g Symbol.blank ++ [Symbol.one] ++ (List.replicate t Symbol.one ++ [Symbol.mark])
        = List.replicate g Symbol.blank ++ List.replicate (t + 1) Symbol.one ++ [Symbol.mark]
        from by rw [List.replicate_succ]; simp [List.append_assoc]] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)), Symbol.one,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
      = padBothInv codes (ce :: ctl) (k' + 2) (g + 1) t := by
    simp [padBothInv, List.append_assoc]
  rw [hout] at h8
  exact runBounded_mono (by omega)
    (padBothBody_runBounded codes ce ctl k' g (t + 1) _ (g + 2) hcodesb hcodesm hceb hcem hctlb hctlm h8)

/-- Per-iteration `padBothBody` bound (final/exit). -/
theorem padBothBody_runBounded_last (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (k' g : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunBounded padBothBody (padBothInv codes (ce :: ctl) (k' + 1) g 0)
      (padBothFin codes (ce :: ctl) (k' + 2) (g + 1))
      (16 * k' + 6 * codes.length + 6 * ctl.length + 6 * g + 77) := by
  have h8 := walkRightToNonblank_runBounded
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse))
    [] g Symbol.mark (by decide) (Nat.le_refl _)
  rw [show List.replicate g Symbol.blank ++ [Symbol.mark] ++ ([] : List Symbol)
        = List.replicate g Symbol.blank ++ List.replicate 0 Symbol.one ++ [Symbol.mark]
        from by simp] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: ((codes ++ padCodesL (k' + 2)).reverse ++ Symbol.mark :: (padCodesL (k' + 2)).reverse)), Symbol.mark, []⟩ : Tape)
      = padBothFin codes (ce :: ctl) (k' + 2) (g + 1) := by
    simp [padBothFin, List.append_assoc]
  rw [hout] at h8
  exact runBounded_mono (by omega)
    (padBothBody_runBounded codes ce ctl k' g 0 _ (g + 2) hcodesb hcodesm hceb hcem hctlb hctlm h8)

/-- **`padBothLoop_runBounded`** — step-bounded mirror of `padBothLoop_run`. Reuses the
    `padBothLoop_run` construction; each body iteration's halt time is bounded by the uniform
    `B_body` via `run_count_le_runBounded`. The uniform bound `16k'+6|codes|+6|ctl|+6g+22t+81`
    is preserved under the recursion (`k'+1,g+1,t-1`: `16+6-22 = 0`). Total `(t+1)·B_body+1`. -/
theorem padBothLoop_runBounded (codes : List Symbol)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark) :
    ∀ (t : Nat) (ce : Symbol) (ctl : List Symbol) (k' g B_body : Nat),
      ce ≠ Symbol.blank → ce ≠ Symbol.mark →
      (∀ s ∈ ctl, s ≠ Symbol.blank) → (∀ s ∈ ctl, s ≠ Symbol.mark) →
      16 * k' + 6 * codes.length + 6 * ctl.length + 6 * g + 22 * t + 81 ≤ B_body →
      RunBounded padBothLoop (padBothInv codes (ce :: ctl) (k' + 1) g t)
        (padBothFin codes (ce :: ctl) (k' + t + 2) (g + t + 1))
        ((t + 1) * B_body + 1) := by
  intro t
  induction t with
  | zero =>
      intro ce ctl k' g B_body hceb hcem hctlb hctlm hB
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padBothBody_running_last codes ce ctl k' g hcodesb hcodesm hceb hcem hctlb hctlm
      have hNbnd : N' + 1 ≤ B_body := by
        have hle := run_count_le_runBounded padBothBody
          (padBothBody_runBounded_last codes ce ctl k' g hcodesb hcodesm hceb hcem hctlb hctlm)
          (A := N' + 1) (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
        omega
      have hfin : padBothFin codes (ce :: ctl) (k' + 2) (g + 1)
          = padBothFin codes (ce :: ctl) (k' + 0 + 2) (g + 0 + 1) := by
        rw [show k' + 0 = k' from rfl, show g + 0 = g from rfl]
      rw [hfin] at hcfg
      show RunBounded (loop_with_exit padBothBody Symbol.mark) _ _ _
      refine ⟨(N' + 1) + 1, by simp only [Nat.zero_add]; omega, ?_, ?_⟩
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
      intro ce ctl k' g B_body hceb hcem hctlb hctlm hB
      obtain ⟨N', hcfg, hrun, hnoexit⟩ := padBothBody_running_step codes ce ctl k' g t hcodesb hcodesm hceb hcem hctlb hctlm
      have hNbnd : N' + 1 ≤ B_body := by
        have hle := run_count_le_runBounded padBothBody
          (padBothBody_runBounded_step codes ce ctl k' g t hcodesb hcodesm hceb hcem hctlb hctlm)
          (A := N' + 1) (congrArg Config.state hcfg) (fun i hi => hrun i (by omega))
        omega
      have hBih : 16 * (k' + 1) + 6 * codes.length + 6 * ctl.length + 6 * (g + 1) + 22 * t + 81 ≤ B_body := by
        omega
      obtain ⟨M, hMb, hMhalt, hMrun⟩ := ih ce ctl (k' + 1) (g + 1) B_body hceb hcem hctlb hctlm hBih
      have hkeq : (k' + 1) + t + 2 = k' + (t + 1) + 2 := by omega
      have hgeq : (g + 1) + t + 1 = g + (t + 1) + 1 := by omega
      rw [hkeq, hgeq] at hMhalt
      show RunBounded (loop_with_exit padBothBody Symbol.mark) _ _ _
      have h_iter : steps (loop_with_exit padBothBody Symbol.mark)
          ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ (N' + 1)
          = ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 2) (g + 1) t⟩ := by
        rw [loop_with_exit_runs_body_then_loops padBothBody Symbol.mark _ N'
              hrun hnoexit (congrArg Config.state hcfg), congrArg Config.tape hcfg]
      refine ⟨(N' + 1) + M, ?_, ?_, ?_⟩
      · have : (t + 1 + 1) * B_body = (t + 1) * B_body + B_body := by rw [Nat.succ_mul]
        omega
      · show steps (loop_with_exit padBothBody Symbol.mark)
            ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ ((N' + 1) + M)
          = ⟨MachineState.halted HaltState.accept, padBothFin codes (ce :: ctl) (k' + (t + 1) + 2) (g + (t + 1) + 1)⟩
        rw [steps_add, h_iter, show k' + 2 = (k' + 1) + 1 from rfl]
        exact hMhalt
      · intro i hi
        show ∃ q, (steps (loop_with_exit padBothBody Symbol.mark)
            ⟨MachineState.running padBothBody.start, padBothInv codes (ce :: ctl) (k' + 1) g (t + 1)⟩ i).state
            = MachineState.running q
        rcases Nat.lt_or_ge i (N' + 1) with hlt | hge
        · exact loop_with_exit_running_single padBothBody Symbol.mark _ N'
            hrun hnoexit (congrArg Config.state hcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N' + 1) + i' := ⟨i - (N' + 1), by omega⟩
          rw [steps_add, h_iter, show k' + 2 = (k' + 1) + 1 from rfl]
          exact hMrun i' (by omega)

/-- **`padRConnect_runBounded`** — step-bounded mirror of `padRConnect_run` (the 3-walk head
    nav from `tallyCertM`'s output to `padRInv`'s entry). Bound `|cert| + 8`. -/
theorem padRConnect_runBounded (codes cert : List Symbol)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcert : cert ≠ []) :
    RunBounded padRConnect
      ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank,
        cert ++ Symbol.blank :: (List.replicate cert.length Symbol.one ++ [Symbol.mark])⟩
      (padRInv codes cert 1 (cert.length - 1)) (cert.length + 8) := by
  obtain ⟨ce, ctl, rfl⟩ : ∃ a b, cert = a :: b := by
    cases cert with | nil => exact absurd rfl hcert | cons a b => exact ⟨a, b, rfl⟩
  have hceb : ce ≠ Symbol.blank := hcertb ce (by simp)
  have hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank := fun s hs => hcertb s (by simp [hs])
  have hlen : (ce :: ctl).length = ctl.length + 1 := by simp
  have hlensub : (ce :: ctl).length - 1 = ctl.length := by simp
  have s1 : RunBounded walkRightToNonblank
      ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank,
        (ce :: ctl) ++ Symbol.blank ::
          (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark])⟩
      ⟨Symbol.blank :: (Symbol.blank :: (codes.reverse ++ [Symbol.mark])), ce,
        ctl ++ Symbol.blank ::
          (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark])⟩ 2 := by
    have h := walkRightToNonblank_runBounded (Symbol.blank :: (codes.reverse ++ [Symbol.mark]))
      (ctl ++ Symbol.blank :: (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark]))
      0 ce hceb (Nat.le_refl _)
    simpa [List.replicate] using h
  have s2 : RunBounded walkRightToBlank
      ⟨Symbol.blank :: (Symbol.blank :: (codes.reverse ++ [Symbol.mark])), ce,
        ctl ++ Symbol.blank ::
          (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark])⟩
      ⟨ctl.reverse ++ ce :: (Symbol.blank :: (Symbol.blank :: (codes.reverse ++ [Symbol.mark]))),
        Symbol.blank,
        List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark]⟩ (ctl.length + 2) :=
    walkRightToBlank_interior_runBounded ctl
      (Symbol.blank :: (Symbol.blank :: (codes.reverse ++ [Symbol.mark])))
      (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark]) ce hceb hctlb (Nat.le_refl _)
  have s3 : RunBounded walkRightToNonblank
      ⟨ctl.reverse ++ ce :: (Symbol.blank :: (Symbol.blank :: (codes.reverse ++ [Symbol.mark]))),
        Symbol.blank,
        List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark]⟩
      ⟨Symbol.blank :: (ctl.reverse ++ ce ::
          (Symbol.blank :: (Symbol.blank :: (codes.reverse ++ [Symbol.mark])))),
        Symbol.one,
        List.replicate ctl.length Symbol.one ++ [Symbol.mark]⟩ 2 := by
    have h := walkRightToNonblank_runBounded
      (ctl.reverse ++ ce :: (Symbol.blank :: (Symbol.blank :: (codes.reverse ++ [Symbol.mark]))))
      (List.replicate ctl.length Symbol.one ++ [Symbol.mark]) 0 Symbol.one (by decide) (Nat.le_refl _)
    rw [show List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark]
          = List.replicate 0 Symbol.blank ++ [Symbol.one] ++
              (List.replicate ctl.length Symbol.one ++ [Symbol.mark]) from by
            rw [hlen]; simp [List.replicate_succ]]
    simpa [List.replicate] using h
  have hgoal : (⟨Symbol.blank :: (ctl.reverse ++ ce ::
          (Symbol.blank :: (Symbol.blank :: (codes.reverse ++ [Symbol.mark])))),
        Symbol.one,
        List.replicate ctl.length Symbol.one ++ [Symbol.mark]⟩ : Tape)
      = padRInv codes (ce :: ctl) 1 ((ce :: ctl).length - 1) := by
    rw [hlensub]
    simp [padRInv, List.replicate, List.reverse_cons]
  show RunBounded padRConnect
      ⟨Symbol.blank :: (codes.reverse ++ [Symbol.mark]), Symbol.blank,
        (ce :: ctl) ++ Symbol.blank ::
          (List.replicate (ce :: ctl).length Symbol.one ++ [Symbol.mark])⟩
      (padRInv codes (ce :: ctl) 1 ((ce :: ctl).length - 1)) ((ce :: ctl).length + 8)
  rw [← hgoal]
  exact runBounded_mono (by simp only [List.length_cons]; omega)
    (seq_runBounded_compose _ _ _ _ _ _ _ s1 (seq_runBounded_compose _ _ _ _ _ _ _ s2 s3))

/-- `padLeftStep` (left=[] variant) as a `RunBounded` (4 single steps). -/
theorem padLeftStep_runBounded (h : Symbol) (R : List Symbol) :
    RunBounded padLeftStep ⟨[], h, R⟩ ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ 4 := by
  have sa : RunBounded moveLeftOnce ⟨[], h, R⟩ ⟨[], Symbol.blank, h :: R⟩ 1 := by
    have hh := moveLeftOnce_runBounded ⟨[], h, R⟩
    rwa [show (⟨[], h, R⟩ : Tape).moveLeft = ⟨[], Symbol.blank, h :: R⟩ from by simp [Tape.moveLeft]] at hh
  have sb : RunBounded (writeAndHalt Symbol.one Direction.stay) ⟨[], Symbol.blank, h :: R⟩
      ⟨[], Symbol.one, h :: R⟩ 1 := by
    have hh := writeAndHalt_runBounded Symbol.one Direction.stay ⟨[], Symbol.blank, h :: R⟩
    rwa [show applyMove ((⟨[], Symbol.blank, h :: R⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨[], Symbol.one, h :: R⟩ from by simp [Tape.write, applyMove]] at hh
  have sc : RunBounded moveLeftOnce ⟨[], Symbol.one, h :: R⟩ ⟨[], Symbol.blank, Symbol.one :: h :: R⟩ 1 := by
    have hh := moveLeftOnce_runBounded ⟨[], Symbol.one, h :: R⟩
    rwa [show (⟨[], Symbol.one, h :: R⟩ : Tape).moveLeft = ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
      from by simp [Tape.moveLeft]] at hh
  have sd : RunBounded (writeAndHalt Symbol.zero Direction.stay) ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
      ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ 1 := by
    have hh := writeAndHalt_runBounded Symbol.zero Direction.stay ⟨[], Symbol.blank, Symbol.one :: h :: R⟩
    rwa [show applyMove ((⟨[], Symbol.blank, Symbol.one :: h :: R⟩ : Tape).write Symbol.zero) Direction.stay
        = ⟨[], Symbol.zero, Symbol.one :: h :: R⟩ from by simp [Tape.write, applyMove]] at hh
  exact runBounded_mono (by omega)
    (seq_runBounded_compose _ _ _ _ _ _ _ sa (seq_runBounded_compose _ _ _ _ _ _ _ sb
      (seq_runBounded_compose _ _ _ _ _ _ _ sc sd)))

/-- **`padLTail0_runBounded`** — step-bounded mirror of `padLTail0_drive` (k=0 left tail).
    Bound `|D| + |ctl| + B8 + 14`. -/
theorem padLTail0_runBounded (D : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (g t : Nat) (tF : Tape) (B8 : Nat)
    (hDb : ∀ s ∈ D, s ≠ Symbol.blank) (hDm : ∀ s ∈ D, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunBounded walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF B8) :
    RunBounded padLTail0
      ⟨[], Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      tF (D.length + ctl.length + B8 + 14) := by
  have hb3 : RunBounded padLeftStep
      ⟨[], Symbol.mark,
        D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨[], Symbol.zero, Symbol.one :: Symbol.mark ::
        (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩ 4 :=
    padLeftStep_runBounded Symbol.mark (D ++ Symbol.blank :: Symbol.blank ::
      ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
  have hb4 : RunBounded walkRightToMark
      ⟨[], Symbol.zero, Symbol.one :: Symbol.mark ::
        (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))⟩
      ⟨(padCodesL 1).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩ 3 := by
    have h := walkRightToMark_runBounded [] [Symbol.one] Symbol.zero
      (D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      (by decide) (by intro s hs; rw [List.mem_singleton] at hs; rw [hs]; decide) (B := 3) (by simp)
    rw [show [Symbol.one] ++ Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = Symbol.one :: Symbol.mark :: (D ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          from rfl] at h
    rwa [show [Symbol.one].reverse ++ Symbol.zero :: ([] : List Symbol) = (padCodesL 1).reverse
          from by rw [show (1 : Nat) = 0 + 1 from rfl, padCodesL_succ, padCodesL]; simp] at h
  have hb5 : RunBounded walkRightToBlank
      ⟨(padCodesL 1).reverse, Symbol.mark, D ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨D.reverse ++ Symbol.mark :: (padCodesL 1).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      (D.length + 2) := by
    have h := walkRightToBlank_interior_runBounded D ((padCodesL 1).reverse)
      (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]))
      Symbol.mark (by decide) hDb (Nat.le_refl _)
    rwa [show D ++ Symbol.blank :: (Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]))
          = D ++ Symbol.blank :: Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from rfl] at h
  have hb6 : RunBounded walkRightToNonblank
      ⟨D.reverse ++ Symbol.mark :: (padCodesL 1).reverse, Symbol.blank, Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ⟨List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ 3 := by
    have h := walkRightToNonblank_runBounded (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse)
      (ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) 1 ce hceb (Nat.le_refl _)
    rwa [show List.replicate 1 Symbol.blank ++ [ce] ++ (ctl ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = Symbol.blank :: ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank
              ++ List.replicate t Symbol.one ++ [Symbol.mark]) from by simp [List.append_assoc]] at h
  have hb7 : RunBounded walkRightToBlank
      ⟨List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse), ce,
        ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse),
        Symbol.blank,
        List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩
      (ctl.length + 2) := by
    have h := walkRightToBlank_interior_runBounded ctl
      (List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse))
      (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]) ce hceb hctlb (Nat.le_refl _)
    rwa [show ctl ++ Symbol.blank :: (List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          = ctl ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]
          from by rw [List.replicate_succ]; simp [List.append_assoc],
        show ctl.reverse ++ ce :: (List.replicate 2 Symbol.blank ++ (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse))
          = (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: (D.reverse ++ Symbol.mark :: (padCodesL 1).reverse)
          from by simp [List.reverse_cons, List.append_assoc]] at h
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ hb3 (seq_runBounded_compose _ _ _ _ _ _ _ hb4
    (seq_runBounded_compose _ _ _ _ _ _ _ hb5 (seq_runBounded_compose _ _ _ _ _ _ _ hb6
      (seq_runBounded_compose _ _ _ _ _ _ _ hb7 h8)))))
  omega

/-- **`padBothBody0_runBounded`** — step-bounded mirror of `padBothBody0_drive` (k=0 body,
    generic h8). Bound `6|codes| + 6|ctl| + 5g + 4t + B8 + 54`. -/
theorem padBothBody0_runBounded (codes : List Symbol) (ce : Symbol) (ctl : List Symbol)
    (g t : Nat) (tF : Tape) (B8 : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark)
    (h8 : RunBounded walkRightToNonblank
        ⟨(ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
            ((codes ++ padCodesL 1).reverse ++ Symbol.mark :: (padCodesL 1).reverse),
          Symbol.blank,
          List.replicate g Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark]⟩ tF B8) :
    RunBounded padBothBody0 (padBothInv codes (ce :: ctl) 0 g t) tF
      (6 * codes.length + 6 * ctl.length + 5 * g + 4 * t + B8 + 54) := by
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
  have hb1 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      (padBothInv codes (ce :: ctl) 0 g t)
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: []),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.blank Direction.stay (padBothInv codes (ce :: ctl) 0 g t)
    rwa [show applyMove ((padBothInv codes (ce :: ctl) 0 g t).write Symbol.blank) Direction.stay
        = (⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: []),
            Symbol.blank, List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
        from by simp [padBothInv, padCodesL, Tape.write, applyMove]] at h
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
  have hb2 : RunBounded walkLeftToMark
      ⟨List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
          (codes.reverse ++ Symbol.mark :: []),
        Symbol.blank,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩
      ⟨[], Symbol.mark,
        codes ++ Symbol.blank :: Symbol.blank ::
          ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])⟩
      ((List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse).length + 2) := by
    have h := walkLeftToMark_runBounded
      (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
      (List.replicate t Symbol.one ++ [Symbol.mark]) Symbol.blank []
      (by decide) hpre_mark_free (Nat.le_refl _)
    rw [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse)
            ++ Symbol.mark :: ([] : List Symbol)
          = List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
              (codes.reverse ++ Symbol.mark :: []) from by simp] at h
    rwa [show (List.replicate g Symbol.blank ++ (ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank :: codes.reverse).reverse
            ++ Symbol.blank :: (List.replicate t Symbol.one ++ [Symbol.mark])
          = codes ++ Symbol.blank :: Symbol.blank ::
              ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one ++ [Symbol.mark])
          from by
            simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.reverse_reverse]
            rw [List.replicate_succ']
            simp [List.append_assoc]] at h
  have hRi0 := padInsertStep_runBounded Symbol.zero [] codes
    ((ce :: ctl) ++ List.replicate (g + 1) Symbol.blank ++ List.replicate t Symbol.one)
    (by decide) hcodesb hcodesm
    (by
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hcertm s h
        · rw [List.eq_of_mem_replicate h]; decide
      · rw [List.eq_of_mem_replicate h]; decide)
  have hRi1 := padInsertStep_runBounded Symbol.one [] (codes ++ [Symbol.zero])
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
  have htail := padLTail0_runBounded (codes ++ padCodesL 1) ce ctl g t tF B8 hE1b hE1m hceb hcem hctlb hctlm h8
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ hb1 (seq_runBounded_compose _ _ _ _ _ _ _ hb2
    (seq_runBounded_compose _ _ _ _ _ _ _ hRi0 (seq_runBounded_compose _ _ _ _ _ _ _ hRi1 htail))))
  simp only [List.length_append, List.length_reverse, List.length_replicate, List.length_cons,
    List.length_nil, padCodesL_length]
  omega

/-- Per-iteration k=0 body bound (continuing) for `runtimePadBoth`. -/
theorem padBothBody0_runBounded_step (codes : List Symbol) (ce : Symbol) (ctl : List Symbol) (g t : Nat)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hceb : ce ≠ Symbol.blank) (hcem : ce ≠ Symbol.mark)
    (hctlb : ∀ s ∈ ctl, s ≠ Symbol.blank) (hctlm : ∀ s ∈ ctl, s ≠ Symbol.mark) :
    RunBounded padBothBody0 (padBothInv codes (ce :: ctl) 0 g (t + 1))
      (padBothInv codes (ce :: ctl) 1 (g + 1) t)
      (6 * codes.length + 6 * ctl.length + 6 * g + 4 * t + 60) := by
  have h8 := walkRightToNonblank_runBounded
    ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank ::
        ((codes ++ padCodesL 1).reverse ++ Symbol.mark :: (padCodesL 1).reverse))
    (List.replicate t Symbol.one ++ [Symbol.mark]) g Symbol.one (by decide) (Nat.le_refl _)
  rw [show List.replicate g Symbol.blank ++ [Symbol.one] ++ (List.replicate t Symbol.one ++ [Symbol.mark])
        = List.replicate g Symbol.blank ++ List.replicate (t + 1) Symbol.one ++ [Symbol.mark]
        from by rw [List.replicate_succ]; simp [List.append_assoc]] at h8
  have hout : (⟨List.replicate (g + 1) Symbol.blank ++ ((ce :: ctl).reverse ++ Symbol.blank :: Symbol.blank
        :: ((codes ++ padCodesL 1).reverse ++ Symbol.mark :: (padCodesL 1).reverse)), Symbol.one,
        List.replicate t Symbol.one ++ [Symbol.mark]⟩ : Tape)
      = padBothInv codes (ce :: ctl) 1 (g + 1) t := by
    simp [padBothInv, List.append_assoc]
  rw [hout] at h8
  exact runBounded_mono (by omega)
    (padBothBody0_runBounded codes ce ctl g (t + 1) _ (g + 2) hcodesb hcodesm hceb hcem hctlb hctlm h8)

/-- **`runtimePadBoth_runBounded`** — step-bounded mirror of `runtimePadBoth_run` (the full
    both-sides pad from the raw layout). Assembles tallyCertM·padRConnect·padBothBody0·padBothLoop.
    Bound is a degree-2 polynomial in `|cert|` and `|cs|`. -/
theorem runtimePadBoth_runBounded (codes cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunBounded runtimePadBoth ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: cert⟩
      (padBothFin codes cert cert.length (cert.length + 1))
      (7 * codes.length + 13 * cert.length + (cert.length + 1) * (4 * cert.length + 19)
        + cert.length * (6 * codes.length + 28 * cert.length + 77) + 99) := by
  have hcert : cert ≠ [] := by intro h; rw [h] at hcr; simp at hcr
  have hcertm : ∀ s ∈ cert, s ≠ Symbol.mark := by
    intro s hs; rcases hcertbit s hs with h | h <;> rw [h] <;> decide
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
  have hcelen : (ce :: ctl).length = ctl.length + 1 := by simp
  have hctl_len : 1 ≤ ctl.length := by simp only [List.length_cons] at hM2; omega
  have h1 := tallyCertM_runBounded codes (ce :: ctl) cur cur' w hcr hcodesb hcertb hcertbit
  have h2 := padRConnect_runBounded codes (ce :: ctl) hcertb hcert
  rw [padRInv_eq_padBothInv] at h2
  have hlensub : (ce :: ctl).length - 1 = (ctl.length - 1) + 1 := by simp only [List.length_cons]; omega
  rw [hlensub] at h2
  have h3 := padBothBody0_runBounded_step codes ce ctl 1 (ctl.length - 1)
    hcodesb hcodesm hceb hcem hctlb hctlm
  -- the loop on the remaining ones
  have hB : 16 * 0 + 6 * codes.length + 6 * ctl.length + 6 * 2 + 22 * (ctl.length - 1) + 81
      ≤ 6 * codes.length + 28 * ctl.length + 71 := by
    omega
  have h4 := padBothLoop_runBounded codes hcodesb hcodesm (ctl.length - 1) ce ctl 0 2
    (6 * codes.length + 28 * ctl.length + 71) hceb hcem hctlb hctlm hB
  have hk : 0 + (ctl.length - 1) + 2 = (ce :: ctl).length := by simp only [List.length_cons]; omega
  have hg : 2 + (ctl.length - 1) + 1 = (ce :: ctl).length + 1 := by simp only [List.length_cons]; omega
  rw [show (0 : Nat) + 1 = 1 from rfl, hk, hg] at h4
  -- bound the loop's product term
  have hmul : (ctl.length - 1 + 1) * (6 * codes.length + 28 * ctl.length + 71)
      ≤ (ce :: ctl).length * (6 * codes.length + 28 * (ce :: ctl).length + 77) :=
    Nat.mul_le_mul (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ h1
    (seq_runBounded_compose _ _ _ _ _ _ _ h2 (seq_runBounded_compose _ _ _ _ _ _ _ h3 h4)))
  simp only [List.length_cons] at hmul ⊢
  omega

/-- **`padCleanup_runBounded`** — step-bounded mirror of `padCleanup_run`. Bound `g + |cert| + |Rcodes| + 9`. -/
theorem padCleanup_runBounded (Lpad Rcodes cert : List Symbol) (cur : Symbol) (crest : List Symbol) (g : Nat)
    (hcr : cert.reverse = cur :: crest)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank) (hcertm : ∀ s ∈ cert, s ≠ Symbol.mark)
    (hRcodesm : ∀ s ∈ Rcodes, s ≠ Symbol.mark) :
    RunBounded padCleanup
      ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
          (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.mark, []⟩
      ⟨Lpad, Symbol.mark, Rcodes ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.one :: List.replicate g Symbol.blank)⟩
      (g + cert.length + Rcodes.length + 9) := by
  have hcurb : cur ≠ Symbol.blank := hcertb cur (by rw [← List.mem_reverse, hcr]; simp)
  have ha : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
          (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.mark, []⟩
      ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
          (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.blank, []⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.blank Direction.stay
      ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
          (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.mark, []⟩
    rwa [show applyMove ((⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
            (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.mark, []⟩ : Tape).write Symbol.blank) Direction.stay
        = ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
            (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.blank, []⟩
        from by simp [Tape.write, applyMove]] at h
  have hb : RunBounded walkLeftToNonblank
      ⟨List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank ::
          (Rcodes.reverse ++ Symbol.mark :: Lpad), Symbol.blank, []⟩
      ⟨crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad), cur,
        List.replicate (g + 1) Symbol.blank⟩ (g + 2) := by
    have h := walkLeftToNonblank_runBounded [] g cur
      (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)) hcurb (Nat.le_refl _)
    rw [show List.replicate g Symbol.blank ++ [cur] ++ (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad))
          = List.replicate g Symbol.blank ++ cert.reverse ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)
          from by rw [hcr]; simp [List.append_assoc]] at h
    rwa [List.append_nil] at h
  have hc : RunBounded moveRightOnce
      ⟨crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad), cur,
        List.replicate (g + 1) Symbol.blank⟩
      ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
        List.replicate g Symbol.blank⟩ 1 := by
    have h := moveRightOnce_runBounded ⟨crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad), cur,
        List.replicate (g + 1) Symbol.blank⟩
    rwa [show (⟨crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad), cur,
            List.replicate (g + 1) Symbol.blank⟩ : Tape).moveRight
        = ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
            List.replicate g Symbol.blank⟩
        from by rw [List.replicate_succ]; simp [Tape.moveRight]] at h
  have hd : RunBounded (writeAndHalt Symbol.one Direction.stay)
      ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
        List.replicate g Symbol.blank⟩
      ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.one,
        List.replicate g Symbol.blank⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.one Direction.stay
      ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
        List.replicate g Symbol.blank⟩
    rwa [show applyMove ((⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.blank,
            List.replicate g Symbol.blank⟩ : Tape).write Symbol.one) Direction.stay
        = ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.one,
            List.replicate g Symbol.blank⟩
        from by simp [Tape.write, applyMove]] at h
  have he : RunBounded walkLeftToMark
      ⟨cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad)), Symbol.one,
        List.replicate g Symbol.blank⟩
      ⟨Lpad, Symbol.mark, Rcodes ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.one :: List.replicate g Symbol.blank)⟩
      (cert.length + Rcodes.length + 4) := by
    have hpre_m : ∀ s ∈ cert.reverse ++ Symbol.blank :: Symbol.blank :: Rcodes.reverse, s ≠ Symbol.mark := by
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · exact hcertm s (List.mem_reverse.1 h)
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · rcases List.mem_cons.1 h with h | h
          · rw [h]; decide
          · exact hRcodesm s (List.mem_reverse.1 h)
    have h := walkLeftToMark_runBounded (cert.reverse ++ Symbol.blank :: Symbol.blank :: Rcodes.reverse)
      (List.replicate g Symbol.blank) Symbol.one Lpad (by decide) hpre_m
      (B := cert.length + Rcodes.length + 4)
      (by simp only [List.length_append, List.length_reverse, List.length_cons]; omega)
    rw [show (cert.reverse ++ Symbol.blank :: Symbol.blank :: Rcodes.reverse) ++ Symbol.mark :: Lpad
          = cur :: (crest ++ Symbol.blank :: Symbol.blank :: (Rcodes.reverse ++ Symbol.mark :: Lpad))
          from by rw [hcr]; simp [List.append_assoc]] at h
    rwa [show (cert.reverse ++ Symbol.blank :: Symbol.blank :: Rcodes.reverse).reverse ++ Symbol.one :: List.replicate g Symbol.blank
          = Rcodes ++ Symbol.blank :: Symbol.blank :: (cert ++ Symbol.one :: List.replicate g Symbol.blank)
          from by simp [List.reverse_append, List.reverse_reverse, List.append_assoc]] at h
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ ha (seq_runBounded_compose _ _ _ _ _ _ _ hb
    (seq_runBounded_compose _ _ _ _ _ _ _ hc (seq_runBounded_compose _ _ _ _ _ _ _ hd he))))
  omega

/-- **`runtimePad_runBounded`** — step-bounded mirror of `runtimePad_run`. The full runtime pad
    (both-sides pad then cleanup) within a degree-2 polynomial in `|cert|`,`|cs|`. **Completes
    B_pre stage 4.** -/
theorem runtimePad_runBounded (codes cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank) (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunBounded runtimePad ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨(padCodesL cert.length).reverse, Symbol.mark,
        (codes ++ padCodesL cert.length) ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.one :: List.replicate (cert.length + 1) Symbol.blank)⟩
      (8 * codes.length + 17 * cert.length + (cert.length + 1) * (4 * cert.length + 19)
        + cert.length * (6 * codes.length + 28 * cert.length + 77) + 110) := by
  have hcertm : ∀ s ∈ cert, s ≠ Symbol.mark := by
    intro s hs; rcases hcertbit s hs with h | h <;> rw [h] <;> decide
  have hRcodesm : ∀ s ∈ codes ++ padCodesL cert.length, s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcodesm s h
    · intro heq; exact flatMap_code_ne_mark _ (heq ▸ h)
  have h1 := runtimePadBoth_runBounded codes cert cur cur' w hcr hcodesb hcodesm hcertb hcertbit
  have h2 := padCleanup_runBounded (padCodesL cert.length).reverse (codes ++ padCodesL cert.length)
    cert cur (cur' :: w) (cert.length + 1) hcr hcertb hcertm hRcodesm
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ h1 h2)
  simp only [List.length_append, padCodesL_length]
  omega

/-- `runtimePad_run'` (general `codes`, including empty) as a `RunBounded`. Now a direct alias of
    the codes-general `runtimePad_runBounded` (no `codes ≠ []` precondition). -/
theorem runtimePad_run'_runBounded (codes cert : List Symbol) (cur cur' : Symbol) (w : List Symbol)
    (hcodesb : ∀ s ∈ codes, s ≠ Symbol.blank)
    (hcodesm : ∀ s ∈ codes, s ≠ Symbol.mark)
    (hcr : cert.reverse = cur :: cur' :: w)
    (hcertb : ∀ s ∈ cert, s ≠ Symbol.blank)
    (hcertbit : ∀ s ∈ cert, s = Symbol.zero ∨ s = Symbol.one) :
    RunBounded runtimePad ⟨[], Symbol.mark, codes ++ Symbol.blank :: Symbol.blank :: cert⟩
      ⟨(padCodesL cert.length).reverse, Symbol.mark,
        (codes ++ padCodesL cert.length) ++ Symbol.blank :: Symbol.blank ::
          (cert ++ Symbol.one :: List.replicate (cert.length + 1) Symbol.blank)⟩
      (8 * codes.length + 17 * cert.length + (cert.length + 1) * (4 * cert.length + 19)
        + cert.length * (6 * codes.length + 28 * cert.length + 77) + 110) :=
  runtimePad_runBounded codes cert cur cur' w hcr hcodesb hcodesm hcertb hcertbit

/-- `markedDecode_decodeSD` as a `RunBounded` (`4|input| + 10`). -/
theorem markedDecode_decodeSD_runBounded (input cert : BitString) :
    RunBounded markedDecode (initTape (encodeSD input cert))
      ⟨[], Symbol.mark, (input.map bitToSymbol).flatMap encCell
            ++ (Symbol.blank :: Symbol.blank :: cert.map bitToSymbol)⟩
      (4 * input.length + 10) := by
  obtain ⟨b', r', hbr⟩ : ∃ b' r', encodeSD input cert = b' :: r' := by
    unfold encodeSD
    cases h : dbl input with
    | nil => exact ⟨false, true :: cert, by simp⟩
    | cons x xs => exact ⟨x, xs ++ false :: true :: cert, by simp⟩
  rw [hbr]
  show RunBounded markedDecode ⟨[], bitToSymbol b', r'.map bitToSymbol⟩ _ _
  have h := markedDecode_runBounded (input.map bitToSymbol) (cert.map bitToSymbol)
    (bitToSymbol b') (r'.map bitToSymbol)
    (by
      intro c hc
      obtain ⟨b, _, hb⟩ := List.mem_map.mp (mem_flatMap_encCell hc)
      rw [← hb]; cases b <;> decide)
    (by
      rw [show bitToSymbol b' :: r'.map bitToSymbol = (b' :: r').map bitToSymbol from rfl,
        ← hbr, encodeSD_cells])
  exact runBounded_mono (Nat.le_of_eq (by rw [List.length_map])) h

/-- `decodeToLayout` as a `RunBounded` (`4|b::bs| + 10`). -/
theorem decodeToLayout_runBounded (b : Bit) (bs cert : BitString) :
    RunBounded markedDecode (initTape (encodeSD (b :: bs) cert))
      (layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol))
      (4 * (b :: bs).length + 10) := by
  rw [layoutTape2_start]
  exact markedDecode_decodeSD_runBounded (b :: bs) cert

/-- `(l.flatMap code).length = 2 |l|`. -/
theorem flatMap_code_length (l : List Symbol) : (l.flatMap code).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, code_length, ih, List.length_cons]; omega

/-- **`decodeRuntimePadSetup2_runBounded`** — step-bounded mirror of `decodeRuntimePadSetup2_run`.
    The full pre-loop chain `markedDecode·certPad2·runtimePad·setupQ` on `encodeSD (b::bs) cert`,
    within a degree-2 polynomial in `|b::bs|`, `|cert|`, `n`. **This is `B_pre`.** -/
theorem decodeRuntimePadSetup2_runBounded (ntm : EffNTM n) (b : Bit) (bs cert : BitString) :
    RunBounded (seq markedDecode (seq certPad2 (seq runtimePad (setupQ ntm.start))))
      (initTape (encodeSD (b :: bs) cert))
      (cfgTapeOf ntm.start
        (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank))
      ((4 * (b :: bs).length + 10)
        + ((2 * (2 * (b :: bs).length) + 2 * cert.length + 14)
        + ((8 * (2 * (b :: bs).length) + 17 * (cert.length + 2)
            + ((cert.length + 2) + 1) * (4 * (cert.length + 2) + 19)
            + (cert.length + 2) * (6 * (2 * (b :: bs).length) + 28 * (cert.length + 2) + 77) + 110)
        + (2 * (cert.length + 2) + 3 * n + 8)))) := by
  have hcodesb : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.blank := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_blank _ (heq ▸ h)
    · exact flatMap_code_ne_blank _ (heq ▸ h)
  have hcodesm : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.mark := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_mark _ (heq ▸ h)
    · exact flatMap_code_ne_mark _ (heq ▸ h)
  have hmapb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hmapm : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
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
  have hlay_in : layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)
      = ⟨[], Symbol.mark, (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
          ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩ := by
    unfold layoutTape2; simp [initTape, List.append_assoc]
  -- stage RunBoundeds
  have h1 := decodeToLayout_runBounded b bs cert
  have h2 := certPad2_runBounded (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol) hcodesb hcodesm hmapb hmapm
  have h3 := runtimePad_run'_runBounded (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) Symbol.zero Symbol.zero
    (cert.map bitToSymbol).reverse hcodesb hcodesm hcr hcertb hcertbit
  have h4 := setupQ_runBounded (n := n) ntm.start (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length)
    ((bs.map bitToSymbol).flatMap code ++ padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length)
    ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
      List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)
    (bitToSymbol b) (padCodesL_ne_blank _)
  -- align h3's codes-append and the final config
  rw [show (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code) ++ padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length
        = code (bitToSymbol b) ++ ((bs.map bitToSymbol).flatMap code ++ padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) from by
      simp [List.append_assoc]] at h3
  have hcfg : cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)
      = cfgTape ntm.start (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) (bitToSymbol b)
          ((bs.map bitToSymbol).flatMap code ++ padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
          ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
            List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank) := by
    unfold cfgTapeOf padTape padCodesL; simp [initTape, List.flatMap_append, List.append_assoc]
  rw [hcfg]
  -- length facts to convert the nested-sum bound to the clean polynomial
  have hcodeslen : (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code).length
      = 2 * (b :: bs).length := by
    rw [List.length_append, code_length, flatMap_code_length, List.length_map, List.length_cons]; omega
  have hcert'len : (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length = cert.length + 2 := by
    rw [List.length_append, List.length_map]; rfl
  have hmaplen : (cert.map bitToSymbol).length = cert.length := List.length_map ..
  have hpadlen : (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length).length
      = 2 * (cert.length + 2) := by rw [padCodesL_length, hcert'len]
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ (hlay_in ▸ h1)
    (seq_runBounded_compose _ _ _ _ _ _ _ (hlay_in ▸ h2) (seq_runBounded_compose _ _ _ _ _ _ _ h3 h4)))
  rw [hpadlen, hcert'len, hcodeslen, hmaplen]
  omega

-- ============================================================================
-- growHead — the head-materialisation gadget for the empty-input (x=[]) case.
-- For empty input there is no NTM head bit, so `setupQ` would peel the head code
-- from the right pad (right work tape = m-1 cells vs is.length ≤ m). `growHead`
-- inserts a blank head-code `[zero,one]` right after the head-mark for empty input
-- (NO-OP on nonempty, where the cell after the mark is already a code bit), so the
-- layout becomes the symmetric nonempty form (right pad → m). Built from existing
-- primitives: a temp-mark terminator + two `padInsertStep` ripples + cleanup.
-- ============================================================================

/-- `placeTempMark` writes a temporary `mark` just past `cert.map` (so the ripple-insert
    `padInsertStep` has a right terminator): `⟨[], mark, blank::blank::cm⟩ →
    ⟨[], mark, blank::blank::(cm ++ [mark])⟩` for any non-blank, non-mark `cm`. -/
def placeTempMark :=
  seq moveRightOnce (seq moveRightOnce (seq moveRightOnce
    (seq walkRightToBlank (seq (writeAndHalt Symbol.mark Direction.stay) returnToMark))))

theorem placeTempMark_run (cm : List Symbol)
    (hcmb : ∀ s ∈ cm, s ≠ Symbol.blank) (hcmm : ∀ s ∈ cm, s ≠ Symbol.mark) :
    RunTo placeTempMark ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩ := by
  have mr : ∀ (cfg out : Tape), out = cfg.moveRight → RunTo moveRightOnce cfg out :=
    fun cfg out h => h ▸ RunTo.ofStep moveRightOnce (step_moveRightOnce cfg)
  have wm : ∀ (cfg out : Tape), out = applyMove (cfg.write Symbol.mark) Direction.stay →
      RunTo (writeAndHalt Symbol.mark Direction.stay) cfg out :=
    fun cfg out h => h ▸ RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay)
      (step_writeAndHalt Symbol.mark Direction.stay cfg)
  have s1 : RunTo moveRightOnce ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩ := mr _ _ (by simp [Tape.moveRight])
  have s2 : RunTo moveRightOnce ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩
      ⟨Symbol.blank :: [Symbol.mark], Symbol.blank, cm⟩ := mr _ _ (by simp [Tape.moveRight])
  refine RunTo.seq s1 (RunTo.seq s2 ?_)
  cases cm with
  | nil =>
      have s3 : RunTo moveRightOnce ⟨Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩
          ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩ := mr _ _ (by simp [Tape.moveRight])
      have s4 : RunTo walkRightToBlank ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩
          ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩ :=
        RunTo.ofStep walkRightToBlank (step_walkRightToBlank_blank _ rfl)
      have s5 : RunTo (writeAndHalt Symbol.mark Direction.stay)
          ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩
          ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.mark, []⟩ := wm _ _ (by simp [Tape.write, applyMove])
      have s6 : RunTo returnToMark ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.mark, []⟩
          ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: [Symbol.mark]⟩ := by
        have h := returnToMark_run [Symbol.blank, Symbol.blank] []
          (by intro s hs; simp at hs; subst hs; decide)
          (by simp)
        simpa using h
      exact RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 s6))
  | cons c0 cm' =>
      have hc0b : c0 ≠ Symbol.blank := hcmb c0 (by simp)
      have hcm'b : ∀ s ∈ cm', s ≠ Symbol.blank := fun s hs => hcmb s (by simp [hs])
      have hXm : ∀ s ∈ (c0 :: cm').reverse ++ [Symbol.blank, Symbol.blank], s ≠ Symbol.mark := by
        intro s hs; rcases List.mem_append.1 hs with h | h
        · exact hcmm s (List.mem_reverse.1 h)
        · rcases List.mem_cons.1 h with rfl | h; · decide
          rcases List.mem_cons.1 h with rfl | h; · decide
          simp at h
      have s3 : RunTo moveRightOnce ⟨Symbol.blank :: [Symbol.mark], Symbol.blank, c0 :: cm'⟩
          ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], c0, cm'⟩ := mr _ _ (by simp [Tape.moveRight])
      have s4 : RunTo walkRightToBlank ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], c0, cm'⟩
          ⟨cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]), Symbol.blank, []⟩ :=
        walkRightToBlank_run_gen (Symbol.blank :: Symbol.blank :: [Symbol.mark]) cm' c0 hc0b hcm'b
      have s5 : RunTo (writeAndHalt Symbol.mark Direction.stay)
          ⟨cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]), Symbol.blank, []⟩
          ⟨cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]), Symbol.mark, []⟩ :=
        wm _ _ (by simp [Tape.write, applyMove])
      have s6 : RunTo returnToMark
          ⟨cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]), Symbol.mark, []⟩
          ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: ((c0 :: cm') ++ [Symbol.mark])⟩ := by
        have h := returnToMark_run ((c0 :: cm').reverse ++ [Symbol.blank, Symbol.blank]) [] hXm (by simp)
        rw [show ((c0 :: cm').reverse ++ [Symbol.blank, Symbol.blank]) ++ Symbol.mark :: []
              = cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]) from by
            simp [List.reverse_cons, List.append_assoc]] at h
        rw [show (((c0 :: cm').reverse ++ [Symbol.blank, Symbol.blank]).reverse ++ [Symbol.mark])
              = Symbol.blank :: Symbol.blank :: ((c0 :: cm') ++ [Symbol.mark]) from by
            simp [List.reverse_append, List.reverse_cons, List.append_assoc]] at h
        exact h
      exact RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 s6))

/-- `placeTempMark_run` as a `RunBounded` (`2|cm| + 9`). -/
theorem placeTempMark_runBounded (cm : List Symbol)
    (hcmb : ∀ s ∈ cm, s ≠ Symbol.blank) (hcmm : ∀ s ∈ cm, s ≠ Symbol.mark) :
    RunBounded placeTempMark ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
      (2 * cm.length + 9) := by
  have mr : ∀ (cfg out : Tape), out = cfg.moveRight → RunBounded moveRightOnce cfg out 1 :=
    fun cfg out h => h ▸ moveRightOnce_runBounded cfg
  have wm : ∀ (cfg out : Tape), out = applyMove (cfg.write Symbol.mark) Direction.stay →
      RunBounded (writeAndHalt Symbol.mark Direction.stay) cfg out 1 :=
    fun cfg out h => h ▸ writeAndHalt_runBounded Symbol.mark Direction.stay cfg
  have s1 : RunBounded moveRightOnce ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩ 1 := mr _ _ (by simp [Tape.moveRight])
  have s2 : RunBounded moveRightOnce ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩
      ⟨Symbol.blank :: [Symbol.mark], Symbol.blank, cm⟩ 1 := mr _ _ (by simp [Tape.moveRight])
  have hinner : RunBounded (seq moveRightOnce (seq walkRightToBlank (seq (writeAndHalt Symbol.mark Direction.stay) returnToMark)))
      ⟨Symbol.blank :: [Symbol.mark], Symbol.blank, cm⟩
      ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩ (2 * cm.length + 7) := by
    cases cm with
    | nil =>
        have s3 : RunBounded moveRightOnce ⟨Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩
            ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩ 1 := mr _ _ (by simp [Tape.moveRight])
        have s4 : RunBounded walkRightToBlank ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩
            ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩ 1 :=
          runBounded_of_step walkRightToBlank _ _ 1 (step_walkRightToBlank_blank _ rfl) (Nat.le_refl 1)
        have s5 : RunBounded (writeAndHalt Symbol.mark Direction.stay)
            ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.blank, []⟩
            ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.mark, []⟩ 1 := wm _ _ (by simp [Tape.write, applyMove])
        have s6 : RunBounded returnToMark ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], Symbol.mark, []⟩
            ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: [Symbol.mark]⟩ 4 := by
          have h := returnToMark_runBounded [Symbol.blank, Symbol.blank] []
            (by intro s hs; simp at hs; subst hs; decide) (by simp)
          simpa using h
        refine runBounded_mono (by simp) (seq_runBounded_compose _ _ _ _ _ _ _ s3
          (seq_runBounded_compose _ _ _ _ _ _ _ s4 (seq_runBounded_compose _ _ _ _ _ _ _ s5 s6)))
    | cons c0 cm' =>
        have hc0b : c0 ≠ Symbol.blank := hcmb c0 (by simp)
        have hcm'b : ∀ s ∈ cm', s ≠ Symbol.blank := fun s hs => hcmb s (by simp [hs])
        have hXm : ∀ s ∈ (c0 :: cm').reverse ++ [Symbol.blank, Symbol.blank], s ≠ Symbol.mark := by
          intro s hs; rcases List.mem_append.1 hs with h | h
          · exact hcmm s (List.mem_reverse.1 h)
          · rcases List.mem_cons.1 h with rfl | h; · decide
            rcases List.mem_cons.1 h with rfl | h; · decide
            simp at h
        have s3 : RunBounded moveRightOnce ⟨Symbol.blank :: [Symbol.mark], Symbol.blank, c0 :: cm'⟩
            ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], c0, cm'⟩ 1 := mr _ _ (by simp [Tape.moveRight])
        have s4 : RunBounded walkRightToBlank ⟨Symbol.blank :: Symbol.blank :: [Symbol.mark], c0, cm'⟩
            ⟨cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]), Symbol.blank, []⟩ (cm'.length + 2) :=
          walkRightToBlank_run_gen_runBounded (Symbol.blank :: Symbol.blank :: [Symbol.mark]) cm' c0 hc0b hcm'b (Nat.le_refl _)
        have s5 : RunBounded (writeAndHalt Symbol.mark Direction.stay)
            ⟨cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]), Symbol.blank, []⟩
            ⟨cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]), Symbol.mark, []⟩ 1 :=
          wm _ _ (by simp [Tape.write, applyMove])
        have s6 : RunBounded returnToMark
            ⟨cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]), Symbol.mark, []⟩
            ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: ((c0 :: cm') ++ [Symbol.mark])⟩ ((c0 :: cm').length + 4) := by
          have h := returnToMark_runBounded ((c0 :: cm').reverse ++ [Symbol.blank, Symbol.blank]) [] hXm (by simp)
          rw [show ((c0 :: cm').reverse ++ [Symbol.blank, Symbol.blank]) ++ Symbol.mark :: []
                = cm'.reverse ++ [c0] ++ (Symbol.blank :: Symbol.blank :: [Symbol.mark]) from by
              simp [List.reverse_cons, List.append_assoc]] at h
          rw [show (((c0 :: cm').reverse ++ [Symbol.blank, Symbol.blank]).reverse ++ [Symbol.mark])
                = Symbol.blank :: Symbol.blank :: ((c0 :: cm') ++ [Symbol.mark]) from by
              simp [List.reverse_append, List.reverse_cons, List.append_assoc]] at h
          rw [show ((c0 :: cm').reverse ++ [Symbol.blank, Symbol.blank]).length = (c0 :: cm').length + 2 from by
              simp [List.length_append]] at h
          exact h
        refine runBounded_mono (by simp only [List.length_cons]; omega) (seq_runBounded_compose _ _ _ _ _ _ _ s3
          (seq_runBounded_compose _ _ _ _ _ _ _ s4 (seq_runBounded_compose _ _ _ _ _ _ _ s5 s6)))
  refine runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ s1
    (seq_runBounded_compose _ _ _ _ _ _ _ s2 hinner))

/-- `removeTempMark` erases the temp mark placed by `placeTempMark` (now past the inserted code),
    leaving a harmless trailing blank (TapeEquiv to the clean tape): from
    `⟨[], mark, zero::one::blank::blank::(cm ++ [mark])⟩` to
    `⟨[], mark, zero::one::blank::blank::(cm ++ [blank])⟩`. -/
def removeTempMark :=
  seq moveRightOnce (seq walkRightToMark (seq (writeAndHalt Symbol.blank Direction.stay) walkLeftToMark))

theorem removeTempMark_run (cm : List Symbol) (hcmm : ∀ s ∈ cm, s ≠ Symbol.mark) :
    RunTo removeTempMark
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩ := by
  have s1 : RunTo moveRightOnce
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
      ⟨[Symbol.mark], Symbol.zero, Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
      rwa [show (⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩ : Tape).moveRight
          = ⟨[Symbol.mark], Symbol.zero, Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
          from by simp [Tape.moveRight]] at this)
  have hprem : ∀ s ∈ Symbol.one :: Symbol.blank :: Symbol.blank :: cm, s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | h; · decide
    rcases List.mem_cons.1 h with rfl | h; · decide
    rcases List.mem_cons.1 h with rfl | h; · decide
    exact hcmm s h
  have s2 : RunTo walkRightToMark
      ⟨[Symbol.mark], Symbol.zero, Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
      ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.mark, []⟩ := by
    have h := walkRightToMark_run [Symbol.mark] (Symbol.one :: Symbol.blank :: Symbol.blank :: cm) Symbol.zero []
      (by decide) hprem
    rw [show (Symbol.one :: Symbol.blank :: Symbol.blank :: cm) ++ Symbol.mark :: []
          = Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark]) from by simp] at h
    rw [show (Symbol.one :: Symbol.blank :: Symbol.blank :: cm).reverse ++ Symbol.zero :: [Symbol.mark]
          = cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark] from by
        simp [List.reverse_cons, List.append_assoc]] at h
    exact h
  have s3 : RunTo (writeAndHalt Symbol.blank Direction.stay)
      ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.mark, []⟩
      ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.blank, []⟩ :=
    RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay) (by
      have := step_writeAndHalt Symbol.blank Direction.stay
        ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.mark, []⟩
      rwa [show applyMove ((⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.mark, []⟩ : Tape).write Symbol.blank) Direction.stay
          = ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.blank, []⟩
          from by simp [Tape.write, applyMove]] at this)
  have hpre2 : ∀ s ∈ cm.reverse ++ [Symbol.blank, Symbol.blank, Symbol.one, Symbol.zero], s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcmm s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with rfl | h; · decide
      rcases List.mem_cons.1 h with rfl | h; · decide
      rcases List.mem_cons.1 h with rfl | h; · decide
      rcases List.mem_cons.1 h with rfl | h; · decide
      simp at h
  have s4 : RunTo walkLeftToMark
      ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.blank, []⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩ := by
    have h := walkLeftToMark_run (cm.reverse ++ [Symbol.blank, Symbol.blank, Symbol.one, Symbol.zero]) [] Symbol.blank []
      (by decide) hpre2
    rw [show (cm.reverse ++ [Symbol.blank, Symbol.blank, Symbol.one, Symbol.zero]) ++ Symbol.mark :: []
          = cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark] from by
        simp [List.append_assoc]] at h
    rw [show (cm.reverse ++ [Symbol.blank, Symbol.blank, Symbol.one, Symbol.zero]).reverse ++ Symbol.blank :: []
          = Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank]) from by
        simp [List.reverse_append]] at h
    exact h
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 s4))

/-- `growInsert` materialises a blank head-code: `⟨[], mark, blank::blank::cm⟩ →
    ⟨[], mark, zero::one::blank::blank::(cm ++ [blank])⟩` (the trailing blank is TapeEquiv to the
    clean head layout `[zero,one] ++ blank::blank::cm`). Built from `placeTempMark` + two ripple
    inserts (`padInsertStep zero`, then `padInsertStep one`) + `removeTempMark`. -/
def growInsert :=
  seq placeTempMark (seq (padInsertStep Symbol.zero) (seq (padInsertStep Symbol.one) removeTempMark))

theorem growInsert_run (cm : List Symbol)
    (hcmb : ∀ s ∈ cm, s ≠ Symbol.blank) (hcmm : ∀ s ∈ cm, s ≠ Symbol.mark) :
    RunTo growInsert ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩ := by
  have h1 := placeTempMark_run cm hcmb hcmm
  have h2 := padInsertStep_run Symbol.zero [] [] cm (by decide) (by simp) (by simp) hcmm
  have h3 := padInsertStep_run Symbol.one [] [Symbol.zero] cm (by decide)
    (by intro s hs; simp at hs; subst hs; decide) (by intro s hs; simp at hs; subst hs; decide) hcmm
  have h4 := removeTempMark_run cm hcmm
  -- normalise the [] ++ prefixes
  simp only [List.nil_append] at h2 h3
  exact RunTo.seq h1 (RunTo.seq h2 (RunTo.seq h3 h4))

/-- `removeTempMark_run` as a `RunBounded` (`2|cm| + 13`). -/
theorem removeTempMark_runBounded (cm : List Symbol) (hcmm : ∀ s ∈ cm, s ≠ Symbol.mark) :
    RunBounded removeTempMark
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩
      (2 * cm.length + 13) := by
  have s1 : RunBounded moveRightOnce
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
      ⟨[Symbol.mark], Symbol.zero, Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩ 1 := by
    have h := moveRightOnce_runBounded ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
    rwa [show (⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩ : Tape).moveRight
        = ⟨[Symbol.mark], Symbol.zero, Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
        from by simp [Tape.moveRight]] at h
  have hprem : ∀ s ∈ Symbol.one :: Symbol.blank :: Symbol.blank :: cm, s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | h; · decide
    rcases List.mem_cons.1 h with rfl | h; · decide
    rcases List.mem_cons.1 h with rfl | h; · decide
    exact hcmm s h
  have s2 : RunBounded walkRightToMark
      ⟨[Symbol.mark], Symbol.zero, Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark])⟩
      ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.mark, []⟩
      (cm.length + 5) := by
    have h := walkRightToMark_runBounded [Symbol.mark] (Symbol.one :: Symbol.blank :: Symbol.blank :: cm) Symbol.zero []
      (by decide) hprem (B := cm.length + 5) (by simp only [List.length_cons]; omega)
    rw [show (Symbol.one :: Symbol.blank :: Symbol.blank :: cm) ++ Symbol.mark :: []
          = Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.mark]) from by simp] at h
    rw [show (Symbol.one :: Symbol.blank :: Symbol.blank :: cm).reverse ++ Symbol.zero :: [Symbol.mark]
          = cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark] from by
        simp [List.reverse_cons, List.append_assoc]] at h
    exact h
  have s3 : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.mark, []⟩
      ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.blank, []⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.blank Direction.stay
      ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.mark, []⟩
    rwa [show applyMove ((⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.mark, []⟩ : Tape).write Symbol.blank) Direction.stay
        = ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.blank, []⟩
        from by simp [Tape.write, applyMove]] at h
  have hpre2 : ∀ s ∈ cm.reverse ++ [Symbol.blank, Symbol.blank, Symbol.one, Symbol.zero], s ≠ Symbol.mark := by
    intro s hs; rcases List.mem_append.1 hs with h | h
    · exact hcmm s (List.mem_reverse.1 h)
    · rcases List.mem_cons.1 h with rfl | h; · decide
      rcases List.mem_cons.1 h with rfl | h; · decide
      rcases List.mem_cons.1 h with rfl | h; · decide
      rcases List.mem_cons.1 h with rfl | h; · decide
      simp at h
  have s4 : RunBounded walkLeftToMark
      ⟨cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark], Symbol.blank, []⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩
      (cm.length + 6) := by
    have h := walkLeftToMark_runBounded (cm.reverse ++ [Symbol.blank, Symbol.blank, Symbol.one, Symbol.zero]) [] Symbol.blank []
      (by decide) hpre2 (B := cm.length + 6) (by simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]; omega)
    rw [show (cm.reverse ++ [Symbol.blank, Symbol.blank, Symbol.one, Symbol.zero]) ++ Symbol.mark :: []
          = cm.reverse ++ Symbol.blank :: Symbol.blank :: Symbol.one :: Symbol.zero :: [Symbol.mark] from by
        simp [List.append_assoc]] at h
    rw [show (cm.reverse ++ [Symbol.blank, Symbol.blank, Symbol.one, Symbol.zero]).reverse ++ Symbol.blank :: []
          = Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank]) from by
        simp [List.reverse_append]] at h
    exact h
  refine runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ s1
    (seq_runBounded_compose _ _ _ _ _ _ _ s2 (seq_runBounded_compose _ _ _ _ _ _ _ s3 s4)))

/-- `growInsert_run` as a `RunBounded` (`8|cm| + 46`). -/
theorem growInsert_runBounded (cm : List Symbol)
    (hcmb : ∀ s ∈ cm, s ≠ Symbol.blank) (hcmm : ∀ s ∈ cm, s ≠ Symbol.mark) :
    RunBounded growInsert ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩
      (8 * cm.length + 46) := by
  have h1 := placeTempMark_runBounded cm hcmb hcmm
  have h2 := padInsertStep_runBounded Symbol.zero [] [] cm (by decide) (by simp) (by simp) hcmm
  have h3 := padInsertStep_runBounded Symbol.one [] [Symbol.zero] cm (by decide)
    (by intro s hs; simp at hs; subst hs; decide) (by intro s hs; simp at hs; subst hs; decide) hcmm
  have h4 := removeTempMark_runBounded cm hcmm
  simp only [List.nil_append] at h2 h3
  refine runBounded_mono (by simp only [List.length_cons, List.length_nil]; omega)
    (seq_runBounded_compose _ _ _ _ _ _ _ h1 (seq_runBounded_compose _ _ _ _ _ _ _ h2
      (seq_runBounded_compose _ _ _ _ _ _ _ h3 h4)))

/-- **`dispatchGrowOrNoop m_blank`** — the blank-vs-bit branch for `growHead`. Reading the head:
    `blank` runs `m_blank` (the grow); `zero`/`one` HALT-ACCEPT after moving LEFT (the no-op, back
    to the head-mark); `mark` halt-accepts (unreachable). Only the `blank` branch routes to a
    submachine (state offset `+1`); the bit branches are single transitions. -/
def dispatchGrowOrNoop {k : Nat} (m_blank : TM k) : TM (1 + k) where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if _ : q.val = 0 then
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨1 + m_blank.start.val, by
              have := m_blank.start.isLt; omega⟩
            write := Symbol.blank, move := Direction.stay }
      | Symbol.zero =>
          { nextState := MachineState.halted HaltState.accept, write := Symbol.zero, move := Direction.left }
      | Symbol.one =>
          { nextState := MachineState.halted HaltState.accept, write := Symbol.one, move := Direction.left }
      | Symbol.mark =>
          { nextState := MachineState.halted HaltState.accept, write := Symbol.mark, move := Direction.stay }
    else
      have h_k : q.val - 1 < k := by have := q.isLt; omega
      let tr := m_blank.transition ⟨q.val - 1, h_k⟩ r
      match tr.nextState with
      | MachineState.running q' =>
          { nextState := MachineState.running ⟨1 + q'.val, by have := q'.isLt; omega⟩
            write := tr.write, move := tr.move }
      | MachineState.halted h =>
          { nextState := MachineState.halted h, write := tr.write, move := tr.move }

/-- Reading `blank`, the dispatcher enters `m_blank` (state lifted `+1`), tape unchanged. -/
theorem step_dispatchGON_blank {k : Nat} (m_blank : TM k) (t : Tape) (hread : t.read = Symbol.blank) :
    step (dispatchGrowOrNoop m_blank) ⟨MachineState.running ⟨0, by omega⟩, t⟩
      = ⟨MachineState.running ⟨1 + m_blank.start.val, by have := m_blank.start.isLt; omega⟩, t⟩ := by
  unfold step dispatchGrowOrNoop
  simp only
  rw [hread]
  congr 1
  show t.write Symbol.blank = t
  rw [← hread]; exact Tape.write_read t

/-- Lift an `m_blank` state into the `dispatchGrowOrNoop` state space (offset `+1`). -/
def liftB {k : Nat} : MachineState k → MachineState (1 + k)
  | MachineState.running q => MachineState.running ⟨1 + q.val, by have := q.isLt; omega⟩
  | MachineState.halted h  => MachineState.halted h

/-- Single-step correspondence in the `m_blank` region. -/
theorem step_dispatchGON_region {k : Nat} (m_blank : TM k) (qz : Fin k) (τ : Tape) :
    step (dispatchGrowOrNoop m_blank) ⟨MachineState.running ⟨1 + qz.val, by have := qz.isLt; omega⟩, τ⟩
      = { state := (match (m_blank.transition qz τ.read).nextState with
            | MachineState.running q' => MachineState.running ⟨1 + q'.val, by have := q'.isLt; omega⟩
            | MachineState.halted h => MachineState.halted h),
          tape := applyMove (τ.write (m_blank.transition qz τ.read).write)
                    (m_blank.transition qz τ.read).move } := by
  unfold step dispatchGrowOrNoop
  simp only [Tape.read]
  rw [dif_neg (by omega)]
  simp only [Nat.add_sub_cancel_left, Fin.eta]
  cases (m_blank.transition qz τ.head).nextState <;> rfl

/-- Multi-step correspondence: while `m_blank` stays running, the dispatcher mirrors it. -/
theorem steps_dispatchGON_match {k : Nat} (m_blank : TM k) (c : Config k) (j : Nat)
    (h : ∀ i ≤ j, ∃ q, (steps m_blank c i).state = MachineState.running q) :
    steps (dispatchGrowOrNoop m_blank) ⟨liftB c.state, c.tape⟩ j
      = ⟨liftB (steps m_blank c j).state, (steps m_blank c j).tape⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have ih' := ih (fun i hi => h i (Nat.le_succ_of_le hi))
      obtain ⟨q_j, hq_j⟩ := h j (Nat.le_succ j)
      show step (dispatchGrowOrNoop m_blank)
          (steps (dispatchGrowOrNoop m_blank) ⟨liftB c.state, c.tape⟩ j) = _
      rw [ih', hq_j]
      show step (dispatchGrowOrNoop m_blank)
          ⟨MachineState.running ⟨1 + q_j.val, by have := q_j.isLt; omega⟩, (steps m_blank c j).tape⟩ = _
      rw [step_dispatchGON_region m_blank q_j (steps m_blank c j).tape]
      have hstep : steps m_blank c (j + 1) = step m_blank (steps m_blank c j) := rfl
      rw [hstep]
      have : step m_blank (steps m_blank c j)
          = { state := (m_blank.transition q_j (steps m_blank c j).tape.read).nextState,
              tape := applyMove ((steps m_blank c j).tape.write
                        (m_blank.transition q_j (steps m_blank c j).tape.read).write)
                        (m_blank.transition q_j (steps m_blank c j).tape.read).move } := by
        unfold step; rw [hq_j]
      rw [this]
      cases (m_blank.transition q_j (steps m_blank c j).tape.read).nextState <;> rfl

/-- **`dispatchGrowOrNoop` transport (blank branch).** Reading `blank`, the dispatcher runs
    `m_blank` to the same accepting tape. -/
theorem dispatchGON_blank_run {k : Nat} (m_blank : TM k) (t tout : Tape)
    (hread : t.read = Symbol.blank) (hrun : RunTo m_blank t tout) :
    RunTo (dispatchGrowOrNoop m_blank) t tout := by
  obtain ⟨N, hhalt, hrunning⟩ := hrun
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hhalt; simp at hhalt
    | succ j => exact ⟨j, rfl⟩
  have hstart : steps (dispatchGrowOrNoop m_blank) ⟨MachineState.running (dispatchGrowOrNoop m_blank).start, t⟩ 1
      = ⟨liftB (MachineState.running m_blank.start : MachineState k), t⟩ := by
    show step (dispatchGrowOrNoop m_blank) ⟨MachineState.running ⟨0, by omega⟩, t⟩ = _
    rw [step_dispatchGON_blank m_blank t hread]; rfl
  obtain ⟨qj, hqj⟩ := hrunning j (by omega)
  have hsm : step m_blank (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j)
      = { state := (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).nextState,
          tape := applyMove ((steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.write
                    (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).write)
                    (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).move } := by
    unfold step; rw [hqj]
  have hlast : step m_blank (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j)
      = ⟨MachineState.halted HaltState.accept, tout⟩ := hhalt
  have hns : (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).nextState
      = MachineState.halted HaltState.accept := by
    have := congrArg Config.state hlast; rw [hsm] at this; exact this
  have htp : applyMove ((steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.write
      (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).write)
      (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).move = tout := by
    have := congrArg Config.tape hlast; rw [hsm] at this; exact this
  refine ⟨j + 2, ?_, ?_⟩
  · rw [show j + 2 = 1 + (j + 1) from by omega, steps_add, hstart, steps_succ,
        steps_dispatchGON_match m_blank ⟨MachineState.running m_blank.start, t⟩ j
          (fun i hi => hrunning i (by omega)), hqj]
    show step (dispatchGrowOrNoop m_blank)
        ⟨MachineState.running ⟨1 + qj.val, by have := qj.isLt; omega⟩,
         (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape⟩ = _
    rw [step_dispatchGON_region m_blank qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape, hns, htp]
  · intro i hi
    rcases i with _ | i
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · rw [show i + 1 = 1 + i from by omega, steps_add, hstart,
          steps_dispatchGON_match m_blank ⟨MachineState.running m_blank.start, t⟩ i
            (fun i' hi' => hrunning i' (by omega))]
      obtain ⟨qi, hqi⟩ := hrunning i (by omega)
      rw [hqi]
      exact ⟨⟨1 + qi.val, by have := qi.isLt; omega⟩, rfl⟩

/-- `dispatchGON_blank_run` as a `RunBounded` (bound `B + 1`). -/
theorem dispatchGON_blank_runBounded {k : Nat} (m_blank : TM k) (t tout : Tape) (B : Nat)
    (hread : t.read = Symbol.blank) (hrun : RunBounded m_blank t tout B) :
    RunBounded (dispatchGrowOrNoop m_blank) t tout (B + 1) := by
  obtain ⟨N, hNB, hhalt, hrunning⟩ := hrun
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hhalt; simp at hhalt
    | succ j => exact ⟨j, rfl⟩
  have hstart : steps (dispatchGrowOrNoop m_blank) ⟨MachineState.running (dispatchGrowOrNoop m_blank).start, t⟩ 1
      = ⟨liftB (MachineState.running m_blank.start : MachineState k), t⟩ := by
    show step (dispatchGrowOrNoop m_blank) ⟨MachineState.running ⟨0, by omega⟩, t⟩ = _
    rw [step_dispatchGON_blank m_blank t hread]; rfl
  obtain ⟨qj, hqj⟩ := hrunning j (by omega)
  have hsm : step m_blank (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j)
      = { state := (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).nextState,
          tape := applyMove ((steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.write
                    (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).write)
                    (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).move } := by
    unfold step; rw [hqj]
  have hlast : step m_blank (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j)
      = ⟨MachineState.halted HaltState.accept, tout⟩ := hhalt
  have hns : (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).nextState
      = MachineState.halted HaltState.accept := by
    have := congrArg Config.state hlast; rw [hsm] at this; exact this
  have htp : applyMove ((steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.write
      (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).write)
      (m_blank.transition qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape.read).move = tout := by
    have := congrArg Config.tape hlast; rw [hsm] at this; exact this
  refine ⟨j + 2, by omega, ?_, ?_⟩
  · rw [show j + 2 = 1 + (j + 1) from by omega, steps_add, hstart, steps_succ,
        steps_dispatchGON_match m_blank ⟨MachineState.running m_blank.start, t⟩ j
          (fun i hi => hrunning i (by omega)), hqj]
    show step (dispatchGrowOrNoop m_blank)
        ⟨MachineState.running ⟨1 + qj.val, by have := qj.isLt; omega⟩,
         (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape⟩ = _
    rw [step_dispatchGON_region m_blank qj (steps m_blank ⟨MachineState.running m_blank.start, t⟩ j).tape, hns, htp]
  · intro i hi
    rcases i with _ | i
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · rw [show i + 1 = 1 + i from by omega, steps_add, hstart,
          steps_dispatchGON_match m_blank ⟨MachineState.running m_blank.start, t⟩ i
            (fun i' hi' => hrunning i' (by omega))]
      obtain ⟨qi, hqi⟩ := hrunning i (by omega)
      rw [hqi]
      exact ⟨⟨1 + qi.val, by have := qi.isLt; omega⟩, rfl⟩

/-- **`growHead`** — materialises a blank head-code for the empty-input (`x=[]`) layout, NO-OP on
    nonempty (the cell after the head-mark is then a code bit). `seq moveRightOnce` peeks the cell
    after the head-mark; `dispatchGrowOrNoop` grows on `blank` (empty), moves back on a bit. -/
def growHead := seq moveRightOnce (dispatchGrowOrNoop (seq moveLeftOnce growInsert))

/-- **`growHead` on the empty layout** (`cm` non-blank, non-mark): materialises the `[zero,one]`
    head-code (with the TapeEquiv-clean trailing blank). -/
theorem growHead_run_empty (cm : List Symbol)
    (hcmb : ∀ s ∈ cm, s ≠ Symbol.blank) (hcmm : ∀ s ∈ cm, s ≠ Symbol.mark) :
    RunTo growHead ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩ := by
  have s1 : RunTo moveRightOnce ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      rwa [show (⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩ : Tape).moveRight
          = ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩ from by simp [Tape.moveRight]] at this)
  have hml : RunTo moveLeftOnce ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩ :=
    RunTo.ofStep moveLeftOnce (by
      have := step_moveLeftOnce ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩
      rwa [show (⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩ : Tape).moveLeft
          = ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩ from by simp [Tape.moveLeft]] at this)
  have hgrow : RunTo (seq moveLeftOnce growInsert) ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩ :=
    RunTo.seq hml (growInsert_run cm hcmb hcmm)
  exact RunTo.seq s1
    (dispatchGON_blank_run (seq moveLeftOnce growInsert) _ _ (by show Symbol.blank = Symbol.blank; rfl) hgrow)

/-- **`growHead` on a nonempty layout** — identity (NO-OP): the cell after the head-mark is a code
    bit `c0 ∈ {zero,one}`, so `growHead` just peeks and steps back. -/
theorem growHead_run_nonempty (c0 : Symbol) (rest : List Symbol)
    (hc0 : c0 = Symbol.zero ∨ c0 = Symbol.one) :
    RunTo growHead ⟨[], Symbol.mark, c0 :: rest⟩ ⟨[], Symbol.mark, c0 :: rest⟩ := by
  have s1 : RunTo moveRightOnce ⟨[], Symbol.mark, c0 :: rest⟩ ⟨[Symbol.mark], c0, rest⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.mark, c0 :: rest⟩
      rwa [show (⟨[], Symbol.mark, c0 :: rest⟩ : Tape).moveRight = ⟨[Symbol.mark], c0, rest⟩
          from by simp [Tape.moveRight]] at this)
  refine RunTo.seq s1 (RunTo.ofStep (dispatchGrowOrNoop (seq moveLeftOnce growInsert)) ?_)
  rcases hc0 with rfl | rfl
  · show step (dispatchGrowOrNoop (seq moveLeftOnce growInsert))
        ⟨MachineState.running ⟨0, by omega⟩, ⟨[Symbol.mark], Symbol.zero, rest⟩⟩
        = ⟨MachineState.halted HaltState.accept, ⟨[], Symbol.mark, Symbol.zero :: rest⟩⟩
    unfold step dispatchGrowOrNoop
    simp [Tape.read, Tape.write, applyMove, Tape.moveLeft]
  · show step (dispatchGrowOrNoop (seq moveLeftOnce growInsert))
        ⟨MachineState.running ⟨0, by omega⟩, ⟨[Symbol.mark], Symbol.one, rest⟩⟩
        = ⟨MachineState.halted HaltState.accept, ⟨[], Symbol.mark, Symbol.one :: rest⟩⟩
    unfold step dispatchGrowOrNoop
    simp [Tape.read, Tape.write, applyMove, Tape.moveLeft]

/-- `growHead_run_empty` as a `RunBounded` (`8|cm| + 49`). -/
theorem growHead_runBounded_empty (cm : List Symbol)
    (hcmb : ∀ s ∈ cm, s ≠ Symbol.blank) (hcmm : ∀ s ∈ cm, s ≠ Symbol.mark) :
    RunBounded growHead ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩
      (8 * cm.length + 49) := by
  have s1 : RunBounded moveRightOnce ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
      ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩ 1 := by
    have h := moveRightOnce_runBounded ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩
    rwa [show (⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩ : Tape).moveRight
        = ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩ from by simp [Tape.moveRight]] at h
  have hml : RunBounded moveLeftOnce ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩ 1 := by
    have h := moveLeftOnce_runBounded ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩
    rwa [show (⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩ : Tape).moveLeft
        = ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cm⟩ from by simp [Tape.moveLeft]] at h
  have hgrow : RunBounded (seq moveLeftOnce growInsert) ⟨[Symbol.mark], Symbol.blank, Symbol.blank :: cm⟩
      ⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cm ++ [Symbol.blank])⟩
      (8 * cm.length + 47) :=
    runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ hml (growInsert_runBounded cm hcmb hcmm))
  refine runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ s1
    (dispatchGON_blank_runBounded (seq moveLeftOnce growInsert) _ _ (8 * cm.length + 47) (by rfl) hgrow))

/-- `growHead_run_nonempty` as a `RunBounded` (`2` steps — the no-op: peek a code bit, step back). -/
theorem growHead_runBounded_nonempty (c0 : Symbol) (rest : List Symbol)
    (hc0 : c0 = Symbol.zero ∨ c0 = Symbol.one) :
    RunBounded growHead ⟨[], Symbol.mark, c0 :: rest⟩ ⟨[], Symbol.mark, c0 :: rest⟩ 2 := by
  have s1 : RunBounded moveRightOnce ⟨[], Symbol.mark, c0 :: rest⟩ ⟨[Symbol.mark], c0, rest⟩ 1 := by
    have h := moveRightOnce_runBounded ⟨[], Symbol.mark, c0 :: rest⟩
    rwa [show (⟨[], Symbol.mark, c0 :: rest⟩ : Tape).moveRight = ⟨[Symbol.mark], c0, rest⟩
        from by simp [Tape.moveRight]] at h
  have s2 : RunBounded (dispatchGrowOrNoop (seq moveLeftOnce growInsert))
      ⟨[Symbol.mark], c0, rest⟩ ⟨[], Symbol.mark, c0 :: rest⟩ 1 := by
    refine runBounded_of_step (dispatchGrowOrNoop (seq moveLeftOnce growInsert)) _ _ 1 ?_ (Nat.le_refl 1)
    rcases hc0 with rfl | rfl
    · show step (dispatchGrowOrNoop (seq moveLeftOnce growInsert))
          ⟨MachineState.running ⟨0, by omega⟩, ⟨[Symbol.mark], Symbol.zero, rest⟩⟩
          = ⟨MachineState.halted HaltState.accept, ⟨[], Symbol.mark, Symbol.zero :: rest⟩⟩
      unfold step dispatchGrowOrNoop
      simp [Tape.read, Tape.write, applyMove, Tape.moveLeft]
    · show step (dispatchGrowOrNoop (seq moveLeftOnce growInsert))
          ⟨MachineState.running ⟨0, by omega⟩, ⟨[Symbol.mark], Symbol.one, rest⟩⟩
          = ⟨MachineState.halted HaltState.accept, ⟨[], Symbol.mark, Symbol.one :: rest⟩⟩
      unfold step dispatchGrowOrNoop
      simp [Tape.read, Tape.write, applyMove, Tape.moveLeft]
  exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ s1 s2)

-- ============================================================================
-- verifierRT2g — verifierRT2 with the growHead head-materialisation gadget.
-- NO-OP on nonempty (so behaves exactly like verifierRT2); on empty it grows a
-- blank head-code, making the work tape symmetric so the driver loop halts.
-- ============================================================================

/-- **`verifierRT2g`** — `verifierRT2` (Resolve) with `growHead` spliced between `markedDecode` and
    `certPad2`. (Defined here, not in Resolve, because `growHead` lives in this file.) -/
def verifierRT2g (ntm : EffNTM n) (D : Nat) :=
  seq (seq markedDecode (seq growHead (seq certPad2 (seq runtimePad (setupQ ntm.start)))))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark)

/-- Acceptance of `seq A loop` depends only on the config the prefix reaches: if two prefixes
    `A`, `B` both `RunTo` the same config `C` from `t`, then `seq A loop` accepts `t` iff
    `seq B loop` does. (Used to transport `verifierRT2`'s iff onto `verifierRT2g` on nonempty
    inputs, where `growHead` is a no-op so both prefixes reach the same loop-start config.) -/
theorem accept_seq_of_runTo_eq {nnA nnB mm : Nat} (A : TM nnA) (B : TM nnB) (loop : TM mm) (t C : Tape)
    (hA : RunTo A t C) (hB : RunTo B t C) :
    (∃ K, (steps (seq A loop) ⟨MachineState.running (seq A loop).start, t⟩ K).state
        = MachineState.halted HaltState.accept)
    ↔ (∃ K, (steps (seq B loop) ⟨MachineState.running (seq B loop).start, t⟩ K).state
        = MachineState.halted HaltState.accept) := by
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨k', hk'⟩ := seq_accept_decompose A loop t C hA hK
    exact seq_accept_compose B loop t C hB hk'
  · rintro ⟨K, hK⟩
    obtain ⟨k', hk'⟩ := seq_accept_decompose B loop t C hB hK
    exact seq_accept_compose A loop t C hA hk'

/-- **`decodeRuntimePadSetup2g_run` (nonempty)** — `markedDecode·growHead·certPad2·runtimePad·setupQ`
    reaches the SAME loop-start config as `decodeRuntimePadSetup2_run` (Resolve), because `growHead`
    is a NO-OP on the nonempty layout (the cell after the head-mark is the first code bit). -/
theorem decodeRuntimePadSetup2g_run (ntm : EffNTM n) (b : Bit) (bs cert : BitString) :
    RunTo (seq markedDecode (seq growHead (seq certPad2 (seq runtimePad (setupQ ntm.start)))))
      (initTape (encodeSD (b :: bs) cert))
      (cfgTapeOf ntm.start
        (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)) := by
  -- growHead is a no-op at the layout config; insert it between markedDecode and the rest chain.
  have hlay_in : layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)
      = ⟨[], Symbol.mark, (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
          ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩ := by
    unfold layoutTape2; simp [initTape, List.append_assoc]
  have hnoop : RunTo growHead (layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol))
      (layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)) := by
    rw [hlay_in]
    have hsplit : (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
          ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol
        = bitToSymbol b :: ([bitToSymbol b] ++ (bs.map bitToSymbol).flatMap code
            ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol) := by
      cases b <;> simp [code, bitToSymbol]
    rw [hsplit]
    exact growHead_run_nonempty (bitToSymbol b) _ (by cases b <;> simp [bitToSymbol])
  -- The rest chain `certPad2·runtimePad·setupQ` from the layout to the loop-start config is exactly
  -- the tail of `decodeRuntimePadSetup2_run`; re-derive it here so we can splice in `hnoop`.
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
  have hmapb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hmapm : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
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
  have hpad2 := certPad2_run (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol) hcodesb hcodesm hmapb hmapm
  have hpad := runtimePad_run' (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) Symbol.zero Symbol.zero
    (cert.map bitToSymbol).reverse hcodesne hcodesb hcodesm hcr hcertb hcertbit
  rw [← hM] at hpad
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
  exact RunTo.seq (decodeToLayout b bs cert)
    (RunTo.seq hnoop (RunTo.seq (hlay_in ▸ hpad2) (RunTo.seq hpad hsetup)))

/-- **`verifierRT2g` accepts a valid nonempty encoding iff `verifierRT2` does** — both prefixes
    reach the same loop-start config (`growHead` no-op), so acceptance is identical. -/
theorem verifierRT2g_accepts_iff_nonempty (ntm : EffNTM n) (D : Nat) (b : Bit) (bs cert : BitString) :
    accepts (verifierRT2g ntm D) (encodeSD (b :: bs) cert)
      ↔ accepts (verifierRT2 ntm D) (encodeSD (b :: bs) cert) :=
  accept_seq_of_runTo_eq _ _ (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (initTape (encodeSD (b :: bs) cert)) _
    (decodeRuntimePadSetup2g_run ntm b bs cert) (decodeRuntimePadSetup2_run ntm b bs cert)

/-- **`decodeRuntimePadSetup2_empty_runBounded`** — the empty-input (`x = []`) analogue of
    `decodeRuntimePadSetup2_runBounded`, now buildable because the runtimePad chain accepts empty
    `codes`. The pre-loop chain `markedDecode·certPad2·runtimePad·setupQ` runs on `encodeSD [] cert`
    (`markedDecode` yields `codes = []` since `([] : BitString).map.flatMap encCell = []`) and
    produces the loop-start config.

    **NOTE THE ASYMMETRY (the remaining obstacle for `hempty`).** With no input bit to serve as the
    NTM head, `setupQ` peels the head code from the *right* pad (`padCodesL m = code blank ++
    padCodesL (m-1)`, `m = |cert|+2`), so the NTM work tape ends with `m` blank cells on the LEFT
    but only `m-1` on the RIGHT. The driver loop (`driverLoop_haltsIn_gen`) needs
    `is.length ≤ right.length`; for the all-zeros cert `is.length = m > m-1`, exactly one short.
    For a NONEMPTY input the real head bit fills this role and both sides get `m` — so the boundary
    is precisely empty-vs-nonempty. Closing `hempty` therefore needs a head-materialisation grow
    gadget (handoff route (a)) or a driver-loop bound that tracks actual head excursion, NOT just
    this pre-loop chain. -/
theorem decodeRuntimePadSetup2_empty_runBounded (ntm : EffNTM n) (cert : BitString) :
    RunBounded (seq markedDecode (seq certPad2 (seq runtimePad (setupQ ntm.start))))
      (initTape (encodeSD [] cert))
      (cfgTape ntm.start
        (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length)
        Symbol.blank
        (padCodesL ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length - 1))
        0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank))
      (10 + ((2 * cert.length + 14)
        + ((17 * (cert.length + 2) + ((cert.length + 2) + 1) * (4 * (cert.length + 2) + 19)
            + (cert.length + 2) * (28 * (cert.length + 2) + 77) + 110)
        + (2 * (cert.length + 2) + 3 * n + 8)))) := by
  have hmapb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hmapm : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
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
  have hnil : ∀ s ∈ ([] : List Symbol), s ≠ Symbol.blank := by simp
  have hnilm : ∀ s ∈ ([] : List Symbol), s ≠ Symbol.mark := by simp
  -- stage RunBoundeds with codes = []
  have h1 := markedDecode_decodeSD_runBounded [] cert
  have h2 := certPad2_runBounded ([] : List Symbol) (cert.map bitToSymbol) hnil hnilm hmapb hmapm
  have h3 := runtimePad_run'_runBounded ([] : List Symbol)
    (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) Symbol.zero Symbol.zero
    (cert.map bitToSymbol).reverse hnil hnilm hcr hcertb hcertbit
  -- head-code split: padCodesL m = code blank ++ padCodesL (m-1)  (m = |cert.map ++ [0,0]| ≥ 2)
  have hm1 : (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length
      = ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length - 1) + 1 := by
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega
  have hsplit : (([] : List Symbol) ++ padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length)
      = Symbol.zero :: Symbol.one
          :: padCodesL ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length - 1) := by
    have h := padCodesL_succ ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length - 1)
    rw [← hm1] at h
    rw [List.nil_append]; exact h
  rw [hsplit] at h3
  have h4 := setupQ_runBounded (n := n) ntm.start
    (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length)
    (padCodesL ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length - 1))
    ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
      List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)
    Symbol.blank (padCodesL_ne_blank _)
  have hcert'len : (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length = cert.length + 2 := by
    rw [List.length_append, List.length_map]; rfl
  have hmaplen : (cert.map bitToSymbol).length = cert.length := List.length_map ..
  have hpadlen : (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length).length
      = 2 * (cert.length + 2) := by rw [padCodesL_length, hcert'len]
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ h1
    (seq_runBounded_compose _ _ _ _ _ _ _ h2 (seq_runBounded_compose _ _ _ _ _ _ _ h3 h4)))
  rw [hpadlen, hcert'len, hmaplen]
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
  omega

-- ============================================================================
-- B_loop foundation — the driver-body `applyTr` stack (constant-step leaves).
--
-- swapMark{Right,Left} (3) → moveMark{Right,Left}Code (6) → writePairAtHead (4)
-- → moveMark (≤6) → applyTr (≤10). All independent of tape length. Built atop
-- the committed `_run` lemmas via `runBounded_of_run_halted` (computing the exact
-- halt step). These are the leaves of `driverLoopBody` (the `B_loop` body).
-- ============================================================================

/-- `swapMarkRight` as a `RunBounded` (3 steps). -/
theorem swapMarkRight_runBounded (L rest : List Symbol) (X : Symbol) :
    RunBounded swapMarkRight ⟨L, Symbol.mark, X :: rest⟩ ⟨X :: L, Symbol.mark, rest⟩ 3 := by
  refine runBounded_of_run_halted swapMarkRight _ _ 3 (swapMarkRight_run L rest X) ?_
  have e0 : step swapMarkRight ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.mark, X :: rest⟩⟩
      = ⟨MachineState.running ⟨1, by omega⟩, ⟨Symbol.mark :: L, X, rest⟩⟩ := by
    simp [step, swapMarkRight, Tape.read, Tape.write, applyMove, Tape.moveRight]
  show (step swapMarkRight (step swapMarkRight (step swapMarkRight
      ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.mark, X :: rest⟩⟩))).state = _
  rw [e0]
  cases X <;> simp [step, swapMarkRight, Tape.read, Tape.write, applyMove, Tape.moveLeft, Tape.moveRight]

/-- `swapMarkLeft` as a `RunBounded` (3 steps). -/
theorem swapMarkLeft_runBounded (L rest : List Symbol) (Y : Symbol) :
    RunBounded swapMarkLeft ⟨Y :: L, Symbol.mark, rest⟩ ⟨L, Symbol.mark, Y :: rest⟩ 3 := by
  refine runBounded_of_run_halted swapMarkLeft _ _ 3 (swapMarkLeft_run L rest Y) ?_
  have e0 : step swapMarkLeft ⟨MachineState.running ⟨0, by omega⟩, ⟨Y :: L, Symbol.mark, rest⟩⟩
      = ⟨MachineState.running ⟨1, by omega⟩, ⟨L, Y, Symbol.mark :: rest⟩⟩ := by
    simp [step, swapMarkLeft, Tape.read, Tape.write, applyMove, Tape.moveLeft]
  show (step swapMarkLeft (step swapMarkLeft (step swapMarkLeft
      ⟨MachineState.running ⟨0, by omega⟩, ⟨Y :: L, Symbol.mark, rest⟩⟩))).state = _
  rw [e0]
  cases Y <;> simp [step, swapMarkLeft, Tape.read, Tape.write, applyMove, Tape.moveLeft, Tape.moveRight]

/-- `moveMarkRightCode` as a `RunBounded` (6 steps). -/
theorem moveMarkRightCode_runBounded (L rest : List Symbol) (a b : Symbol) :
    RunBounded moveMarkRightCode ⟨L, Symbol.mark, a :: b :: rest⟩ ⟨b :: a :: L, Symbol.mark, rest⟩ 6 :=
  runBounded_mono (by omega)
    (seq_runBounded_compose _ _ _ _ _ _ _ (swapMarkRight_runBounded L (b :: rest) a)
      (swapMarkRight_runBounded (a :: L) rest b))

/-- `moveMarkLeftCode` as a `RunBounded` (6 steps). -/
theorem moveMarkLeftCode_runBounded (L rest : List Symbol) (a b : Symbol) :
    RunBounded moveMarkLeftCode ⟨a :: b :: L, Symbol.mark, rest⟩ ⟨L, Symbol.mark, b :: a :: rest⟩ 6 :=
  runBounded_mono (by omega)
    (seq_runBounded_compose _ _ _ _ _ _ _ (swapMarkLeft_runBounded (b :: L) rest a)
      (swapMarkLeft_runBounded L (a :: rest) b))

/-- `writePairAtHead` as a `RunBounded` (4 steps). -/
theorem writePairAtHead_runBounded (L rest : List Symbol) (x y c0 c1 : Symbol) :
    RunBounded (writePairAtHead x y) ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨L, Symbol.mark, x :: y :: rest⟩ 4 := by
  have m1 : RunBounded moveRightOnce ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨Symbol.mark :: L, c0, c1 :: rest⟩ 1 := by
    have h := moveRightOnce_runBounded ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
    rwa [show (⟨L, Symbol.mark, c0 :: c1 :: rest⟩ : Tape).moveRight = ⟨Symbol.mark :: L, c0, c1 :: rest⟩
      from by simp [Tape.moveRight]] at h
  have w1 : RunBounded (writeAndHalt x Direction.right) ⟨Symbol.mark :: L, c0, c1 :: rest⟩
      ⟨x :: Symbol.mark :: L, c1, rest⟩ 1 := by
    have h := writeAndHalt_runBounded x Direction.right ⟨Symbol.mark :: L, c0, c1 :: rest⟩
    rwa [show applyMove ((⟨Symbol.mark :: L, c0, c1 :: rest⟩ : Tape).write x) Direction.right
      = ⟨x :: Symbol.mark :: L, c1, rest⟩ from by simp [Tape.write, applyMove, Tape.moveRight]] at h
  have w2 : RunBounded (writeAndHalt y Direction.left) ⟨x :: Symbol.mark :: L, c1, rest⟩
      ⟨Symbol.mark :: L, x, y :: rest⟩ 1 := by
    have h := writeAndHalt_runBounded y Direction.left ⟨x :: Symbol.mark :: L, c1, rest⟩
    rwa [show applyMove ((⟨x :: Symbol.mark :: L, c1, rest⟩ : Tape).write y) Direction.left
      = ⟨Symbol.mark :: L, x, y :: rest⟩ from by simp [Tape.write, applyMove, Tape.moveLeft]] at h
  have m2 : RunBounded moveLeftOnce ⟨Symbol.mark :: L, x, y :: rest⟩ ⟨L, Symbol.mark, x :: y :: rest⟩ 1 := by
    have h := moveLeftOnce_runBounded ⟨Symbol.mark :: L, x, y :: rest⟩
    rwa [show (⟨Symbol.mark :: L, x, y :: rest⟩ : Tape).moveLeft = ⟨L, Symbol.mark, x :: y :: rest⟩
      from by simp [Tape.moveLeft]] at h
  exact runBounded_mono (by omega)
    (seq_runBounded_compose _ _ _ _ _ _ _ m1 (seq_runBounded_compose _ _ _ _ _ _ _ w1
      (seq_runBounded_compose _ _ _ _ _ _ _ w2 m2)))

/-- `moveMark right` as a `RunBounded` (6 steps). -/
theorem moveMark_right_runBounded (L rest : List Symbol) (a b : Symbol) :
    RunBounded (moveMark Direction.right) ⟨L, Symbol.mark, a :: b :: rest⟩
      ⟨b :: a :: L, Symbol.mark, rest⟩ 6 :=
  moveMarkRightCode_runBounded L rest a b

/-- `moveMark left` as a `RunBounded` (6 steps). -/
theorem moveMark_left_runBounded (L rest : List Symbol) (a b : Symbol) :
    RunBounded (moveMark Direction.left) ⟨a :: b :: L, Symbol.mark, rest⟩
      ⟨L, Symbol.mark, b :: a :: rest⟩ 6 :=
  moveMarkLeftCode_runBounded L rest a b

/-- `moveMark stay` as a `RunBounded` (1 step). -/
theorem moveMark_stay_runBounded (t : Tape) : RunBounded (moveMark Direction.stay) t t 1 :=
  idTMn_runBounded 11 t

/-- `applyTr` for a `stay` transition as a `RunBounded` (5 steps). -/
theorem applyTr_stay_runBounded (L rest : List Symbol) (tr : Transition n)
    (hm : tr.move = Direction.stay) (c0 c1 : Symbol) :
    RunBounded (applyTr tr) ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨L, Symbol.mark, (code2 tr.write).1 :: (code2 tr.write).2 :: rest⟩ 5 := by
  unfold applyTr; rw [hm]
  exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _
    (writePairAtHead_runBounded L rest (code2 tr.write).1 (code2 tr.write).2 c0 c1)
    (moveMark_stay_runBounded _))

/-- `applyTr` for a `right` transition as a `RunBounded` (10 steps). -/
theorem applyTr_right_runBounded (L rest : List Symbol) (tr : Transition n)
    (hm : tr.move = Direction.right) (c0 c1 : Symbol) :
    RunBounded (applyTr tr) ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨(code2 tr.write).2 :: (code2 tr.write).1 :: L, Symbol.mark, rest⟩ 10 := by
  unfold applyTr; rw [hm]
  exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _
    (writePairAtHead_runBounded L rest (code2 tr.write).1 (code2 tr.write).2 c0 c1)
    (moveMark_right_runBounded L rest (code2 tr.write).1 (code2 tr.write).2))

/-- `applyTr` for a `left` transition as a `RunBounded` (10 steps). -/
theorem applyTr_left_runBounded (L rest : List Symbol) (tr : Transition n)
    (hm : tr.move = Direction.left) (a b c0 c1 : Symbol) :
    RunBounded (applyTr tr) ⟨a :: b :: L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨L, Symbol.mark, b :: a :: (code2 tr.write).1 :: (code2 tr.write).2 :: rest⟩ 10 := by
  unfold applyTr; rw [hm]
  exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _
    (writePairAtHead_runBounded (a :: b :: L) rest (code2 tr.write).1 (code2 tr.write).2 c0 c1)
    (moveMark_left_runBounded L ((code2 tr.write).1 :: (code2 tr.write).2 :: rest) a b))

/-- `contApply` as a `RunBounded` (`|pre| + Bapply + 3`): erase the index `0`, walk home to
    the flag (`O(|pre|)`), then apply (the caller-supplied `applyTr` bound `Bapply`). -/
theorem contApply_runBounded (tr : Transition n) (pre rest more : List Symbol) (tout : Tape) (Bapply : Nat)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (happly : RunBounded (applyTr tr)
        ⟨rest, Symbol.mark, pre.reverse ++ Symbol.blank :: more⟩ tout Bapply) :
    RunBounded (contApply tr) ⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩ tout
      (pre.length + Bapply + 3) := by
  have herase : RunBounded (writeAndHalt Symbol.blank Direction.stay)
      ⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩
      ⟨pre ++ Symbol.mark :: rest, Symbol.blank, more⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.blank Direction.stay ⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩
    rwa [show applyMove ((⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩ : Tape).write Symbol.blank) Direction.stay
      = ⟨pre ++ Symbol.mark :: rest, Symbol.blank, more⟩ from by simp [Tape.write, applyMove]] at h
  have hwalk : RunBounded walkLeftToMark
      ⟨pre ++ Symbol.mark :: rest, Symbol.blank, more⟩
      ⟨rest, Symbol.mark, pre.reverse ++ Symbol.blank :: more⟩ (pre.length + 2) :=
    walkLeftToMark_runBounded pre more Symbol.blank rest (by decide) hpre (Nat.le_refl _)
  exact runBounded_mono (by omega)
    (seq_runBounded_compose _ _ _ _ _ _ _ herase (seq_runBounded_compose _ _ _ _ _ _ _ hwalk happly))

/-- `clearToZeroUntilBlank` as a `RunBounded` (`|prefix_| + 2`). -/
theorem clearToZeroUntilBlank_runBounded (L prefix_ rest : List Symbol) (h : Symbol)
    (hh : h ≠ Symbol.blank) (hpre : ∀ s ∈ prefix_, s ≠ Symbol.blank) :
    RunBounded clearToZeroUntilBlank ⟨L, h, prefix_ ++ Symbol.blank :: rest⟩
      ⟨List.replicate (prefix_.length + 1) Symbol.zero ++ L, Symbol.blank, rest⟩ (prefix_.length + 2) :=
  runBounded_of_parts clearToZeroUntilBlank _ (prefix_.length + 2) _ (prefix_.length + 2)
    (congrArg Config.state (ctz_config prefix_ L rest h hh hpre))
    (congrArg Config.tape (ctz_config prefix_ L rest h hh hpre))
    (fun i hi => ⟨⟨0, by omega⟩, ctz_running prefix_ L rest h i hh hpre hi⟩)
    (Nat.le_refl _)

/-- `writeThermo` as a `RunBounded` (`|oldRegion| + 2`): write `1^q'` then zero to the
    delimiter. -/
theorem writeThermo_runBounded (q' : Nat) (L oldRegion rest : List Symbol)
    (hq : q' ≤ oldRegion.length)
    (hnb : ∀ s ∈ oldRegion.drop q', s ≠ Symbol.blank)
    (hne : oldRegion.drop q' ≠ []) :
    RunBounded (writeThermo q') (headAt L (oldRegion ++ Symbol.blank :: rest))
      ⟨List.replicate (oldRegion.drop q').length Symbol.zero
          ++ List.replicate q' Symbol.one ++ L, Symbol.blank, rest⟩ (oldRegion.length + 2) := by
  obtain ⟨d0, ds, hd⟩ := List.exists_cons_of_ne_nil hne
  have hw := writeOnes_runBounded q' L (oldRegion ++ Symbol.blank :: rest)
    (by rw [List.length_append]; omega)
  rw [List.drop_append_of_le_length hq, hd] at hw
  have hc := clearToZeroUntilBlank_runBounded (List.replicate q' Symbol.one ++ L) ds rest d0
    (hnb d0 (by rw [hd]; exact List.mem_cons_self ..))
    (fun s hs => hnb s (by rw [hd]; exact List.mem_cons_of_mem d0 hs))
  rw [show (oldRegion.drop q').length = ds.length + 1 from by rw [hd]; simp, List.append_assoc]
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ hw hc)
  have : ds.length + 1 = (oldRegion.drop q').length := by rw [hd]; simp
  have hdroplen : (oldRegion.drop q').length = oldRegion.length - q' := List.length_drop ..
  omega

/-- `qWrite` as a `RunBounded` (`|ntmLeftCodes| + 2|qr| + 8`): navigate back to the q-region
    and rewrite the thermometer for `q'`. -/
theorem qWrite_runBounded (q' : Nat) (ntmLeftCodes qr R : List Symbol)
    (hnlc : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank)
    (hqrne : qr ≠ []) (hq : q' ≤ qr.length) (hdrop : qr.drop q' ≠ []) :
    RunBounded (qWrite q')
      ⟨ntmLeftCodes ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark, R⟩
      ⟨List.replicate (qr.drop q').length Symbol.zero ++ List.replicate q' Symbol.one
          ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
      (ntmLeftCodes.length + 2 * qr.length + 8) := by
  obtain ⟨e0, es, hqrev⟩ := List.exists_cons_of_ne_nil
    (show qr.reverse ≠ [] by simp [hqrne])
  obtain ⟨c0, cs, hqrc⟩ := List.exists_cons_of_ne_nil hqrne
  have he0 : e0 ≠ Symbol.blank := hqr e0 (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_self ..)
  have hes : ∀ s ∈ es, s ≠ Symbol.blank :=
    fun s hs => hqr s (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_of_mem e0 hs)
  have hqr_eq : es.reverse ++ [e0] = qr := by
    rw [← List.reverse_cons, ← hqrev, List.reverse_reverse]
  have heslen : es.length + 1 = qr.length := by
    have := congrArg List.length hqrev; rw [List.length_reverse] at this; simp at this; omega
  -- s1: qReturn (walkLeftToBlank over ntmLeftCodes)
  have s1 : RunBounded walkLeftToBlank
      ⟨ntmLeftCodes ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark, R⟩
      ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
      (ntmLeftCodes.length + 2) :=
    walkLeftToBlank_interior_runBounded ntmLeftCodes (qr.reverse ++ [Symbol.blank]) R Symbol.mark
      (by decide) hnlc (Nat.le_refl _)
  -- s2: move left into the region
  have s2 : RunBounded moveLeftOnce
      ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩ 1 := by
    rw [hqrev]
    have h := moveLeftOnce_runBounded ⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank,
        ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
    rwa [show (⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank,
          ntmLeftCodes.reverse ++ Symbol.mark :: R⟩ : Tape).moveLeft
        = ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
        from by simp [Tape.moveLeft]] at h
  -- s3: walk to the region's left boundary
  have s3 : RunBounded walkLeftToBlank
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      (es.length + 2) := by
    have h := walkLeftToBlank_interior_runBounded es []
      (Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)) e0 he0 hes (Nat.le_refl _)
    rw [show es.reverse ++ e0 :: Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)
        = qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R) from by
      rw [← hqr_eq]; simp [List.append_assoc]] at h
    exact h
  -- s4: move right onto the first cell
  have s4 : RunBounded moveRightOnce
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R))) 1 := by
    have h := moveRightOnce_runBounded ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
    rwa [show (⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
        : Tape).moveRight
        = headAt [Symbol.blank] (qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R))
        from by rw [hqrc]; simp [Tape.moveRight, headAt]] at h
  -- s5: write the new thermometer
  have s5 := writeThermo_runBounded q' [Symbol.blank] qr (ntmLeftCodes.reverse ++ Symbol.mark :: R)
    hq (fun s hs => hqr s (List.mem_of_mem_drop hs)) hdrop
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ s1 (seq_runBounded_compose _ _ _ _ _ _ _ s2
    (seq_runBounded_compose _ _ _ _ _ _ _ s3 (seq_runBounded_compose _ _ _ _ _ _ _ s4 s5))))
  omega

/-- `contApplyQ` as a `RunBounded` (apply + q'-write): chains `contApply_runBounded` (bound
    `Bapply` for the apply) with `qWrite_runBounded`. -/
theorem contApplyQ_runBounded (tr : Transition n) (q' : Nat)
    (pre rest more : List Symbol) (tmid tout : Tape) (Bapply Bqwrite : Nat)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (happly : RunBounded (applyTr tr)
        ⟨rest, Symbol.mark, pre.reverse ++ Symbol.blank :: more⟩ tmid Bapply)
    (hqwrite : RunBounded (qWrite q') tmid tout Bqwrite) :
    RunBounded (contApplyQ tr q') ⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩ tout
      ((pre.length + Bapply + 3) + Bqwrite) :=
  seq_runBounded_compose _ _ _ _ _ _ _ (contApply_runBounded tr pre rest more tmid Bapply hpre happly) hqwrite

/-- **`resolveApplyFQ_descends_runBounded`** — the first RECURSIVE driver-body bound: step-bounded
    mirror of `resolveApplyFQ_descends`. Descending `i` levels of the dispatch tree (erasing the
    unary index) then running the `i`-th leaf (bound `B_leaf`) costs `B_leaf + 2i + 1` steps. -/
theorem resolveApplyFQ_descends_runBounded :
    ∀ (i D : Nat) (cl : List (Transition n)) (L more : List Symbol)
      (c : Symbol) (cs : List Symbol) (tout : Tape) (B_leaf : Nat),
      i < D →
      c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more →
      RunBounded (contApplyLeafOf ((cl.drop i).headD rejectTr) ((cl.drop i).headD rejectTr).nextState)
        ⟨List.replicate i Symbol.blank ++ L, Symbol.zero, more⟩ tout B_leaf →
      RunBounded (resolveApplyFQ D cl) ⟨L, c, cs⟩ tout (B_leaf + 2 * i + 1) := by
  intro i
  induction i with
  | zero =>
      intro D cl L more c cs tout B_leaf hiD hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunBounded (dispatch_by_bit
              (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
            ⟨L, Symbol.zero, more⟩ tout (B_leaf + 2 * 0 + 1)
      exact runBounded_mono (by omega) (dispatch_zero_runBounded _ _ _ _ _ rfl hrun)
  | succ k ih =>
      intro D cl L more c cs tout B_leaf hiD hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunBounded (dispatch_by_bit
              (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
            ⟨L, Symbol.one, List.replicate k Symbol.one ++ Symbol.zero :: more⟩ tout (B_leaf + 2 * (k + 1) + 1)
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
      have ihrun : RunBounded (contApplyLeafOf ((cl.tail.drop k).headD rejectTr)
            ((cl.tail.drop k).headD rejectTr).nextState)
          ⟨List.replicate k Symbol.blank ++ (Symbol.blank :: L), Symbol.zero, more⟩ tout B_leaf := by
        rw [hdrop, hrep]; exact hrun
      have hih := ih D' cl.tail (Symbol.blank :: L) more c' cs' tout B_leaf (by omega) hcs'.symm ihrun
      have hwb : RunBounded (writeAndHalt Symbol.blank Direction.right)
          ⟨L, Symbol.one, c' :: cs'⟩ ⟨Symbol.blank :: L, c', cs'⟩ 1 := by
        have h := writeAndHalt_runBounded Symbol.blank Direction.right ⟨L, Symbol.one, c' :: cs'⟩
        rwa [show applyMove ((⟨L, Symbol.one, c' :: cs'⟩ : Tape).write Symbol.blank) Direction.right
            = ⟨Symbol.blank :: L, c', cs'⟩ from by simp [Tape.write, applyMove, Tape.moveRight]] at h
      exact runBounded_mono (by omega)
        (dispatch_one_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _ hwb hih))

/-- **`resolveApplyFQ_runBounded`** (running case) — step-bounded mirror of `resolveApplyFQ_run`.
    Resolve `cl[i]` (running `q'`) and apply + write `q'`, within
    `3i + Kc + |rightCodes| + Bapply + Bqwrite + 8` steps. -/
theorem resolveApplyFQ_runBounded (D : Nat) (cl : List (Transition n)) (i : Nat) (σ : Symbol)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (c : Symbol) (cs : List Symbol)
    (q' : Fin n) (tmid tout : Tape) (Bapply Bqwrite : Nat)
    (hiD : i < D)
    (hcells : c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more)
    (hright : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.running q')
    (happly : RunBounded (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid Bapply)
    (hqwrite : RunBounded (qWrite q'.val) tmid tout Bqwrite) :
    RunBounded (resolveApplyFQ D cl)
      ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
          ++ Symbol.mark :: markLeft, c, cs⟩ tout
      (3 * i + Kc + rightCodes.length + Bapply + Bqwrite + 8) := by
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
  -- the leaf: contApplyQ (after reducing contApplyLeafOf at `running q'`)
  have hleaf : RunBounded (contApplyLeafOf ((cl.drop i).headD rejectTr)
        ((cl.drop i).headD rejectTr).nextState)
      ⟨List.replicate i Symbol.blank ++ (List.replicate (Kc + 2) Symbol.blank
          ++ rightCodes.reverse ++ (code σ).reverse ++ Symbol.mark :: markLeft), Symbol.zero, more⟩ tout
      (((List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
          ++ rightCodes.reverse ++ (code σ).reverse).length + Bapply + 3) + Bqwrite) := by
    rw [hns, htape]
    exact contApplyQ_runBounded ((cl.drop i).headD rejectTr) q'.val
      (List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
        ++ rightCodes.reverse ++ (code σ).reverse) markLeft more tmid tout Bapply Bqwrite hpre
      (by rw [hprerev]; exact happly) hqwrite
  refine runBounded_mono ?_ (resolveApplyFQ_descends_runBounded i D cl
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft) more c cs tout _ hiD hcells hleaf)
  simp only [List.length_append, List.length_replicate, List.length_reverse, code_length]
  omega

/-- `markToChoicesSkip` as a `RunBounded` (`|rightCodes| + Kc + 7`): navigate from the flag
    across the head code + right codes + separator to the first choice cell. -/
theorem markToChoicesSkip_runBounded (a b : Symbol) (rightCodes markLeft : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol)
    (ha : a ≠ Symbol.blank) (hb : b ≠ Symbol.blank)
    (hrc : ∀ s ∈ rightCodes, s ≠ Symbol.blank) (hc : c ≠ Symbol.blank) :
    RunBounded markToChoicesSkip
      ⟨markLeft, Symbol.mark,
        a :: b :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩
      ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ [b, a]
          ++ Symbol.mark :: markLeft, c, cs⟩ (rightCodes.length + Kc + 7) := by
  have hpre : ∀ s ∈ b :: rightCodes, s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | h
    · exact hb
    · exact hrc s h
  have m1 : RunBounded moveRightOnce
      ⟨markLeft, Symbol.mark, a :: b :: rightCodes
        ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩
      ⟨Symbol.mark :: markLeft, a, (b :: rightCodes)
        ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩ 1 := by
    have h := moveRightOnce_runBounded ⟨markLeft, Symbol.mark, a :: b :: rightCodes
        ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩
    rwa [show (⟨markLeft, Symbol.mark, a :: b :: rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩ : Tape).moveRight
        = ⟨Symbol.mark :: markLeft, a, (b :: rightCodes) ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩
        from by simp [Tape.moveRight, List.cons_append]] at h
  have w : RunBounded walkRightToBlank
      ⟨Symbol.mark :: markLeft, a, (b :: rightCodes)
        ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs⟩
      ⟨(b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft, Symbol.blank,
        List.replicate (Kc + 1) Symbol.blank ++ c :: cs⟩ ((b :: rightCodes).length + 2) := by
    rw [show (b :: rightCodes) ++ List.replicate (Kc + 2) Symbol.blank ++ c :: cs
          = (b :: rightCodes) ++ Symbol.blank :: (List.replicate (Kc + 1) Symbol.blank ++ c :: cs)
          from by rw [List.replicate_succ]; simp [List.append_assoc]]
    exact walkRightToBlank_interior_runBounded (b :: rightCodes) (Symbol.mark :: markLeft)
      (List.replicate (Kc + 1) Symbol.blank ++ c :: cs) a ha hpre (Nat.le_refl _)
  have wrn : RunBounded walkRightToNonblank
      ⟨(b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft, Symbol.blank,
        List.replicate (Kc + 1) Symbol.blank ++ c :: cs⟩
      ⟨List.replicate (Kc + 2) Symbol.blank
          ++ ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft), c, cs⟩ (Kc + 3) := by
    have h := walkRightToNonblank_runBounded
      ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft) cs (Kc + 1) c hc (B := Kc + 3) (by omega)
    simpa using h
  have hfinal : (⟨List.replicate (Kc + 2) Symbol.blank
        ++ ((b :: rightCodes).reverse ++ a :: Symbol.mark :: markLeft), c, cs⟩ : Tape)
      = ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ [b, a]
          ++ Symbol.mark :: markLeft, c, cs⟩ := by
    congr 1
    simp [List.reverse_cons, List.append_assoc]
  rw [← hfinal]
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ m1 (seq_runBounded_compose _ _ _ _ _ _ _ w wrn))
  simp only [List.length_cons]; omega

/-- **`simStepCLQ_runBounded`** (running case) — `markToChoicesSkip` + `resolveApplyFQ`. -/
theorem simStepCLQ_runBounded (D : Nat) (cl : List (Transition n)) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (q' : Fin n) (tmid tout : Tape) (Bapply Bqwrite : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.running q')
    (happly : RunBounded (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid Bapply)
    (hqwrite : RunBounded (qWrite q'.val) tmid tout Bqwrite) :
    RunBounded (simStepCLQ D cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout (rightCodes.length + Kc + 7 + (3 * i + Kc + rightCodes.length + Bapply + Bqwrite + 8)) := by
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
  have hmtc := markToChoicesSkip_runBounded (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc c cs
    ha hb hrcb hc
  have hra := resolveApplyFQ_runBounded D cl i σ rightCodes markLeft more Kc c cs q' tmid tout
    Bapply Bqwrite hiD hcs.symm hrcm hns happly hqwrite
  unfold simStepCLQ
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more) from by rw [hcode]]
  rw [hcs]
  rw [hrev] at hra
  exact seq_runBounded_compose _ _ _ _ _ _ _ hmtc hra

/-- `backToMark` as a `RunBounded` (2 steps). -/
theorem backToMark_runBounded (markLeft : List Symbol) (a b : Symbol) (R : List Symbol) :
    RunBounded backToMark ⟨a :: Symbol.mark :: markLeft, b, R⟩ ⟨markLeft, Symbol.mark, a :: b :: R⟩ 2 := by
  have l1 : RunBounded moveLeftOnce ⟨a :: Symbol.mark :: markLeft, b, R⟩ ⟨Symbol.mark :: markLeft, a, b :: R⟩ 1 := by
    have h := moveLeftOnce_runBounded ⟨a :: Symbol.mark :: markLeft, b, R⟩
    rwa [show (⟨a :: Symbol.mark :: markLeft, b, R⟩ : Tape).moveLeft = ⟨Symbol.mark :: markLeft, a, b :: R⟩
      from by simp [Tape.moveLeft]] at h
  have l2 : RunBounded moveLeftOnce ⟨Symbol.mark :: markLeft, a, b :: R⟩ ⟨markLeft, Symbol.mark, a :: b :: R⟩ 1 := by
    have h := moveLeftOnce_runBounded ⟨Symbol.mark :: markLeft, a, b :: R⟩
    rwa [show (⟨Symbol.mark :: markLeft, a, b :: R⟩ : Tape).moveLeft = ⟨markLeft, Symbol.mark, a :: b :: R⟩
      from by simp [Tape.moveLeft]] at h
  exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ l1 l2)

/-- **`simStepQ_run_runBounded`** — step-bounded mirror of `simStepQ_run`. The σ-dispatch
    (2 moveRights + 2 dispatches + backToMark = 6 constant steps) wrapping the caller's
    `simStepCLQ` run (bound `B_sc`). Total `B_sc + 6`. -/
theorem simStepQ_run_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (rightCodes markLeft cert : List Symbol) (Kc B_sc : Nat) (tout : Tape)
    (hsc : RunBounded (simStepCLQ D (ntm.choices q σ))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ tout B_sc) :
    RunBounded (simStepQ D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
        ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ tout (B_sc + 6) := by
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert
        = code σ ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)
      from by simp only [List.append_assoc]] at hsc ⊢
  -- helper: moveRightOnce one step, exposing the moved tape
  have mr : ∀ (Lm : List Symbol) (h0 : Symbol) (r0 : List Symbol),
      RunBounded moveRightOnce ⟨Lm, h0, r0⟩ ((⟨Lm, h0, r0⟩ : Tape).moveRight) 1 :=
    fun Lm h0 r0 => moveRightOnce_runBounded _
  unfold simStepQ
  cases σ with
  | zero =>
      have e1 : (⟨markLeft, Symbol.mark, code Symbol.zero ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.mark :: markLeft, Symbol.zero, Symbol.zero :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ := by simp [Tape.moveRight, code]
      have e2 : (⟨Symbol.mark :: markLeft, Symbol.zero, Symbol.zero :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.zero :: Symbol.mark :: markLeft, Symbol.zero, rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ := by simp [Tape.moveRight]
      refine runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ (e1 ▸ mr markLeft Symbol.mark _)
        (dispatch_zero_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _ (e2 ▸ mr (Symbol.mark :: markLeft) Symbol.zero _)
          (dispatch_zero_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _
            (backToMark_runBounded markLeft Symbol.zero Symbol.zero (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc)))))
  | one =>
      have e1 : (⟨markLeft, Symbol.mark, code Symbol.one ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.mark :: markLeft, Symbol.one, Symbol.one :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ := by simp [Tape.moveRight, code]
      have e2 : (⟨Symbol.mark :: markLeft, Symbol.one, Symbol.one :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.one :: Symbol.mark :: markLeft, Symbol.one, rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ := by simp [Tape.moveRight]
      refine runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ (e1 ▸ mr markLeft Symbol.mark _)
        (dispatch_one_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _ (e2 ▸ mr (Symbol.mark :: markLeft) Symbol.one _)
          (dispatch_one_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _
            (backToMark_runBounded markLeft Symbol.one Symbol.one (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc)))))
  | blank =>
      have e1 : (⟨markLeft, Symbol.mark, code Symbol.blank ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.mark :: markLeft, Symbol.zero, Symbol.one :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ := by simp [Tape.moveRight, code]
      have e2 : (⟨Symbol.mark :: markLeft, Symbol.zero, Symbol.one :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.zero :: Symbol.mark :: markLeft, Symbol.one, rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ := by simp [Tape.moveRight]
      refine runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ (e1 ▸ mr markLeft Symbol.mark _)
        (dispatch_zero_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _ (e2 ▸ mr (Symbol.mark :: markLeft) Symbol.zero _)
          (dispatch_one_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _
            (backToMark_runBounded markLeft Symbol.zero Symbol.one (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc)))))
  | mark =>
      have e1 : (⟨markLeft, Symbol.mark, code Symbol.mark ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.mark :: markLeft, Symbol.one, Symbol.zero :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ := by simp [Tape.moveRight, code]
      have e2 : (⟨Symbol.mark :: markLeft, Symbol.one, Symbol.zero :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.one :: Symbol.mark :: markLeft, Symbol.zero, rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ := by simp [Tape.moveRight]
      refine runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ (e1 ▸ mr markLeft Symbol.mark _)
        (dispatch_one_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _ (e2 ▸ mr (Symbol.mark :: markLeft) Symbol.one _)
          (dispatch_zero_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _
            (backToMark_runBounded markLeft Symbol.one Symbol.zero (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc)))))

/-- **`simStepQ_applies_runBounded`** (running case) — one full simulation step (read σ,
    resolve `(ntm.choices q σ)[i]`, apply + write `q'`), step-bounded. Chains
    `simStepQ_run_runBounded` ∘ `simStepCLQ_runBounded`. -/
theorem simStepQ_applies_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (q' : Fin n) (tmid tout : Tape) (Bapply Bqwrite : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (happly : RunBounded (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid Bapply)
    (hqwrite : RunBounded (qWrite q'.val) tmid tout Bqwrite) :
    RunBounded (simStepQ D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout ((rightCodes.length + Kc + 7 + (3 * i + Kc + rightCodes.length + Bapply + Bqwrite + 8)) + 6) :=
  simStepQ_run_runBounded D ntm q σ rightCodes markLeft
    (List.replicate i Symbol.one ++ Symbol.zero :: more) Kc _ tout
    (simStepCLQ_runBounded D (ntm.choices q σ) σ i rightCodes markLeft more Kc q' tmid tout
      Bapply Bqwrite hiD hrcb hrcm hns happly hqwrite)

/-- `qLeafQ` as a `RunBounded` (`|pre| + 2 + B_simstep`): walk from the q-region cell to the
    flag, then run `simStepQ`. -/
theorem qLeafQ_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n)
    (L pre rest : List Symbol) (tout : Tape) (B_simstep : Nat)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (hsimstep : RunBounded (simStepQ D ntm q)
        ⟨pre.reverse ++ Symbol.zero :: L, Symbol.mark, rest⟩ tout B_simstep) :
    RunBounded (qLeafQ D ntm q) ⟨L, Symbol.zero, pre ++ Symbol.mark :: rest⟩ tout
      (pre.length + 2 + B_simstep) :=
  seq_runBounded_compose _ _ _ _ _ _ _
    (walkRightToMark_runBounded L pre Symbol.zero rest (by decide) hpre (Nat.le_refl _)) hsimstep

/-- **`qDispatchQB_descends_runBounded`** — recursive q-dispatch descent (mirror of
    `qDispatchQB_descends`): descend `k` levels of the state-dispatch tree then run the
    `k`-th state's leaf (bound `B_leaf`), within `B_leaf + 2k + 1` steps. -/
theorem qDispatchQB_descends_runBounded (D : Nat) (ntm : EffNTM n) (dq : Fin n) :
    ∀ (k : Nat) (qs : List (Fin n)) (L more : List Symbol) (c : Symbol) (cs : List Symbol)
      (tout : Tape) (B_leaf : Nat),
      k < qs.length →
      c :: cs = List.replicate k Symbol.one ++ Symbol.zero :: more →
      RunBounded (qLeafQ D ntm ((qs.drop k).headD dq))
        ⟨List.replicate k Symbol.one ++ L, Symbol.zero, more⟩ tout B_leaf →
      RunBounded (qDispatchQB D ntm qs).2 ⟨L, c, cs⟩ tout (B_leaf + 2 * k + 1) := by
  intro k
  induction k with
  | zero =>
      intro qs L more c cs tout B_leaf hk hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunBounded (dispatch_by_bit (qLeafQ D ntm q)
                (seq moveRightOnce (qDispatchQB D ntm qs').2)) ⟨L, Symbol.zero, more⟩ tout (B_leaf + 2 * 0 + 1)
          exact runBounded_mono (by omega) (dispatch_zero_runBounded _ _ _ _ _ rfl hrun)
  | succ j ih =>
      intro qs L more c cs tout B_leaf hk hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunBounded (dispatch_by_bit (qLeafQ D ntm q)
                (seq moveRightOnce (qDispatchQB D ntm qs').2))
                ⟨L, Symbol.one, List.replicate j Symbol.one ++ Symbol.zero :: more⟩ tout (B_leaf + 2 * (j + 1) + 1)
          have hne : List.replicate j Symbol.one ++ Symbol.zero :: more ≠ [] := by
            simp [List.append_eq_nil_iff]
          obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
          rw [hcs']
          have hrep : List.replicate j Symbol.one ++ (Symbol.one :: L)
              = List.replicate (j + 1) Symbol.one ++ L := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          have ihrun : RunBounded (qLeafQ D ntm ((qs'.drop j).headD dq))
              ⟨List.replicate j Symbol.one ++ (Symbol.one :: L), Symbol.zero, more⟩ tout B_leaf := by
            rw [hrep]; exact hrun
          have hih := ih qs' (Symbol.one :: L) more c' cs' tout B_leaf
            (by simp only [List.length_cons] at hk; omega) hcs'.symm ihrun
          have hmr : RunBounded moveRightOnce ⟨L, Symbol.one, c' :: cs'⟩ ⟨Symbol.one :: L, c', cs'⟩ 1 := by
            have h := moveRightOnce_runBounded ⟨L, Symbol.one, c' :: cs'⟩
            rwa [show (⟨L, Symbol.one, c' :: cs'⟩ : Tape).moveRight = ⟨Symbol.one :: L, c', cs'⟩
              from by simp [Tape.moveRight]] at h
          exact runBounded_mono (by omega)
            (dispatch_one_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _ hmr hih))

/-- `toQRegionStart` (explicit left-boundary blank) as a `RunBounded` (`|qr| + 3`). -/
theorem toQRegionStart_runBounded (qr R : List Symbol)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hne : qr ≠ []) :
    RunBounded toQRegionStart ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, R⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: R)) (qr.length + 3) := by
  obtain ⟨e0, es, hqrev⟩ := List.exists_cons_of_ne_nil
    (show qr.reverse ≠ [] by simp [hne])
  obtain ⟨c0, cs, hqrc⟩ := List.exists_cons_of_ne_nil hne
  have he0 : e0 ≠ Symbol.blank := hqr e0 (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_self ..)
  have hes : ∀ s ∈ es, s ≠ Symbol.blank :=
    fun s hs => hqr s (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_of_mem e0 hs)
  have hqr_eq : es.reverse ++ [e0] = qr := by
    rw [← List.reverse_cons, ← hqrev, List.reverse_reverse]
  have hlen : es.length + 1 = qr.length := by
    rw [← hqr_eq]; simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have s1 : RunBounded moveLeftOnce ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, R⟩
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: R⟩ 1 := by
    rw [hqrev]
    have h := moveLeftOnce_runBounded ⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank, R⟩
    rwa [show (⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank, R⟩ : Tape).moveLeft
        = ⟨es ++ [Symbol.blank], e0, Symbol.blank :: R⟩ from by simp [Tape.moveLeft]] at h
  have s2 : RunBounded walkLeftToBlank ⟨es ++ [Symbol.blank], e0, Symbol.blank :: R⟩
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩ (es.length + 2) := by
    have h := walkLeftToBlank_interior_runBounded es [] (Symbol.blank :: R) e0 he0 hes (Nat.le_refl _)
    rw [show es.reverse ++ e0 :: Symbol.blank :: R = qr ++ Symbol.blank :: R from by
      rw [← hqr_eq]; simp [List.append_assoc]] at h
    exact h
  have s3 : RunBounded moveRightOnce ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: R)) 1 := by
    have h := moveRightOnce_runBounded ⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩
    rwa [show (⟨[], Symbol.blank, qr ++ Symbol.blank :: R⟩ : Tape).moveRight
        = headAt [Symbol.blank] (qr ++ Symbol.blank :: R) from by rw [hqrc]; simp [Tape.moveRight, headAt]] at h
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ s1 (seq_runBounded_compose _ _ _ _ _ _ _ s2 s3))
  omega

/-- `qLeafLoop` as a `RunBounded`: one sim step (`qLeafQ`) then return to the q-region start. -/
theorem qLeafLoop_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n)
    (L pre rest newqr R' : List Symbol) (B_simstep : Nat)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (hnewqr : ∀ s ∈ newqr, s ≠ Symbol.blank) (hne : newqr ≠ [])
    (hsimstep : RunBounded (simStepQ D ntm q)
        ⟨pre.reverse ++ Symbol.zero :: L, Symbol.mark, rest⟩
        ⟨newqr.reverse ++ [Symbol.blank], Symbol.blank, R'⟩ B_simstep) :
    RunBounded (qLeafLoop D ntm q) ⟨L, Symbol.zero, pre ++ Symbol.mark :: rest⟩
      (headAt [Symbol.blank] (newqr ++ Symbol.blank :: R'))
      ((pre.length + 2 + B_simstep) + (newqr.length + 3)) :=
  seq_runBounded_compose _ _ _ _ _ _ _
    (qLeafQ_runBounded D ntm q L pre rest _ B_simstep hpre hsimstep)
    (toQRegionStart_runBounded newqr R' hnewqr hne)

/-- **`loopDispatchB_descends_runBounded`** — recursive q-dispatch descent for the loop body
    (mirror of `loopDispatchB_descends`, leaf = `qLeafLoop`): `B_leaf + 2k + 1`. -/
theorem loopDispatchB_descends_runBounded (D : Nat) (ntm : EffNTM n) (dq : Fin n) :
    ∀ (k : Nat) (qs : List (Fin n)) (L more : List Symbol) (c : Symbol) (cs : List Symbol)
      (tout : Tape) (B_leaf : Nat),
      k < qs.length →
      c :: cs = List.replicate k Symbol.one ++ Symbol.zero :: more →
      RunBounded (qLeafLoop D ntm ((qs.drop k).headD dq))
        ⟨List.replicate k Symbol.one ++ L, Symbol.zero, more⟩ tout B_leaf →
      RunBounded (loopDispatchB D ntm qs).2 ⟨L, c, cs⟩ tout (B_leaf + 2 * k + 1) := by
  intro k
  induction k with
  | zero =>
      intro qs L more c cs tout B_leaf hk hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunBounded (dispatch_by_bit (qLeafLoop D ntm q)
                (seq moveRightOnce (loopDispatchB D ntm qs').2)) ⟨L, Symbol.zero, more⟩ tout (B_leaf + 2 * 0 + 1)
          exact runBounded_mono (by omega) (dispatch_zero_runBounded _ _ _ _ _ rfl hrun)
  | succ j ih =>
      intro qs L more c cs tout B_leaf hk hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunBounded (dispatch_by_bit (qLeafLoop D ntm q)
                (seq moveRightOnce (loopDispatchB D ntm qs').2))
                ⟨L, Symbol.one, List.replicate j Symbol.one ++ Symbol.zero :: more⟩ tout (B_leaf + 2 * (j + 1) + 1)
          have hne : List.replicate j Symbol.one ++ Symbol.zero :: more ≠ [] := by
            simp [List.append_eq_nil_iff]
          obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
          rw [hcs']
          have hrep : List.replicate j Symbol.one ++ (Symbol.one :: L)
              = List.replicate (j + 1) Symbol.one ++ L := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          have ihrun : RunBounded (qLeafLoop D ntm ((qs'.drop j).headD dq))
              ⟨List.replicate j Symbol.one ++ (Symbol.one :: L), Symbol.zero, more⟩ tout B_leaf := by
            rw [hrep]; exact hrun
          have hih := ih qs' (Symbol.one :: L) more c' cs' tout B_leaf
            (by simp only [List.length_cons] at hk; omega) hcs'.symm ihrun
          have hmr : RunBounded moveRightOnce ⟨L, Symbol.one, c' :: cs'⟩ ⟨Symbol.one :: L, c', cs'⟩ 1 := by
            have h := moveRightOnce_runBounded ⟨L, Symbol.one, c' :: cs'⟩
            rwa [show (⟨L, Symbol.one, c' :: cs'⟩ : Tape).moveRight = ⟨Symbol.one :: L, c', cs'⟩
              from by simp [Tape.moveRight]] at h
          exact runBounded_mono (by omega)
            (dispatch_one_runBounded _ _ _ _ _ rfl (seq_runBounded_compose _ _ _ _ _ _ _ hmr hih))

/-- **`driverLoopBody_runBounded`** — one full driver iteration (folded body), step-bounded.
    Reading the q-region `1^q 0` runs the `q`-th `qLeafLoop` leaf (bound `B_leaf`); the
    `loopDispatchB` descent adds `2q + 1`. -/
theorem driverLoopBody_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (L more : List Symbol)
    (c : Symbol) (cs : List Symbol) (tout : Tape) (B_leaf : Nat)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero :: more)
    (hleaf : RunBounded (qLeafLoop D ntm q)
        ⟨List.replicate q.val Symbol.one ++ L, Symbol.zero, more⟩ tout B_leaf) :
    RunBounded (driverLoopBody D ntm) ⟨L, c, cs⟩ tout (B_leaf + 2 * q.val + 1) := by
  have hlt : q.val < (List.finRange n).length := by
    simp only [List.length_finRange]; exact q.isLt
  refine loopDispatchB_descends_runBounded D ntm q q.val (List.finRange n) L more c cs tout B_leaf
    (by simp only [List.length_finRange]; exact q.isLt) hcells ?_
  have he : ((List.finRange n).drop q.val).headD q = q := by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hlt]
    simp [List.getElem_finRange]
  rw [he]; exact hleaf

-- ============================================================================
-- B_loop — accept-exit leaf variants (qWriteAccept / contApplyAccept / resolveApplyFQ_accept
-- / simStepCLQ_accept), parallel to the running case but writing the `mark`-region.
-- ============================================================================

/-- `writeMarkRegion` as a `RunBounded` (`|oldRegion| + 1`): write `mark` then zero to the
    delimiter (accept-exit q-region). -/
theorem writeMarkRegion_runBounded (L oldRegion rest : List Symbol)
    (hnb : ∀ s ∈ oldRegion.drop 1, s ≠ Symbol.blank) (hne : oldRegion.drop 1 ≠ []) :
    RunBounded writeMarkRegion (headAt L (oldRegion ++ Symbol.blank :: rest))
      ⟨List.replicate (oldRegion.drop 1).length Symbol.zero ++ Symbol.mark :: L, Symbol.blank, rest⟩
      (oldRegion.length + 1) := by
  obtain ⟨a0, as, ha⟩ := List.exists_cons_of_ne_nil (show oldRegion ≠ [] from by
    intro h; rw [h] at hne; simp at hne)
  obtain ⟨b0, bs, hb⟩ := List.exists_cons_of_ne_nil (show as ≠ [] from by
    have := hne; rw [ha] at this; simpa using this)
  subst ha; subst hb
  have hw : RunBounded (writeAndHalt Symbol.mark Direction.right)
      (headAt L ((a0 :: b0 :: bs) ++ Symbol.blank :: rest))
      ⟨Symbol.mark :: L, b0, bs ++ Symbol.blank :: rest⟩ 1 := by
    have h := writeAndHalt_runBounded Symbol.mark Direction.right (headAt L ((a0 :: b0 :: bs) ++ Symbol.blank :: rest))
    rwa [show applyMove ((headAt L ((a0 :: b0 :: bs) ++ Symbol.blank :: rest)).write Symbol.mark) Direction.right
        = (⟨Symbol.mark :: L, b0, bs ++ Symbol.blank :: rest⟩ : Tape) from by
      simp [headAt, Tape.write, applyMove, Tape.moveRight]] at h
  have hc := clearToZeroUntilBlank_runBounded (Symbol.mark :: L) bs rest b0
    (hnb b0 (by simp)) (fun s hs => hnb s (by simp [hs]))
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ hw (by simpa using hc))
  simp only [List.length_cons]; omega

/-- `qWriteAccept` as a `RunBounded` (`|ntmLeftCodes| + 2|qr| + 8`): like `qWrite` but writes
    the `mark`-region (so the next loop re-entry exit-accepts). -/
theorem qWriteAccept_runBounded (ntmLeftCodes qr R : List Symbol)
    (hnlc : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqr2 : qr.drop 1 ≠ []) :
    RunBounded qWriteAccept
      ⟨ntmLeftCodes ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark, R⟩
      ⟨List.replicate (qr.drop 1).length Symbol.zero ++ Symbol.mark :: [Symbol.blank],
        Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
      (ntmLeftCodes.length + 2 * qr.length + 8) := by
  have hqrne : qr ≠ [] := by intro h; rw [h] at hqr2; simp at hqr2
  obtain ⟨e0, es, hqrev⟩ := List.exists_cons_of_ne_nil (show qr.reverse ≠ [] by simp [hqrne])
  obtain ⟨c0, cs, hqrc⟩ := List.exists_cons_of_ne_nil hqrne
  have he0 : e0 ≠ Symbol.blank := hqr e0 (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_self ..)
  have hes : ∀ s ∈ es, s ≠ Symbol.blank :=
    fun s hs => hqr s (by rw [← List.mem_reverse, hqrev]; exact List.mem_cons_of_mem e0 hs)
  have hqr_eq : es.reverse ++ [e0] = qr := by
    rw [← List.reverse_cons, ← hqrev, List.reverse_reverse]
  have heslen : es.length + 1 = qr.length := by
    have := congrArg List.length hqrev; rw [List.length_reverse] at this; simp at this; omega
  have s1 : RunBounded walkLeftToBlank
      ⟨ntmLeftCodes ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark, R⟩
      ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
      (ntmLeftCodes.length + 2) :=
    walkLeftToBlank_interior_runBounded ntmLeftCodes (qr.reverse ++ [Symbol.blank]) R Symbol.mark
      (by decide) hnlc (Nat.le_refl _)
  have s2 : RunBounded moveLeftOnce
      ⟨qr.reverse ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩ 1 := by
    rw [hqrev]
    have h := moveLeftOnce_runBounded ⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩
    rwa [show (⟨(e0 :: es) ++ [Symbol.blank], Symbol.blank, ntmLeftCodes.reverse ++ Symbol.mark :: R⟩ : Tape).moveLeft
        = ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
        from by simp [Tape.moveLeft]] at h
  have s3 : RunBounded walkLeftToBlank
      ⟨es ++ [Symbol.blank], e0, Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      (es.length + 2) := by
    have h := walkLeftToBlank_interior_runBounded es []
      (Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)) e0 he0 hes (Nat.le_refl _)
    rw [show es.reverse ++ e0 :: Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)
        = qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R) from by
      rw [← hqr_eq]; simp [List.append_assoc]] at h
    exact h
  have s4 : RunBounded moveRightOnce
      ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
      (headAt [Symbol.blank] (qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R))) 1 := by
    have h := moveRightOnce_runBounded ⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩
    rwa [show (⟨[], Symbol.blank, qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R)⟩ : Tape).moveRight
        = headAt [Symbol.blank] (qr ++ Symbol.blank :: (ntmLeftCodes.reverse ++ Symbol.mark :: R))
        from by rw [hqrc]; simp [Tape.moveRight, headAt]] at h
  have s5 := writeMarkRegion_runBounded [Symbol.blank] qr (ntmLeftCodes.reverse ++ Symbol.mark :: R)
    (fun s hs => hqr s (List.mem_of_mem_drop hs)) hqr2
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ s1 (seq_runBounded_compose _ _ _ _ _ _ _ s2
    (seq_runBounded_compose _ _ _ _ _ _ _ s3 (seq_runBounded_compose _ _ _ _ _ _ _ s4 s5))))
  omega

/-- `contApplyAccept` (= `contApply · qWriteAccept`) as a `RunBounded`. -/
theorem contApplyAccept_runBounded (tr : Transition n)
    (pre rest more : List Symbol) (tmid tout : Tape) (Bapply Bawrite : Nat)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (happly : RunBounded (applyTr tr)
        ⟨rest, Symbol.mark, pre.reverse ++ Symbol.blank :: more⟩ tmid Bapply)
    (hawrite : RunBounded qWriteAccept tmid tout Bawrite) :
    RunBounded (seq (contApply tr) qWriteAccept) ⟨pre ++ Symbol.mark :: rest, Symbol.zero, more⟩ tout
      ((pre.length + Bapply + 3) + Bawrite) :=
  seq_runBounded_compose _ _ _ _ _ _ _ (contApply_runBounded tr pre rest more tmid Bapply hpre happly) hawrite

/-- **`resolveApplyFQ_accept_runBounded`** (accept case) — resolve `cl[i]` (halted accept), apply +
    write the mark-region, within `3i + Kc + |rightCodes| + Bapply + Bawrite + 8` steps. -/
theorem resolveApplyFQ_accept_runBounded (D : Nat) (cl : List (Transition n)) (i : Nat) (σ : Symbol)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (c : Symbol) (cs : List Symbol)
    (tmid tout : Tape) (Bapply Bawrite : Nat)
    (hiD : i < D)
    (hcells : c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more)
    (hright : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (happly : RunBounded (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid Bapply)
    (hawrite : RunBounded qWriteAccept tmid tout Bawrite) :
    RunBounded (resolveApplyFQ D cl)
      ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
          ++ Symbol.mark :: markLeft, c, cs⟩ tout
      (3 * i + Kc + rightCodes.length + Bapply + Bawrite + 8) := by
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
  have hleaf : RunBounded (contApplyLeafOf ((cl.drop i).headD rejectTr)
        ((cl.drop i).headD rejectTr).nextState)
      ⟨List.replicate i Symbol.blank ++ (List.replicate (Kc + 2) Symbol.blank
          ++ rightCodes.reverse ++ (code σ).reverse ++ Symbol.mark :: markLeft), Symbol.zero, more⟩ tout
      (((List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
          ++ rightCodes.reverse ++ (code σ).reverse).length + Bapply + 3) + Bawrite) := by
    rw [hns, htape]
    exact contApplyAccept_runBounded ((cl.drop i).headD rejectTr)
      (List.replicate i Symbol.blank ++ List.replicate (Kc + 2) Symbol.blank
        ++ rightCodes.reverse ++ (code σ).reverse) markLeft more tmid tout Bapply Bawrite hpre
      (by rw [hprerev]; exact happly) hawrite
  refine runBounded_mono ?_ (resolveApplyFQ_descends_runBounded i D cl
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft) more c cs tout _ hiD hcells hleaf)
  simp only [List.length_append, List.length_replicate, List.length_reverse, code_length]
  omega

/-- **`simStepCLQ_accept_runBounded`** — `markToChoicesSkip` + `resolveApplyFQ` (accept case). -/
theorem simStepCLQ_accept_runBounded (D : Nat) (cl : List (Transition n)) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (tmid tout : Tape) (Bapply Bawrite : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (happly : RunBounded (applyTr ((cl.drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid Bapply)
    (hawrite : RunBounded qWriteAccept tmid tout Bawrite) :
    RunBounded (simStepCLQ D cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout (rightCodes.length + Kc + 7 + (3 * i + Kc + rightCodes.length + Bapply + Bawrite + 8)) := by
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
  have hmtc := markToChoicesSkip_runBounded (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc c cs
    ha hb hrcb hc
  have hra := resolveApplyFQ_accept_runBounded D cl i σ rightCodes markLeft more Kc c cs tmid tout
    Bapply Bawrite hiD hcs.symm hrcm hns happly hawrite
  unfold simStepCLQ
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more) from by rw [hcode]]
  rw [hcs]
  rw [hrev] at hra
  exact seq_runBounded_compose _ _ _ _ _ _ _ hmtc hra

/-- **`simStepQ_accept_applies_runBounded`** — one full simulation step (accept case). -/
theorem simStepQ_accept_applies_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (tmid tout : Tape) (Bapply Bawrite : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (happly : RunBounded (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ tmid Bapply)
    (hawrite : RunBounded qWriteAccept tmid tout Bawrite) :
    RunBounded (simStepQ D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      tout ((rightCodes.length + Kc + 7 + (3 * i + Kc + rightCodes.length + Bapply + Bawrite + 8)) + 6) :=
  simStepQ_run_runBounded D ntm q σ rightCodes markLeft
    (List.replicate i Symbol.one ++ Symbol.zero :: more) Kc _ tout
    (simStepCLQ_accept_runBounded D (ntm.choices q σ) σ i rightCodes markLeft more Kc tmid tout
      Bapply Bawrite hiD hrcb hrcm hns happly hawrite)

-- ============================================================================
-- B_loop — the REJECT path: a step-bounded reject-run predicate `RunRejectBounded`
-- (the bounded mirror of `RunToReject`) + its primitives, then the reject stack.
-- ============================================================================

/-- **Step-bounded reject-run.** `M` from `t` halt-REJECTS at some `N ≤ B`, running before. -/
def RunRejectBounded {n : Nat} (M : TM n) (t tout : Tape) (B : Nat) : Prop :=
  ∃ N, N ≤ B ∧
    steps M ⟨MachineState.running M.start, t⟩ N = ⟨MachineState.halted HaltState.reject, tout⟩ ∧
    (∀ i < N, ∃ q, (steps M ⟨MachineState.running M.start, t⟩ i).state = MachineState.running q)

theorem runRejectBounded_mono {n : Nat} {M : TM n} {t tout : Tape} {B B' : Nat}
    (hB : B ≤ B') : RunRejectBounded M t tout B → RunRejectBounded M t tout B' := by
  rintro ⟨N, hN, hcfg, hrun⟩; exact ⟨N, Nat.le_trans hN hB, hcfg, hrun⟩

/-- One-step halt-reject as a `RunRejectBounded`. -/
theorem runRejectBounded_of_step {n : Nat} (M : TM n) (t tout : Tape) (B : Nat)
    (hstep : step M ⟨MachineState.running M.start, t⟩ = ⟨MachineState.halted HaltState.reject, tout⟩)
    (hB : 1 ≤ B) : RunRejectBounded M t tout B :=
  ⟨1, hB, hstep, fun i hi => ⟨M.start, by cases i with | zero => rfl | succ n => omega⟩⟩

/-- `rejectTMn 0` halt-rejects in one step. -/
theorem rejectTMn_rejectBounded (t : Tape) : RunRejectBounded (rejectTMn 0) t t 1 := by
  refine runRejectBounded_of_step (rejectTMn 0) t t 1 ?_ (Nat.le_refl 1)
  show (⟨MachineState.halted HaltState.reject, applyMove (t.write t.read) Direction.stay⟩ : Config 1)
      = ⟨MachineState.halted HaltState.reject, t⟩
  show (⟨MachineState.halted HaltState.reject, t.write t.read⟩ : Config 1)
      = ⟨MachineState.halted HaltState.reject, t⟩
  congr 1

/-- **`seq` reject composition (accept-then-reject), step-bounded.** Mirror of `RunToReject.seqAR`. -/
theorem seqAR_rejectBounded {m₁ m₂ : Nat} {M₁ : TM m₁} {M₂ : TM m₂} {t tmid tout : Tape} {B₁ B₂ : Nat}
    (h1 : RunBounded M₁ t tmid B₁) (h2 : RunRejectBounded M₂ tmid tout B₂) :
    RunRejectBounded (seq M₁ M₂) t tout (B₁ + B₂) := by
  obtain ⟨N, hNB, hN, hNrun⟩ := h1
  obtain ⟨K, hKB, hK, hKrun⟩ := h2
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
      = ⟨MachineState.running (liftFinRight m₁ M₂.start), tmid⟩ :=
    steps_seq_redirect_config M₁ M₂ ⟨MachineState.running M₁.start, t⟩ tmid j h_run1 h_acc1 h_tape1
  refine ⟨(j + 1) + K, by omega, ?_, ?_⟩
  · rw [steps_add, hredirect]
    have hright : steps (seq M₁ M₂)
        ⟨liftStateRight m₁ (MachineState.running M₂.start : MachineState m₂), tmid⟩ K
        = ⟨liftStateRight m₁ (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ K).state,
            (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ K).tape⟩ :=
      steps_seq_right_match M₁ M₂ ⟨MachineState.running M₂.start, tmid⟩ K
    rw [show (⟨MachineState.running (liftFinRight m₁ M₂.start), tmid⟩ : Config (m₁ + m₂))
          = ⟨liftStateRight m₁ (MachineState.running M₂.start : MachineState m₂), tmid⟩ from rfl,
        hright, hK]
    rfl
  · intro i hi
    rcases Nat.lt_or_ge i (j + 1) with h_lt | h_ge
    · obtain rfl | hpos : i = 0 ∨ 0 < i := by omega
      · exact ⟨(seq M₁ M₂).start, rfl⟩
      · have hst : (⟨MachineState.running (seq M₁ M₂).start, t⟩ : Config (m₁ + m₂))
            = ⟨liftStateLeft m₂ (⟨MachineState.running M₁.start, t⟩ : Config m₁).state,
                (⟨MachineState.running M₁.start, t⟩ : Config m₁).tape⟩ := rfl
        rw [hst, steps_seq_left_match M₁ M₂ ⟨MachineState.running M₁.start, t⟩ i
          (fun i' hi' => h_run1 i' (by omega))]
        obtain ⟨q, hq⟩ := h_run1 i (by omega)
        exact ⟨liftFinLeft m₂ q, by rw [hq]; rfl⟩
    · obtain ⟨d, rfl⟩ : ∃ d, i = (j + 1) + d := ⟨i - (j + 1), by omega⟩
      rw [steps_add, hredirect]
      have hd_lt : d < K := by omega
      rw [show (⟨MachineState.running (liftFinRight m₁ M₂.start), tmid⟩ : Config (m₁ + m₂))
            = ⟨liftStateRight m₁ (MachineState.running M₂.start : MachineState m₂), tmid⟩ from rfl,
          steps_seq_right_match M₁ M₂ ⟨MachineState.running M₂.start, tmid⟩ d]
      obtain ⟨q, hq⟩ := hKrun d hd_lt
      exact ⟨liftFinRight m₁ q, by rw [hq]; rfl⟩

/-- `dispatch_by_bit` reject-transport (zero branch), step-bounded. -/
theorem dispatch_zero_runRBounded {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (t tout : Tape) (B : Nat) (hread : t.read = Symbol.zero) (hrun : RunRejectBounded m_zero t tout B) :
    RunRejectBounded (dispatch_by_bit m_zero m_one) t tout (B + 1) := by
  obtain ⟨N, hNB, hhalt, hrunning⟩ := hrun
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
  refine ⟨j + 2, by omega, ?_, ?_⟩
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

/-- `dispatch_by_bit` reject-transport (one branch), step-bounded. -/
theorem dispatch_one_runRBounded {n_zero n_one : Nat} (m_zero : TM n_zero) (m_one : TM n_one)
    (t tout : Tape) (B : Nat) (hread : t.read = Symbol.one) (hrun : RunRejectBounded m_one t tout B) :
    RunRejectBounded (dispatch_by_bit m_zero m_one) t tout (B + 1) := by
  obtain ⟨N, hNB, hhalt, hrunning⟩ := hrun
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
  refine ⟨j + 2, by omega, ?_, ?_⟩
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

/-- `seq` reject composition (left rejects), step-bounded. Mirror of `RunToReject.seqL`. -/
theorem seqL_rejectBounded {m₁ m₂ : Nat} {M₁ : TM m₁} {M₂ : TM m₂} {t tout : Tape} {B : Nat}
    (h1 : RunRejectBounded M₁ t tout B) : RunRejectBounded (seq M₁ M₂) t tout B := by
  obtain ⟨N, hNB, hN, hNrun⟩ := h1
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hN; exact absurd (congrArg Config.state hN) (by simp)
    | succ j => exact ⟨j, rfl⟩
  obtain ⟨q_j, hq_j⟩ := hNrun j (by omega)
  have hmatch := steps_seq_left_match M₁ M₂ ⟨MachineState.running M₁.start, t⟩ j
    (fun i hi => hNrun i (by omega))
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
      = ⟨liftStateLeft m₂ (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).state,
          (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape⟩ := hmatch
  refine ⟨j + 1, hNB, ?_, ?_⟩
  · show step (seq M₁ M₂) (steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ j) = _
    rw [hseqj, hq_j]
    show step (seq M₁ M₂)
        ⟨MachineState.running (liftFinLeft m₂ q_j), (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape⟩ = _
    rw [step_seq_left M₁ M₂ q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape]
    show (⟨(liftTransitionLeftRedirect m₂ M₂.start
            (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read)).nextState, _⟩
          : Config (m₁ + m₂)) = _
    rw [show (liftTransitionLeftRedirect m₂ M₂.start
            (M₁.transition q_j (steps M₁ ⟨MachineState.running M₁.start, t⟩ j).tape.read)).nextState
          = MachineState.halted HaltState.reject from by
        unfold liftTransitionLeftRedirect; rw [hns]; rfl, htp]
  · intro i hi
    obtain rfl | hpos : i = 0 ∨ 0 < i := by omega
    · exact ⟨(seq M₁ M₂).start, rfl⟩
    · have hst : (⟨MachineState.running (seq M₁ M₂).start, t⟩ : Config (m₁ + m₂))
          = ⟨liftStateLeft m₂ (⟨MachineState.running M₁.start, t⟩ : Config m₁).state,
              (⟨MachineState.running M₁.start, t⟩ : Config m₁).tape⟩ := rfl
      rw [hst, steps_seq_left_match M₁ M₂ ⟨MachineState.running M₁.start, t⟩ i
        (fun i' hi' => hNrun i' (by omega))]
      obtain ⟨q, hq⟩ := hNrun i (by omega)
      exact ⟨liftFinLeft m₂ q, by rw [hq]; rfl⟩

/-- **`resolveApplyFQ_descends_reject_runBounded`** — recursive reject descent (mirror of
    `resolveApplyFQ_descends_reject`): `B_leaf + 2i + 1`. -/
theorem resolveApplyFQ_descends_reject_runBounded :
    ∀ (i D : Nat) (cl : List (Transition n)) (L more : List Symbol)
      (c : Symbol) (cs : List Symbol) (tout : Tape) (B_leaf : Nat),
      i < D →
      c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more →
      RunRejectBounded (contApplyLeafOf ((cl.drop i).headD rejectTr) ((cl.drop i).headD rejectTr).nextState)
        ⟨List.replicate i Symbol.blank ++ L, Symbol.zero, more⟩ tout B_leaf →
      RunRejectBounded (resolveApplyFQ D cl) ⟨L, c, cs⟩ tout (B_leaf + 2 * i + 1) := by
  intro i
  induction i with
  | zero =>
      intro D cl L more c cs tout B_leaf hiD hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunRejectBounded (dispatch_by_bit
              (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
            ⟨L, Symbol.zero, more⟩ tout (B_leaf + 2 * 0 + 1)
      exact runRejectBounded_mono (by omega) (dispatch_zero_runRBounded _ _ _ _ _ rfl hrun)
  | succ k ih =>
      intro D cl L more c cs tout B_leaf hiD hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show RunRejectBounded (dispatch_by_bit
              (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
              (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
            ⟨L, Symbol.one, List.replicate k Symbol.one ++ Symbol.zero :: more⟩ tout (B_leaf + 2 * (k + 1) + 1)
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
      have ihrun : RunRejectBounded (contApplyLeafOf ((cl.tail.drop k).headD rejectTr)
            ((cl.tail.drop k).headD rejectTr).nextState)
          ⟨List.replicate k Symbol.blank ++ (Symbol.blank :: L), Symbol.zero, more⟩ tout B_leaf := by
        rw [hdrop, hrep]; exact hrun
      have hih := ih D' cl.tail (Symbol.blank :: L) more c' cs' tout B_leaf (by omega) hcs'.symm ihrun
      have hwb : RunBounded (writeAndHalt Symbol.blank Direction.right)
          ⟨L, Symbol.one, c' :: cs'⟩ ⟨Symbol.blank :: L, c', cs'⟩ 1 := by
        have h := writeAndHalt_runBounded Symbol.blank Direction.right ⟨L, Symbol.one, c' :: cs'⟩
        rwa [show applyMove ((⟨L, Symbol.one, c' :: cs'⟩ : Tape).write Symbol.blank) Direction.right
            = ⟨Symbol.blank :: L, c', cs'⟩ from by simp [Tape.write, applyMove, Tape.moveRight]] at h
      exact runRejectBounded_mono (by omega)
        (dispatch_one_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded hwb hih))

/-- **`resolveApplyFQ_reject_runBounded`** — resolve `cl[i]` (halted reject) → bottom out at
    `rejectTMn` (`2i + 2`). -/
theorem resolveApplyFQ_reject_runBounded (D : Nat) (cl : List (Transition n)) (i : Nat) (σ : Symbol)
    (rightCodes markLeft more : List Symbol) (Kc : Nat) (c : Symbol) (cs : List Symbol)
    (hiD : i < D)
    (hcells : c :: cs = List.replicate i Symbol.one ++ Symbol.zero :: more)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.halted HaltState.reject) :
    RunRejectBounded (resolveApplyFQ D cl)
      ⟨List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
          ++ Symbol.mark :: markLeft, c, cs⟩
      ⟨List.replicate i Symbol.blank ++ (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse
          ++ (code σ).reverse ++ Symbol.mark :: markLeft), Symbol.zero, more⟩
      (2 * i + 2) := by
  refine runRejectBounded_mono ?_ (resolveApplyFQ_descends_reject_runBounded i D cl
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft) more c cs _ 1 hiD hcells ?_)
  · omega
  · rw [hns]; exact rejectTMn_rejectBounded _

/-- **`simStepCLQ_reject_runBounded`** — `markToChoicesSkip` (accept) then `resolveApplyFQ` rejects. -/
theorem simStepCLQ_reject_runBounded (D : Nat) (cl : List (Transition n)) (σ : Symbol) (i : Nat)
    (rightCodes markLeft more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : ((cl.drop i).headD rejectTr).nextState = MachineState.halted HaltState.reject) :
    RunRejectBounded (simStepCLQ D cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate i Symbol.blank ++ (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse
          ++ (code σ).reverse ++ Symbol.mark :: markLeft), Symbol.zero, more⟩
      (rightCodes.length + Kc + 7 + (2 * i + 2)) := by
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
  have hmtc := markToChoicesSkip_runBounded (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc c cs
    ha hb hrcb hc
  have hra := resolveApplyFQ_reject_runBounded D cl i σ rightCodes markLeft more Kc c cs
    hiD hcs.symm hns
  unfold simStepCLQ
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank
        ++ (List.replicate i Symbol.one ++ Symbol.zero :: more) from by rw [hcode]]
  rw [hcs]
  rw [← hrev] at hmtc
  exact seqAR_rejectBounded hmtc hra

/-- **`simStepQ_reject_run_runBounded`** — the σ-dispatch (reject case), `B_sc + 6`. -/
theorem simStepQ_reject_run_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (rightCodes markLeft cert : List Symbol) (Kc B_sc : Nat) (tout : Tape)
    (hsc : RunRejectBounded (simStepCLQ D (ntm.choices q σ))
        ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ tout B_sc) :
    RunRejectBounded (simStepQ D ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
        ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ tout (B_sc + 6) := by
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert
        = code σ ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)
      from by simp only [List.append_assoc]] at hsc ⊢
  have mr : ∀ (Lm : List Symbol) (h0 : Symbol) (r0 : List Symbol),
      RunBounded moveRightOnce ⟨Lm, h0, r0⟩ ((⟨Lm, h0, r0⟩ : Tape).moveRight) 1 :=
    fun Lm h0 r0 => moveRightOnce_runBounded _
  unfold simStepQ
  cases σ with
  | zero =>
      have e1 : (⟨markLeft, Symbol.mark, code Symbol.zero ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.mark :: markLeft, Symbol.zero, Symbol.zero :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ := by simp [Tape.moveRight, code]
      have e2 : (⟨Symbol.mark :: markLeft, Symbol.zero, Symbol.zero :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.zero :: Symbol.mark :: markLeft, Symbol.zero, rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ := by simp [Tape.moveRight]
      refine runRejectBounded_mono (by omega) (seqAR_rejectBounded (e1 ▸ mr markLeft Symbol.mark _)
        (dispatch_zero_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded (e2 ▸ mr (Symbol.mark :: markLeft) Symbol.zero _)
          (dispatch_zero_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded
            (backToMark_runBounded markLeft Symbol.zero Symbol.zero (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc)))))
  | one =>
      have e1 : (⟨markLeft, Symbol.mark, code Symbol.one ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.mark :: markLeft, Symbol.one, Symbol.one :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ := by simp [Tape.moveRight, code]
      have e2 : (⟨Symbol.mark :: markLeft, Symbol.one, Symbol.one :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.one :: Symbol.mark :: markLeft, Symbol.one, rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ := by simp [Tape.moveRight]
      refine runRejectBounded_mono (by omega) (seqAR_rejectBounded (e1 ▸ mr markLeft Symbol.mark _)
        (dispatch_one_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded (e2 ▸ mr (Symbol.mark :: markLeft) Symbol.one _)
          (dispatch_one_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded
            (backToMark_runBounded markLeft Symbol.one Symbol.one (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc)))))
  | blank =>
      have e1 : (⟨markLeft, Symbol.mark, code Symbol.blank ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.mark :: markLeft, Symbol.zero, Symbol.one :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ := by simp [Tape.moveRight, code]
      have e2 : (⟨Symbol.mark :: markLeft, Symbol.zero, Symbol.one :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.zero :: Symbol.mark :: markLeft, Symbol.one, rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ := by simp [Tape.moveRight]
      refine runRejectBounded_mono (by omega) (seqAR_rejectBounded (e1 ▸ mr markLeft Symbol.mark _)
        (dispatch_zero_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded (e2 ▸ mr (Symbol.mark :: markLeft) Symbol.zero _)
          (dispatch_one_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded
            (backToMark_runBounded markLeft Symbol.zero Symbol.one (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc)))))
  | mark =>
      have e1 : (⟨markLeft, Symbol.mark, code Symbol.mark ++ (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.mark :: markLeft, Symbol.one, Symbol.zero :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ := by simp [Tape.moveRight, code]
      have e2 : (⟨Symbol.mark :: markLeft, Symbol.one, Symbol.zero :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)⟩ : Tape).moveRight
          = ⟨Symbol.one :: Symbol.mark :: markLeft, Symbol.zero, rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert⟩ := by simp [Tape.moveRight]
      refine runRejectBounded_mono (by omega) (seqAR_rejectBounded (e1 ▸ mr markLeft Symbol.mark _)
        (dispatch_one_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded (e2 ▸ mr (Symbol.mark :: markLeft) Symbol.one _)
          (dispatch_zero_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded
            (backToMark_runBounded markLeft Symbol.one Symbol.zero (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ cert)) hsc)))))

/-- `qLeafQ` reject run, step-bounded (`|pre| + 2 + B_simstep`). -/
theorem qLeafQ_reject_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n)
    (L pre rest : List Symbol) (tout : Tape) (B_simstep : Nat)
    (hpre : ∀ s ∈ pre, s ≠ Symbol.mark)
    (hsimstep : RunRejectBounded (simStepQ D ntm q)
        ⟨pre.reverse ++ Symbol.zero :: L, Symbol.mark, rest⟩ tout B_simstep) :
    RunRejectBounded (qLeafQ D ntm q) ⟨L, Symbol.zero, pre ++ Symbol.mark :: rest⟩ tout
      (pre.length + 2 + B_simstep) :=
  seqAR_rejectBounded
    (walkRightToMark_runBounded L pre Symbol.zero rest (by decide) hpre (Nat.le_refl _)) hsimstep

/-- `qLeafLoop` reject run, step-bounded (the `toQRegionStart` never starts). -/
theorem qLeafLoop_reject_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (tin tout : Tape) (B : Nat)
    (h : RunRejectBounded (qLeafQ D ntm q) tin tout B) :
    RunRejectBounded (qLeafLoop D ntm q) tin tout B :=
  seqL_rejectBounded h

/-- **`loopDispatchB_descends_reject_runBounded`** — recursive reject q-dispatch (`B_leaf + 2k + 1`). -/
theorem loopDispatchB_descends_reject_runBounded (D : Nat) (ntm : EffNTM n) (dq : Fin n) :
    ∀ (k : Nat) (qs : List (Fin n)) (L more : List Symbol) (c : Symbol) (cs : List Symbol)
      (tout : Tape) (B_leaf : Nat),
      k < qs.length →
      c :: cs = List.replicate k Symbol.one ++ Symbol.zero :: more →
      RunRejectBounded (qLeafLoop D ntm ((qs.drop k).headD dq))
        ⟨List.replicate k Symbol.one ++ L, Symbol.zero, more⟩ tout B_leaf →
      RunRejectBounded (loopDispatchB D ntm qs).2 ⟨L, c, cs⟩ tout (B_leaf + 2 * k + 1) := by
  intro k
  induction k with
  | zero =>
      intro qs L more c cs tout B_leaf hk hcells hrun
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at hcells hrun
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunRejectBounded (dispatch_by_bit (qLeafLoop D ntm q)
                (seq moveRightOnce (loopDispatchB D ntm qs').2)) ⟨L, Symbol.zero, more⟩ tout (B_leaf + 2 * 0 + 1)
          exact runRejectBounded_mono (by omega) (dispatch_zero_runRBounded _ _ _ _ _ rfl hrun)
  | succ j ih =>
      intro qs L more c cs tout B_leaf hk hcells hrun
      rw [List.replicate_succ, List.cons_append] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      cases qs with
      | nil => simp at hk
      | cons q qs' =>
          show RunRejectBounded (dispatch_by_bit (qLeafLoop D ntm q)
                (seq moveRightOnce (loopDispatchB D ntm qs').2))
                ⟨L, Symbol.one, List.replicate j Symbol.one ++ Symbol.zero :: more⟩ tout (B_leaf + 2 * (j + 1) + 1)
          have hne : List.replicate j Symbol.one ++ Symbol.zero :: more ≠ [] := by
            simp [List.append_eq_nil_iff]
          obtain ⟨c', cs', hcs'⟩ := List.exists_cons_of_ne_nil hne
          rw [hcs']
          have hrep : List.replicate j Symbol.one ++ (Symbol.one :: L)
              = List.replicate (j + 1) Symbol.one ++ L := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          have ihrun : RunRejectBounded (qLeafLoop D ntm ((qs'.drop j).headD dq))
              ⟨List.replicate j Symbol.one ++ (Symbol.one :: L), Symbol.zero, more⟩ tout B_leaf := by
            rw [hrep]; exact hrun
          have hih := ih qs' (Symbol.one :: L) more c' cs' tout B_leaf
            (by simp only [List.length_cons] at hk; omega) hcs'.symm ihrun
          have hmr : RunBounded moveRightOnce ⟨L, Symbol.one, c' :: cs'⟩ ⟨Symbol.one :: L, c', cs'⟩ 1 := by
            have h := moveRightOnce_runBounded ⟨L, Symbol.one, c' :: cs'⟩
            rwa [show (⟨L, Symbol.one, c' :: cs'⟩ : Tape).moveRight = ⟨Symbol.one :: L, c', cs'⟩
              from by simp [Tape.moveRight]] at h
          exact runRejectBounded_mono (by omega)
            (dispatch_one_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded hmr hih))

/-- **`driverLoopBody_reject_runBounded`** — the full per-iteration body, REJECT case (`B_leaf + 2q + 1`). -/
theorem driverLoopBody_reject_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (L more : List Symbol)
    (c : Symbol) (cs : List Symbol) (tout : Tape) (B_leaf : Nat)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero :: more)
    (hleaf : RunRejectBounded (qLeafLoop D ntm q)
        ⟨List.replicate q.val Symbol.one ++ L, Symbol.zero, more⟩ tout B_leaf) :
    RunRejectBounded (driverLoopBody D ntm) ⟨L, c, cs⟩ tout (B_leaf + 2 * q.val + 1) := by
  have hlt : q.val < (List.finRange n).length := by
    simp only [List.length_finRange]; exact q.isLt
  refine loopDispatchB_descends_reject_runBounded D ntm q q.val (List.finRange n) L more c cs tout B_leaf
    (by simp only [List.length_finRange]; exact q.isLt) hcells ?_
  have he : ((List.finRange n).drop q.val).headD q = q := by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hlt]
    simp [List.getElem_finRange]
  rw [he]; exact hleaf

-- ============================================================================
-- B_loop — cfgTape instantiation: one sim step at the q-region layout (right move).
-- ============================================================================

/-- **`simStepQ_step_right_runBounded`** — one full simulation step (right head-move) at the
    cfgTape layout, step-bounded. Mirror of `simStepQ_step_right` with bounded leaves
    (`applyTr_right_runBounded` [const 10] + `qWrite_runBounded`). Bound is linear in the
    layout sizes. -/
theorem simStepQ_step_right_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat) (q' : Fin n)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqrne : qr ≠ [])
    (hq : q'.val ≤ qr.length) (hdrop : qr.drop q'.val ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    RunBounded (simStepQ D ntm q)
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop q'.val).length Symbol.zero ++ List.replicate q'.val Symbol.one
          ++ [Symbol.blank], Symbol.blank,
        ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: ntmLeftCodes').reverse ++ Symbol.mark ::
          (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩
      (ntmLeftCodes'.length + 2 * rightCodes.length + 2 * qr.length + 2 * Kc + 3 * i + 41) := by
  have hw2 : ∀ (x : Symbol), (code2 x).1 ≠ Symbol.blank ∧ (code2 x).2 ≠ Symbol.blank := by
    intro x; cases x <;> exact ⟨by decide, by decide⟩
  have happly : RunBounded (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨(code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])), Symbol.mark,
        rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ 10 := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_right_runBounded (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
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
  have hqwrite := qWrite_runBounded q'.val
    ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1 :: ntmLeftCodes')
    qr (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more) hnlc' hqr hqrne hq hdrop
  refine runBounded_mono ?_ (simStepQ_applies_runBounded D ntm q σ i rightCodes
    (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc q' _ _ 10 _
    hiD hrcb hrcm hns happly hqwrite)
  simp only [List.length_cons]
  omega

/-- **`simStepQ_step_stay_runBounded`** — one full sim step (stay), cfgTape layout. -/
theorem simStepQ_step_stay_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat) (q' : Fin n)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqrne : qr ≠ [])
    (hq : q'.val ≤ qr.length) (hdrop : qr.drop q'.val ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    RunBounded (simStepQ D ntm q)
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop q'.val).length Symbol.zero ++ List.replicate q'.val Symbol.one
          ++ [Symbol.blank], Symbol.blank,
        ntmLeftCodes'.reverse ++ Symbol.mark ::
          (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩
      (ntmLeftCodes'.length + 2 * rightCodes.length + 2 * qr.length + 2 * Kc + 3 * i + 34) := by
  have happly : RunBounded (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ 5 := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_stay_runBounded (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm (code2 σ).1 (code2 σ).2
  have hqwrite := qWrite_runBounded q'.val ntmLeftCodes' qr
    ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)) hnlc hqr hqrne hq hdrop
  refine runBounded_mono ?_ (simStepQ_applies_runBounded D ntm q σ i rightCodes
    (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc q' _ _ 5 _
    hiD hrcb hrcm hns happly hqwrite)
  omega

/-- **`simStepQ_step_left_runBounded`** — one full sim step (left), cfgTape layout. -/
theorem simStepQ_step_left_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (a b : Symbol) (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat) (q' : Fin n)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqrne : qr ≠ [])
    (hq : q'.val ≤ qr.length) (hdrop : qr.drop q'.val ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left) :
    RunBounded (simStepQ D ntm q)
      ⟨a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop q'.val).length Symbol.zero ++ List.replicate q'.val Symbol.one
          ++ [Symbol.blank], Symbol.blank,
        ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩
      (ntmLeftCodes'.length + 2 * rightCodes.length + 2 * qr.length + 2 * Kc + 3 * i + 39) := by
  have happly : RunBounded (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        b :: a :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ 10 := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_left_runBounded (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm a b (code2 σ).1 (code2 σ).2
  have hqwrite := qWrite_runBounded q'.val ntmLeftCodes' qr
    (b :: a :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)) hnlc hqr hqrne hq hdrop
  refine runBounded_mono ?_ (simStepQ_applies_runBounded D ntm q σ i rightCodes
    (a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc q' _ _ 10 _
    hiD hrcb hrcm hns happly hqwrite)
  omega

/-- **`qLeafLoop_step_right_runBounded`** — one full driver-body iteration at the cfgTape
    layout (right move), step-bounded. Mirror of `qLeafLoop_step_right` via `qLeafLoop_runBounded`
    + `simStepQ_step_right_runBounded`. Bound linear in `|ntmLeftCodes|`, `|rightCodes|`, `n`, `Kc`, `i`. -/
theorem qLeafLoop_step_right_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    RunBounded (qLeafLoop D ntm q)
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
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      (2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) := by
  have hqlt : q.val < n := q.isLt
  have hqlt' : q'.val < n := q'.isLt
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
  have hstep := simStepQ_step_right_runBounded D ntm q σ i ntmLeftCodes.reverse rightCodes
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
  refine runBounded_mono ?_ (qLeafLoop_runBounded D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero) _ _ ?_ ?_ ?_ hstep)
  · simp only [List.length_append, List.length_replicate, List.length_reverse, List.length_cons,
      List.length_nil]
    omega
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

/-- **`driverLoopBody_step_right_runBounded`** — one full driver iteration at the cfgTape layout
    (right move), step-bounded. -/
theorem driverLoopBody_step_right_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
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
    RunBounded (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: ntmLeftCodes.reverse).reverse ++ Symbol.mark ::
            (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      ((2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) + 2 * q.val + 1) :=
  driverLoopBody_runBounded D ntm q [Symbol.blank] _ c cs _ _ hcells
    (qLeafLoop_step_right_runBounded D ntm q σ i q' ntmLeftCodes rightCodes more Kc hiD hlcb hlcm hrcb hrcm hns hm)

/-- **`qLeafLoop_step_stay_runBounded`** — full driver-body iteration at cfgTape (stay move). -/
theorem qLeafLoop_step_stay_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (q' : Fin n) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    RunBounded (qLeafLoop D ntm q)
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
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      (2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) := by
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
  have hstep := simStepQ_step_stay_runBounded D ntm q σ i ntmLeftCodes.reverse rightCodes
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
  refine runBounded_mono ?_ (qLeafLoop_runBounded D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero) _ _ ?_ ?_ ?_ hstep)
  · simp only [List.length_append, List.length_replicate, List.length_reverse, List.length_cons,
      List.length_nil]
    omega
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

/-- **`driverLoopBody_step_stay_runBounded`**. -/
theorem driverLoopBody_step_stay_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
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
    RunBounded (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes.reverse.reverse ++ Symbol.mark ::
            (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      ((2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) + 2 * q.val + 1) :=
  driverLoopBody_runBounded D ntm q [Symbol.blank] _ c cs _ _ hcells
    (qLeafLoop_step_stay_runBounded D ntm q σ i q' ntmLeftCodes rightCodes more Kc hiD hlcb hlcm hrcb hrcm hns hm)

/-- **`qLeafLoop_step_left_runBounded`** — full driver-body iteration at cfgTape (left move). -/
theorem qLeafLoop_step_left_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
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
    RunBounded (qLeafLoop D ntm q)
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
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      (2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) := by
  have hqlt : q.val < n := q.isLt
  have hlen : ntmLeftCodes.length = ntmLeftCodes'.length + 2 := by
    have := congrArg List.length hdecomp; rw [List.length_reverse] at this
    simp only [List.length_cons] at this; omega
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
  have hstep := simStepQ_step_left_runBounded D ntm q σ i a b ntmLeftCodes' rightCodes
    (List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero) more Kc q'
    hiD hrcb hrcm hnlc' hqr_nb hqrne (by rw [hqrlen]; omega) hdrop hns hm
  have hdroplen : ((List.replicate q.val Symbol.one ++ List.replicate (n - q.val) Symbol.zero).drop q'.val).length
      = n - q'.val := by rw [List.length_drop, hqrlen]
  rw [hdroplen] at hstep
  have hrev : (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero).reverse
      = List.replicate (n - q'.val) Symbol.zero ++ List.replicate q'.val Symbol.one := by
    rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]
  rw [← hrev] at hstep
  rw [← hdecomp] at hstep
  have hnq : n - q.val - 1 + 1 = n - q.val := by omega
  have hmatch := qregion_reverse_match q.val (n - q.val - 1) ntmLeftCodes
  rw [hnq] at hmatch
  rw [← hmatch] at hstep
  refine runBounded_mono ?_ (qLeafLoop_runBounded D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero) _ _ ?_ ?_ ?_ hstep)
  · simp only [List.length_append, List.length_replicate, List.length_reverse, List.length_cons,
      List.length_nil]
    omega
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

/-- **`driverLoopBody_step_left_runBounded`**. -/
theorem driverLoopBody_step_left_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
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
    RunBounded (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((List.replicate q'.val Symbol.one ++ List.replicate (n - q'.val) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      ((2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) + 2 * q.val + 1) :=
  driverLoopBody_runBounded D ntm q [Symbol.blank] _ c cs _ _ hcells
    (qLeafLoop_step_left_runBounded D ntm q σ i q' ntmLeftCodes rightCodes more Kc a b ntmLeftCodes'
      hiD hlcb hlcm hrcb hrcm hns hm hdecomp)

-- ============================================================================
-- B_loop — accept-step at the cfgTape layout (for the final accepting iteration).
-- ============================================================================

/-- **`simStepQ_accept_step_right_runBounded`** — accept sim step (right move) at cfgTape. -/
theorem simStepQ_accept_step_right_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqr2 : qr.drop 1 ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    RunBounded (simStepQ D ntm q)
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop 1).length Symbol.zero ++ Symbol.mark :: [Symbol.blank],
        Symbol.blank,
        ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: ntmLeftCodes').reverse ++ Symbol.mark ::
          (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩
      (ntmLeftCodes'.length + 2 * rightCodes.length + 2 * qr.length + 2 * Kc + 3 * i + 41) := by
  have hw2 : ∀ (x : Symbol), (code2 x).1 ≠ Symbol.blank ∧ (code2 x).2 ≠ Symbol.blank := by
    intro x; cases x <;> exact ⟨by decide, by decide⟩
  have happly : RunBounded (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨(code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])), Symbol.mark,
        rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩ 10 := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_right_runBounded (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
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
  have hawrite := qWriteAccept_runBounded
    ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1 :: ntmLeftCodes')
    qr (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more) hnlc' hqr hqr2
  refine runBounded_mono ?_ (simStepQ_accept_applies_runBounded D ntm q σ i rightCodes
    (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc _ _ 10 _
    hiD hrcb hrcm hns happly hawrite)
  simp only [List.length_cons]
  omega

/-- **`simStepQ_accept_step_stay_runBounded`**. -/
theorem simStepQ_accept_step_stay_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqr2 : qr.drop 1 ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    RunBounded (simStepQ D ntm q)
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop 1).length Symbol.zero ++ Symbol.mark :: [Symbol.blank],
        Symbol.blank,
        ntmLeftCodes'.reverse ++ Symbol.mark ::
          (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩
      (ntmLeftCodes'.length + 2 * rightCodes.length + 2 * qr.length + 2 * Kc + 3 * i + 36) := by
  have happly : RunBounded (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ 5 := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_stay_runBounded (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm (code2 σ).1 (code2 σ).2
  have hawrite := qWriteAccept_runBounded ntmLeftCodes' qr
    ((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)) hnlc hqr hqr2
  refine runBounded_mono ?_ (simStepQ_accept_applies_runBounded D ntm q σ i rightCodes
    (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc _ _ 5 _
    hiD hrcb hrcm hns happly hawrite)
  omega

/-- **`simStepQ_accept_step_left_runBounded`**. -/
theorem simStepQ_accept_step_left_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (a b : Symbol) (ntmLeftCodes' rightCodes qr more : List Symbol) (Kc : Nat)
    (hiD : i < D)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hnlc : ∀ s ∈ ntmLeftCodes', s ≠ Symbol.blank)
    (hqr : ∀ s ∈ qr, s ≠ Symbol.blank) (hqr2 : qr.drop 1 ≠ [])
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left) :
    RunBounded (simStepQ D ntm q)
      ⟨a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
          (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩
      ⟨List.replicate (qr.drop 1).length Symbol.zero ++ Symbol.mark :: [Symbol.blank],
        Symbol.blank,
        ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩
      (ntmLeftCodes'.length + 2 * rightCodes.length + 2 * qr.length + 2 * Kc + 3 * i + 41) := by
  have happly : RunBounded (applyTr (((ntm.choices q σ).drop i).headD rejectTr))
      ⟨a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more⟩
      ⟨ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]), Symbol.mark,
        b :: a :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
          :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
          :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
            ++ List.replicate i Symbol.blank ++ Symbol.blank :: more)⟩ 10 := by
    rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more
        = (code2 σ).1 :: (code2 σ).2 :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ List.replicate i Symbol.blank ++ Symbol.blank :: more) from by
      rw [code_eq_code2]; rfl]
    exact applyTr_left_runBounded (ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank]))
      (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)
      (((ntm.choices q σ).drop i).headD rejectTr) hm a b (code2 σ).1 (code2 σ).2
  have hawrite := qWriteAccept_runBounded ntmLeftCodes' qr
    (b :: a :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
      :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
      :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++ List.replicate i Symbol.blank
        ++ Symbol.blank :: more)) hnlc hqr hqr2
  refine runBounded_mono ?_ (simStepQ_accept_applies_runBounded D ntm q σ i rightCodes
    (a :: b :: ntmLeftCodes' ++ Symbol.blank :: (qr.reverse ++ [Symbol.blank])) more Kc _ _ 10 _
    hiD hrcb hrcm hns happly hawrite)
  omega

/-- **`qLeafLoop_accept_step_right_runBounded`** — accept body iteration at cfgTape (right move).
    The new q-region is the `mark`-region (so the next loop re-entry exits-accept). -/
theorem qLeafLoop_accept_step_right_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right) :
    RunBounded (qLeafLoop D ntm q)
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
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      (2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) := by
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
  have hstep := simStepQ_accept_step_right_runBounded D ntm q σ i ntmLeftCodes.reverse rightCodes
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
  refine runBounded_mono ?_ (qLeafLoop_runBounded D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (Symbol.mark :: List.replicate (n - 1) Symbol.zero) _ _ ?_ ?_ ?_ hstep)
  · simp only [List.length_append, List.length_replicate, List.length_reverse, List.length_cons]
    omega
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

/-- **`driverLoopBody_accept_step_right_runBounded`**. -/
theorem driverLoopBody_accept_step_right_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    RunBounded (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((Symbol.mark :: List.replicate (n - 1) Symbol.zero)
          ++ Symbol.blank ::
          (((code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: ntmLeftCodes.reverse).reverse ++ Symbol.mark ::
            (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      ((2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) + 2 * q.val + 1) :=
  driverLoopBody_runBounded D ntm q [Symbol.blank] _ c cs _ _ hcells
    (qLeafLoop_accept_step_right_runBounded D ntm q σ i ntmLeftCodes rightCodes more Kc hn2
      hiD hlcb hlcm hrcb hrcm hns hm)

/-- **`qLeafLoop_accept_step_stay_runBounded`** — accept body iteration at cfgTape (stay move). -/
theorem qLeafLoop_accept_step_stay_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay) :
    RunBounded (qLeafLoop D ntm q)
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
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      (2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) := by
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
  have hstep := simStepQ_accept_step_stay_runBounded D ntm q σ i ntmLeftCodes.reverse rightCodes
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
  refine runBounded_mono ?_ (qLeafLoop_runBounded D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (Symbol.mark :: List.replicate (n - 1) Symbol.zero) _ _ ?_ ?_ ?_ hstep)
  · simp only [List.length_append, List.length_replicate, List.length_reverse, List.length_cons]
    omega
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

/-- **`driverLoopBody_accept_step_stay_runBounded`**. -/
theorem driverLoopBody_accept_step_stay_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (c : Symbol) (cs : List Symbol) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    RunBounded (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((Symbol.mark :: List.replicate (n - 1) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes.reverse.reverse ++ Symbol.mark ::
            (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      ((2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) + 2 * q.val + 1) :=
  driverLoopBody_runBounded D ntm q [Symbol.blank] _ c cs _ _ hcells
    (qLeafLoop_accept_step_stay_runBounded D ntm q σ i ntmLeftCodes rightCodes more Kc hn2
      hiD hlcb hlcm hrcb hrcm hns hm)

/-- **`qLeafLoop_accept_step_left_runBounded`** — accept body iteration at cfgTape (left move). -/
theorem qLeafLoop_accept_step_left_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol) (i : Nat)
    (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (a b : Symbol) (ntmLeftCodes' : List Symbol) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left)
    (hdecomp : ntmLeftCodes.reverse = a :: b :: ntmLeftCodes') :
    RunBounded (qLeafLoop D ntm q)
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
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      (2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) := by
  have hqlt : q.val < n := q.isLt
  have hlen : ntmLeftCodes.length = ntmLeftCodes'.length + 2 := by
    have := congrArg List.length hdecomp; rw [List.length_reverse] at this
    simp only [List.length_cons] at this; omega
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
  have hstep := simStepQ_accept_step_left_runBounded D ntm q σ i a b ntmLeftCodes' rightCodes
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
  refine runBounded_mono ?_ (qLeafLoop_runBounded D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more))
    (Symbol.mark :: List.replicate (n - 1) Symbol.zero) _ _ ?_ ?_ ?_ hstep)
  · simp only [List.length_append, List.length_replicate, List.length_reverse, List.length_cons]
    omega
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

/-- **`driverLoopBody_accept_step_left_runBounded`**. -/
theorem driverLoopBody_accept_step_left_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat)
    (a b : Symbol) (ntmLeftCodes' : List Symbol) (c : Symbol) (cs : List Symbol) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hlcb : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.accept)
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left)
    (hdecomp : ntmLeftCodes.reverse = a :: b :: ntmLeftCodes')
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    RunBounded (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
      (headAt [Symbol.blank]
        ((Symbol.mark :: List.replicate (n - 1) Symbol.zero)
          ++ Symbol.blank ::
          (ntmLeftCodes'.reverse ++ Symbol.mark :: b :: a
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).1
            :: (code2 (((ntm.choices q σ).drop i).headD rejectTr).write).2
            :: (rightCodes ++ List.replicate (Kc + 2) Symbol.blank
              ++ List.replicate i Symbol.blank ++ Symbol.blank :: more))))
      ((2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) + 2 * q.val + 1) :=
  driverLoopBody_runBounded D ntm q [Symbol.blank] _ c cs _ _ hcells
    (qLeafLoop_accept_step_left_runBounded D ntm q σ i ntmLeftCodes rightCodes more Kc a b ntmLeftCodes'
      hn2 hiD hlcb hlcm hrcb hrcm hns hm hdecomp)

-- ============================================================================
-- B_loop — the REJECT step at the cfgTape layout (the halt-rejecting iteration).
-- Move-INDEPENDENT: the reject leaf neither moves nor writes, so one lemma covers
-- all three move directions (mirror of `driverLoop_reject_tape`, body-level only).
-- ============================================================================

/-- **`driverLoopBody_reject_step_runBounded`** — full body iteration at cfgTape, REJECT case.
    Uniform bound matching the running/accept wrappers so all per-iteration shapes share one
    bound in the loop assembly. -/
theorem driverLoopBody_reject_step_runBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (ntmLeftCodes rightCodes more : List Symbol) (Kc : Nat) (c : Symbol) (cs : List Symbol)
    (hiD : i < D)
    (hlcm : ∀ s ∈ ntmLeftCodes, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ rightCodes, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.halted HaltState.reject)
    (hcells : c :: cs = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
          ++ Symbol.mark :: (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more)))) :
    ∃ tout, RunRejectBounded (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩ tout
      (2 * ntmLeftCodes.length + 2 * rightCodes.length + 4 * n + 2 * Kc + 3 * i + 46) := by
  have hqlt : q.val < n := q.isLt
  have hpre : ∀ s ∈ List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes,
      s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  have hsimstep := simStepCLQ_reject_runBounded D (ntm.choices q σ) σ i rightCodes
    ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes).reverse
      ++ Symbol.zero :: (List.replicate q.val Symbol.one ++ [Symbol.blank])) more Kc hiD hrcb hrcm hns
  have hsq := simStepQ_reject_run_runBounded D ntm q σ rightCodes _ _ Kc _ _ hsimstep
  have hqleafq := qLeafQ_reject_runBounded D ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: ntmLeftCodes)
    (code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate i Symbol.one ++ Symbol.zero :: more)) _ _ hpre hsq
  have hleaf := qLeafLoop_reject_runBounded D ntm q _ _ _ hqleafq
  have hbody := driverLoopBody_reject_runBounded D ntm q [Symbol.blank] _ c cs _ _ hcells hleaf
  refine ⟨_, runRejectBounded_mono ?_ hbody⟩
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

-- ============================================================================
-- B_loop — the cert-EXHAUSTION reject (the [one] sentinel), step-bounded.
-- ============================================================================

/-- `resolveApplyFQ` reading a `blank` index cell halt-REJECTS in 1 step (bounded mirror of
    `resolveApplyFQ_blank_reject`). -/
theorem resolveApplyFQ_blank_reject_runBounded (D : Nat) (cl : List (Transition n))
    (L rest : List Symbol) (B : Nat) (hB : 1 ≤ B) :
    RunRejectBounded (resolveApplyFQ D cl) ⟨L, Symbol.blank, rest⟩ ⟨L, Symbol.blank, rest⟩ B := by
  cases D with
  | zero => exact runRejectBounded_mono hB (rejectTMn_rejectBounded ⟨L, Symbol.blank, rest⟩)
  | succ D' =>
      refine runRejectBounded_of_step (resolveApplyFQ (D' + 1) cl) _ _ B ?_ hB
      show step (dispatch_by_bit (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
          (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
          ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, rest⟩⟩ = _
      exact step_dispatch_by_bit_blank _ _ ⟨L, Symbol.blank, rest⟩ rfl

/-- Sentinel reject, bounded: `resolveApplyFQ (D'+1)` reading the cert-end `[one]` halt-REJECTS
    within 3 steps (bounded mirror of `resolveApplyFQ_one_reject`). -/
theorem resolveApplyFQ_one_reject_runBounded (D' : Nat) (cl : List (Transition n)) (L : List Symbol)
    (k B : Nat) (hB : 3 ≤ B) :
    RunRejectBounded (resolveApplyFQ (D' + 1) cl) ⟨L, Symbol.one, List.replicate k Symbol.blank⟩
      ⟨Symbol.blank :: L, Symbol.blank, List.replicate (k - 1) Symbol.blank⟩ B := by
  refine runRejectBounded_mono hB ?_
  have hw : RunBounded (writeAndHalt Symbol.blank Direction.right)
      ⟨L, Symbol.one, List.replicate k Symbol.blank⟩
      ⟨Symbol.blank :: L, Symbol.blank, List.replicate (k - 1) Symbol.blank⟩ 1 := by
    refine runBounded_of_step _ _ _ 1 ?_ (Nat.le_refl 1)
    have h := step_writeAndHalt Symbol.blank Direction.right ⟨L, Symbol.one, List.replicate k Symbol.blank⟩
    rw [show applyMove ((⟨L, Symbol.one, List.replicate k Symbol.blank⟩ : Tape).write Symbol.blank)
            Direction.right
        = (⟨Symbol.blank :: L, Symbol.blank, List.replicate (k - 1) Symbol.blank⟩ : Tape) from by
      cases k <;> simp [Tape.write, applyMove, Tape.moveRight, List.replicate_succ]] at h
    exact h
  have hbr := resolveApplyFQ_blank_reject_runBounded D' cl.tail (Symbol.blank :: L)
    (List.replicate (k - 1) Symbol.blank) 1 (Nat.le_refl 1)
  show RunRejectBounded (dispatch_by_bit (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
      (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ D' cl.tail)))
      ⟨L, Symbol.one, List.replicate k Symbol.blank⟩
      ⟨Symbol.blank :: L, Symbol.blank, List.replicate (k - 1) Symbol.blank⟩ 3
  exact dispatch_one_runRBounded _ _ _ _ _ rfl (seqAR_rejectBounded hw hbr)

/-- **`simStepCLQ` exhaustion reject, bounded** (`|rightCodes| + Kc + 10`). The cert-end region
    is the sentinel `one` followed by `k` trailing blanks (`k = 0` is the lone `[one]`). -/
theorem simStepCLQ_exhaust_reject_runBounded (D' : Nat) (cl : List (Transition n)) (σ : Symbol)
    (rightCodes markLeft : List Symbol) (Kc k : Nat)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank) :
    RunRejectBounded (simStepCLQ (D' + 1) cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank ++ (Symbol.one :: List.replicate k Symbol.blank)⟩
      ⟨Symbol.blank :: (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse
          ++ (code σ).reverse ++ Symbol.mark :: markLeft), Symbol.blank,
        List.replicate (k - 1) Symbol.blank⟩
      (rightCodes.length + Kc + 10) := by
  have ha : (code2 σ).1 ≠ Symbol.blank := by cases σ <;> decide
  have hb : (code2 σ).2 ≠ Symbol.blank := by cases σ <;> decide
  have hcode : code σ ++ rightCodes = (code2 σ).1 :: (code2 σ).2 :: rightCodes := by
    rw [code_eq_code2]; rfl
  have hrev : (code σ).reverse = [(code2 σ).2, (code2 σ).1] := by cases σ <;> rfl
  have hmtc := markToChoicesSkip_runBounded (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc
    Symbol.one (List.replicate k Symbol.blank) ha hb hrcb (by decide)
  have hra := resolveApplyFQ_one_reject_runBounded D' cl
    (List.replicate (Kc + 2) Symbol.blank ++ rightCodes.reverse ++ (code σ).reverse
        ++ Symbol.mark :: markLeft) k 3 (Nat.le_refl 3)
  unfold simStepCLQ
  rw [show code σ ++ rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ (Symbol.one :: List.replicate k Symbol.blank)
        = (code2 σ).1 :: (code2 σ).2 :: rightCodes ++ List.replicate (Kc + 2) Symbol.blank
          ++ Symbol.one :: List.replicate k Symbol.blank from by rw [hcode]]
  rw [← hrev] at hmtc
  exact runRejectBounded_mono (by omega) (seqAR_rejectBounded hmtc hra)

-- ============================================================================
-- B_loop — the loop assembly: macro-iteration step bound.
-- ============================================================================

/-- **`driverLoopBody_LoopContinue`** — package a body `RunBounded` (one accepting iteration)
    plus `no_revisit` into a `LoopContinue` for the macro loop. The head cell must not be `mark`
    (a running iteration's q-region first cell is the thermometer `one`/`zero`), so the loop does
    not exit prematurely at re-entry. -/
theorem driverLoopBody_LoopContinue (D : Nat) (ntm : EffNTM n) (hn : 0 < n)
    (t t' : Tape) (B : Nat) (hc : t.head ≠ Symbol.mark)
    (hrb : RunBounded (driverLoopBody D ntm) t t' B) :
    LoopContinue (driverLoopBody D ntm) Symbol.mark B t t' := by
  obtain ⟨N, hN, hcfg, hrun⟩ := hrb
  refine ⟨N, hN, hcfg, hrun, ?_⟩
  intro i hi hcontra
  obtain ⟨hstate, hread⟩ := hcontra
  cases i with
  | zero =>
      rw [steps_zero] at hread
      exact hc hread
  | succ j =>
      exact driverLoopBody_no_revisit D ntm hn t (j + 1) (Nat.succ_pos j) hstate

/-- **`driverLoopBody_step_stay_LoopContinue`** — one running iteration (stay move) at the
    `cfgTape` layout, packaged as a `LoopContinue` for the macro loop. The bound is a parameter
    `B` (with `hB` the exact body bound `≤ B`) so all iterations can share one uniform `B`. -/
theorem driverLoopBody_step_stay_LoopContinue (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (i : Nat) (q' : Fin n) (lc rc more : List Symbol) (Kc B : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) (hrcm : ∀ s ∈ rc, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.stay)
    (hB : 2 * lc.length + 2 * rc.length + 4 * n + 2 * Kc + 3 * i + 46 + (2 * q.val + 1) ≤ B) :
    LoopContinue (driverLoopBody D ntm) Symbol.mark B
      (cfgTape q lc σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more))
      (cfgTape q' lc (((ntm.choices q σ).drop i).headD rejectTr).write rc (Kc + i + 1) more) := by
  have hqlt : q.val < n := q.isLt
  have hn : 0 < n := by omega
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
  have hbody := driverLoopBody_step_stay_runBounded D ntm q σ i q' lc rc more Kc c cs hiD
    hlcb hlcm hrcb hrcm hns hm (hcs.symm.trans hsplit)
  rw [hout] at hbody
  rw [hin]
  exact driverLoopBody_LoopContinue D ntm hn ⟨[Symbol.blank], c, cs⟩ _ B hc
    (runBounded_mono hB hbody)

/-- **`driverLoopBody_step_right_LoopContinue`** — one running iteration (right move) as a
    `LoopContinue`. Head moves right: written cell joins `lc`, head reads `σ'`, `rc'` is the
    new right region. -/
theorem driverLoopBody_step_right_LoopContinue (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ σ' : Symbol)
    (i : Nat) (q' : Fin n) (lc rc' more : List Symbol) (Kc B : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ code σ' ++ rc', s ≠ Symbol.blank)
    (hrcm : ∀ s ∈ code σ' ++ rc', s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.right)
    (hB : 2 * lc.length + 2 * (code σ' ++ rc').length + 4 * n + 2 * Kc + 3 * i + 46
        + (2 * q.val + 1) ≤ B) :
    LoopContinue (driverLoopBody D ntm) Symbol.mark B
      (cfgTape q lc σ (code σ' ++ rc') Kc (List.replicate i Symbol.one ++ Symbol.zero :: more))
      (cfgTape q' (lc ++ code (((ntm.choices q σ).drop i).headD rejectTr).write) σ' rc'
        (Kc + i + 1) more) := by
  have hqlt : q.val < n := q.isLt
  have hn : 0 < n := by omega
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
  have hin : cfgTape q lc σ (code σ' ++ rc') Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTape headAt; rw [hcs]; rfl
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
  have hbody := driverLoopBody_step_right_runBounded D ntm q σ i q' lc (code σ' ++ rc') more Kc c cs
    hiD hlcb hlcm hrcb hrcm hns hm (hcs.symm.trans hsplit)
  rw [hout] at hbody
  rw [hin]
  exact driverLoopBody_LoopContinue D ntm hn ⟨[Symbol.blank], c, cs⟩ _ B hc
    (runBounded_mono hB hbody)

/-- **`driverLoopBody_step_left_LoopContinue`** — one running iteration (left move) as a
    `LoopContinue`. Head moves left: `lc = lc' ++ code prev`, head reads `prev`, written cell
    joins `rc`. -/
theorem driverLoopBody_step_left_LoopContinue (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ prev : Symbol)
    (i : Nat) (q' : Fin n) (lc' rc more : List Symbol) (Kc B : Nat)
    (hiD : i < D)
    (hlcb : ∀ s ∈ lc' ++ code prev, s ≠ Symbol.blank)
    (hlcm : ∀ s ∈ lc' ++ code prev, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) (hrcm : ∀ s ∈ rc, s ≠ Symbol.mark)
    (hns : (((ntm.choices q σ).drop i).headD rejectTr).nextState = MachineState.running q')
    (hm : (((ntm.choices q σ).drop i).headD rejectTr).move = Direction.left)
    (hB : 2 * (lc' ++ code prev).length + 2 * rc.length + 4 * n + 2 * Kc + 3 * i + 46
        + (2 * q.val + 1) ≤ B) :
    LoopContinue (driverLoopBody D ntm) Symbol.mark B
      (cfgTape q (lc' ++ code prev) σ rc Kc (List.replicate i Symbol.one ++ Symbol.zero :: more))
      (cfgTape q' lc' prev (code (((ntm.choices q σ).drop i).headD rejectTr).write ++ rc)
        (Kc + i + 1) more) := by
  have hqlt : q.val < n := q.isLt
  have hn : 0 < n := by omega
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
  have hbody := driverLoopBody_step_left_runBounded D ntm q σ i q' (lc' ++ code prev) rc more Kc
    (code2 prev).2 (code2 prev).1 lc'.reverse c cs
    hiD hlcb hlcm hrcb hrcm hns hm hdecomp (hcs.symm.trans hsplit)
  rw [hout] at hbody
  rw [hin]
  exact driverLoopBody_LoopContinue D ntm hn ⟨[Symbol.blank], c, cs⟩ _ B hc
    (runBounded_mono hB hbody)

/-- **`loopContinue_oneIter`** — a single `LoopContinue` realises one bounded `loop_with_exit`
    iteration: the loop runs from `tin` back to `body.start` on `tout` within `B` steps, running
    throughout (instance of `loop_with_exit_continues` at `K = 1`). -/
theorem loopContinue_oneIter {m : Nat} (body : TM m) (exit_sym : Symbol) (B : Nat) (tin tout : Tape)
    (lc : LoopContinue body exit_sym B tin tout) :
    ∃ S, S ≤ B ∧
      steps (loop_with_exit body exit_sym) ⟨MachineState.running body.start, tin⟩ S
        = ⟨MachineState.running body.start, tout⟩ ∧
      ∀ a ≤ S, ∃ qq, (steps (loop_with_exit body exit_sym)
        ⟨MachineState.running body.start, tin⟩ a).state = MachineState.running qq := by
  obtain ⟨S, hS, hcfg, hrun⟩ := loop_with_exit_continues body exit_sym 1 B
    (fun k => if k = 0 then tin else tout)
    (by intro k hk
        obtain rfl : k = 0 := by omega
        simpa using lc)
  have hcfg' : steps (loop_with_exit body exit_sym) ⟨MachineState.running body.start, tin⟩ S
      = ⟨MachineState.running body.start, tout⟩ := by simpa using hcfg
  refine ⟨S, by simpa using hS, hcfg', ?_⟩
  intro a ha
  rcases Nat.lt_or_eq_of_le ha with h | rfl
  · have := hrun a h; simpa using this
  · rw [hcfg']; exact ⟨body.start, rfl⟩

/-- **`loopContinue_exitAccept`** — a `LoopContinue` whose target tape reads `exit_sym` gives a
    bounded `loop_with_exit` HALT-ACCEPT within `B + 1` steps: the body iteration runs, redirects
    to re-entry reading `exit_sym`, and the loop exits-accepts (`loop_with_exit_runBounded` at
    `K = 1`). The accept-termination brick. -/
theorem loopContinue_exitAccept {m : Nat} (body : TM m) (exit_sym : Symbol) (B : Nat) (tin tmark : Tape)
    (lc : LoopContinue body exit_sym B tin tmark) (hexit : tmark.head = exit_sym) :
    RunBounded (loop_with_exit body exit_sym) tin tmark (B + 1) := by
  have h := loop_with_exit_runBounded body exit_sym 1 B (fun k => if k = 0 then tin else tmark)
    (by intro k hk
        obtain rfl : k = 0 := by omega
        show LoopContinue body exit_sym B tin tmark
        exact lc)
    (show (tmark).read = exit_sym from hexit)
  rw [show (1 : Nat) * B + 1 = B + 1 from by omega] at h
  exact h

/-- **`driverLoop_accept_from_body_bounded`** — bounded mirror of `driverLoop_accept_from_body`:
    a body `RunBounded` ending on the `mark`-region config (`headAt [blank] (mark :: markRest)`)
    yields a `loop_with_exit` HALT-ACCEPT within `B + 1` steps (one body iteration + exit-on-mark).
    -/
theorem driverLoop_accept_from_body_bounded (D : Nat) (ntm : EffNTM n) (c : Symbol)
    (cs markRest : List Symbol) (B : Nat) (hn : 0 < n) (hc : c ≠ Symbol.mark)
    (hbody : RunBounded (driverLoopBody D ntm) ⟨[Symbol.blank], c, cs⟩
        (headAt [Symbol.blank] (Symbol.mark :: markRest)) B) :
    ∃ M tout, M ≤ B + 1 ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, ⟨[Symbol.blank], c, cs⟩⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
  have lc := driverLoopBody_LoopContinue D ntm hn ⟨[Symbol.blank], c, cs⟩
    (headAt [Symbol.blank] (Symbol.mark :: markRest)) B hc hbody
  obtain ⟨N, hNle, hcfg, _⟩ := loopContinue_exitAccept (driverLoopBody D ntm) Symbol.mark B
    ⟨[Symbol.blank], c, cs⟩ (headAt [Symbol.blank] (Symbol.mark :: markRest)) lc rfl
  exact ⟨N, _, hNle, hcfg⟩

/-- **`driverLoopBody_reject_loopBounded`** — a body `RunRejectBounded` (one halt-rejecting
    iteration) at a non-`mark` head yields a bounded `loop_with_exit` HALT-REJECT within `B`
    steps (`loop_with_exit_rejectBounded` at `k = 0`, no preceding continue iterations). The
    reject-termination brick (used for both the explicit-reject and cert-exhaustion endings). -/
theorem driverLoopBody_reject_loopBounded (D : Nat) (ntm : EffNTM n) (hn : 0 < n)
    (tin tfin : Tape) (B : Nat) (hc : tin.head ≠ Symbol.mark)
    (hrb : RunRejectBounded (driverLoopBody D ntm) tin tfin B) :
    ∃ S, S ≤ B ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, tin⟩ S
        = ⟨MachineState.halted HaltState.reject, tfin⟩
      ∧ ∀ a < S, ∃ qq, (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start, tin⟩ a).state = MachineState.running qq := by
  obtain ⟨N, hN, hcfg, hrun⟩ := hrb
  obtain ⟨S, hS, hScfg, hSrun⟩ := loop_with_exit_rejectBounded (driverLoopBody D ntm) Symbol.mark 0 B N
    (fun _ => tin) tfin
    (fun i hi => absurd hi (Nat.not_lt_zero i))
    hN hcfg hrun
    (by intro a ha hcontra
        obtain ⟨hstate, hread⟩ := hcontra
        cases a with
        | zero => rw [steps_zero] at hread; exact hc hread
        | succ j => exact driverLoopBody_no_revisit D ntm hn tin (j + 1) (Nat.succ_pos j) hstate)
  exact ⟨S, by simpa using hS, hScfg, hSrun⟩

/-- **`driverLoopBody_bridge_LoopContinue`** — the unified per-iteration `LoopContinue` at the
    `cfgTapeOf` layout: one running iteration realises `choiceStep`'s tape action `applyMove
    (t.write tr.write) tr.move` on the verifier encoding. Cases on the move and applies the
    matching `driverLoopBody_step_*_LoopContinue`. The uniform bound `4|left| + 4|right| + …`
    works for every move (each code region is `2 ×` a tape side). -/
theorem driverLoopBody_bridge_LoopContinue (D : Nat) (ntm : EffNTM n) (q q' : Fin n) (t : Tape)
    (i : Nat) (more : List Symbol) (Kc B : Nat)
    (hiD : i < D)
    (hns : (((ntm.choices q t.head).drop i).headD rejectTr).nextState = MachineState.running q')
    (hER : (((ntm.choices q t.head).drop i).headD rejectTr).move = Direction.right → t.right ≠ [])
    (hEL : (((ntm.choices q t.head).drop i).headD rejectTr).move = Direction.left → t.left ≠ [])
    (hB : 4 * t.left.length + 4 * t.right.length + 4 * n + 2 * Kc + 3 * i + 46
        + (2 * q.val + 1) ≤ B) :
    LoopContinue (driverLoopBody D ntm) Symbol.mark B
      (cfgTapeOf q t Kc (List.replicate i Symbol.one ++ Symbol.zero :: more))
      (cfgTapeOf q'
        (applyMove (t.write (((ntm.choices q t.head).drop i).headD rejectTr).write)
          (((ntm.choices q t.head).drop i).headD rejectTr).move)
        (Kc + i + 1) more) := by
  cases hmove : (((ntm.choices q t.head).drop i).headD rejectTr).move with
  | stay =>
    have h := driverLoopBody_step_stay_LoopContinue D ntm q t.head i q' (t.left.reverse.flatMap code)
      (t.right.flatMap code) more Kc B hiD
      (fun s hs h => flatMap_code_ne_blank t.left.reverse (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark t.left.reverse (h ▸ hs))
      (fun s hs h => flatMap_code_ne_blank t.right (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark t.right (h ▸ hs))
      hns hmove
      (by simp only [flatMap_code_length, List.length_reverse]; omega)
    simpa [cfgTapeOf, applyMove, Tape.write] using h
  | right =>
    obtain ⟨r, rest, hr⟩ := List.exists_cons_of_ne_nil (hER hmove)
    have hrl : t.right.length = rest.length + 1 := by rw [hr]; simp
    have h := driverLoopBody_step_right_LoopContinue D ntm q t.head r i q' (t.left.reverse.flatMap code)
      (rest.flatMap code) more Kc B hiD
      (fun s hs h => flatMap_code_ne_blank t.left.reverse (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark t.left.reverse (h ▸ hs))
      (fun s hs h => flatMap_code_ne_blank (r :: rest) (by rw [List.flatMap_cons]; exact h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark (r :: rest) (by rw [List.flatMap_cons]; exact h ▸ hs))
      hns hmove
      (by simp only [flatMap_code_length, List.length_reverse, List.length_append, code_length]; omega)
    rw [show List.flatMap code t.left.reverse ++ code (((ntm.choices q t.head).drop i).headD rejectTr).write
          = List.flatMap code ((((ntm.choices q t.head).drop i).headD rejectTr).write :: t.left).reverse
        from by rw [List.reverse_cons, List.flatMap_append]; simp] at h
    simpa [cfgTapeOf, applyMove, Tape.write, Tape.moveRight, hr] using h
  | left =>
    obtain ⟨lh, lt, hl⟩ := List.exists_cons_of_ne_nil (hEL hmove)
    have hll : t.left.length = lt.length + 1 := by rw [hl]; simp
    have h := driverLoopBody_step_left_LoopContinue D ntm q t.head lh i q' (lt.reverse.flatMap code)
      (t.right.flatMap code) more Kc B hiD
      (by intro s hs h; rcases List.mem_append.mp hs with h1 | h1
          · exact flatMap_code_ne_blank lt.reverse (h ▸ h1)
          · exact code_ne_blank lh (h ▸ h1))
      (by intro s hs h; rcases List.mem_append.mp hs with h1 | h1
          · exact flatMap_code_ne_mark lt.reverse (h ▸ h1)
          · exact code_ne_mark lh (h ▸ h1))
      (fun s hs h => flatMap_code_ne_blank t.right (h ▸ hs))
      (fun s hs h => flatMap_code_ne_mark t.right (h ▸ hs))
      hns hmove
      (by simp only [flatMap_code_length, List.length_reverse, List.length_append, code_length]; omega)
    rw [show List.flatMap code lt.reverse ++ code lh
          = List.flatMap code (lh :: lt).reverse
        from by rw [List.reverse_cons, List.flatMap_append]; simp] at h
    simpa [cfgTapeOf, applyMove, Tape.write, Tape.moveLeft, hl] using h

/-- **`driverLoopBody_bridge_choiceStep_loopBounded`** — one driver loop iteration, in
    `choiceStep` form with a step bound: from the verifier encoding of running config `c`, the
    loop reaches that of `choiceStep ntm c i` within `B` steps, running throughout. The bounded
    mirror of `driverLoop_bridge_choiceStep`. -/
theorem driverLoopBody_bridge_choiceStep_loopBounded (D : Nat) (ntm : EffNTM n) (c : Config n)
    (i : Nat) (more : List Symbol) (Kc B : Nat) (q q' : Fin n)
    (hq : c.state = MachineState.running q)
    (hiD : i < D)
    (hns : (((ntm.choices q c.tape.read).drop i).headD rejectTr).nextState
      = MachineState.running q')
    (hER : (((ntm.choices q c.tape.read).drop i).headD rejectTr).move = Direction.right →
      c.tape.right ≠ [])
    (hEL : (((ntm.choices q c.tape.read).drop i).headD rejectTr).move = Direction.left →
      c.tape.left ≠ [])
    (hB : 4 * c.tape.left.length + 4 * c.tape.right.length + 4 * n + 2 * Kc + 3 * i + 46
        + (2 * q.val + 1) ≤ B) :
    ∃ M, M ≤ B ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
        = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q' (ntm.choiceStep c i).tape (Kc + i + 1) more⟩
      ∧ ∀ a ≤ M, ∃ qq, (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ a).state
          = MachineState.running qq := by
  have lc := driverLoopBody_bridge_LoopContinue D ntm q q' c.tape i more Kc B hiD hns hER hEL hB
  obtain ⟨M, hMle, hcfg, hpre⟩ := loopContinue_oneIter _ _ _ _ _ lc
  refine ⟨M, hMle, ?_, hpre⟩
  rw [show (ntm.choiceStep c i).tape
        = applyMove (c.tape.write (((ntm.choices q c.tape.read).drop i).headD rejectTr).write)
            (((ntm.choices q c.tape.read).drop i).headD rejectTr).move
      from by rw [choiceStep_running ntm c i q q' hq hns]]
  exact hcfg

/-- **`driverLoop_runMany_bounded`** — the step-bounded mirror of `driverLoop_runMany`. Replaying
    a running choice sequence `is` drives the loop from `cfgTapeOf q c.tape Kc (encSym is ++ more)`
    to `cfgTapeOf qf (runChoices c is).tape (Kc + sumPlus is) more` within `B_body · |is|` steps,
    running throughout. The uniform per-iteration bound `B_body` is supplied via `Sz` (total tape
    size bound, from `runChoices_total_length_le`), `Kcm` (separator bound), and `hBdef`. -/
theorem driverLoop_runMany_bounded (D : Nat) (ntm : EffNTM n) :
    ∀ (is : List Nat) (c : Config n) (q : Fin n) (Kc Sz Kcm B_body : Nat) (more : List Symbol),
    c.state = MachineState.running q →
    (∀ k, k ≤ is.length → ∃ qk, (ntm.runChoices c (is.take k)).state = MachineState.running qk) →
    (∀ i ∈ is, i < D) →
    is.length ≤ c.tape.left.length → is.length ≤ c.tape.right.length →
    c.tape.left.length + c.tape.right.length + is.length ≤ Sz →
    Kc + sumPlus is ≤ Kcm →
    4 * Sz + 6 * n + 2 * Kcm + 3 * D + 47 ≤ B_body →
    ∃ M qf, steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ M
      = ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf qf (ntm.runChoices c is).tape (Kc + sumPlus is) more⟩
      ∧ (ntm.runChoices c is).state = MachineState.running qf
      ∧ M ≤ B_body * is.length
      ∧ ∀ j, j ≤ M → ∃ qq,
        (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ j).state = MachineState.running qq := by
  intro is
  induction is with
  | nil =>
    intro c q Kc Sz Kcm B_body more hq _ _ _ _ _ _ _
    refine ⟨0, q, ?_, ?_, ?_, ?_⟩
    · simp [EffNTM.runChoices]
    · simpa [EffNTM.runChoices] using hq
    · simp
    · intro j hj
      obtain rfl : j = 0 := Nat.le_zero.1 hj
      exact ⟨(driverLoopBody D ntm).start, rfl⟩
  | cons i rest ih =>
    intro c q Kc Sz Kcm B_body more hq hrun hbound hpadL hpadR hSize hKc hBdef
    simp only [List.length_cons] at hpadL hpadR hSize
    rw [sumPlus_cons] at hKc
    obtain ⟨q1, hq1⟩ := hrun 1 (by simp)
    have hq1' : (ntm.choiceStep c i).state = MachineState.running q1 := hq1
    have hns := choiceStep_running_imp ntm c i q q1 hq hq1'
    have hiD : i < D := hbound i (by simp)
    have hRne : c.tape.right ≠ [] := by intro h; rw [h] at hpadR; simp at hpadR
    have hLne : c.tape.left ≠ [] := by intro h; rw [h] at hpadL; simp at hpadL
    have hB1 : 4 * c.tape.left.length + 4 * c.tape.right.length + 4 * n + 2 * Kc + 3 * i + 46
        + (2 * q.val + 1) ≤ B_body := by
      have hq' := q.isLt
      have hKcle : Kc ≤ Kc + (i + 1 + sumPlus rest) := Nat.le_add_right _ _
      omega
    obtain ⟨M1, hM1le, hstep1, hpre1⟩ :=
      driverLoopBody_bridge_choiceStep_loopBounded D ntm c i (encSym rest ++ more) Kc B_body q q1
        hq hiD hns (fun _ => hRne) (fun _ => hLne) hB1
    have hrun' : ∀ k, k ≤ rest.length →
        ∃ qk, (ntm.runChoices (ntm.choiceStep c i) (rest.take k)).state
          = MachineState.running qk := by
      intro k hk
      have h := hrun (k + 1) (by simp; omega)
      rwa [show (i :: rest).take (k + 1) = i :: rest.take k from rfl,
        show ntm.runChoices c (i :: rest.take k)
          = ntm.runChoices (ntm.choiceStep c i) (rest.take k) from rfl] at h
    have hpadL' : rest.length ≤ (ntm.choiceStep c i).tape.left.length := by
      have := choiceStep_left_length_ge ntm c i; omega
    have hpadR' : rest.length ≤ (ntm.choiceStep c i).tape.right.length := by
      have := choiceStep_right_length_ge ntm c i; omega
    have hSize' : (ntm.choiceStep c i).tape.left.length + (ntm.choiceStep c i).tape.right.length
        + rest.length ≤ Sz := by
      have ht := choiceStep_total_length_le ntm c i; omega
    have hKc' : (Kc + i + 1) + sumPlus rest ≤ Kcm := by omega
    obtain ⟨M2, qf, hstep2, hstate2, hM2le, hpre2⟩ :=
      ih (ntm.choiceStep c i) q1 (Kc + i + 1) Sz Kcm B_body more hq1'
        hrun' (fun i' hi' => hbound i' (List.mem_cons_of_mem _ hi')) hpadL' hpadR'
        hSize' hKc' hBdef
    have hin : encSym (i :: rest) ++ more
        = List.replicate i Symbol.one ++ Symbol.zero :: (encSym rest ++ more) := by
      rw [encSym_cons, List.append_assoc]; rfl
    have hrc : ntm.runChoices c (i :: rest) = ntm.runChoices (ntm.choiceStep c i) rest := rfl
    refine ⟨M1 + M2, qf, ?_, ?_, ?_, ?_⟩
    · rw [hin, steps_add, hstep1, hstep2, hrc, sumPlus_cons]
      congr 2; omega
    · rw [hrc]; exact hstate2
    · rw [List.length_cons, Nat.mul_succ]; omega
    · intro j hj
      rw [hin]
      by_cases hjm : j ≤ M1
      · exact hpre1 j hjm
      · obtain ⟨j', rfl⟩ : ∃ j', j = M1 + j' := ⟨j - M1, by omega⟩
        rw [steps_add, hstep1]
        exact hpre2 j' (by omega)

-- ============================================================================
-- B_loop — the cert-EXHAUSTION halting bound (the loop always terminates).
-- ============================================================================

/-- **`driverLoop_exhaust_tape_loopBounded`** — step-bounded mirror of `driverLoop_exhaust_tape`:
    from `cfgTape q lc σ rc Kc (one :: replicate k blank)` (cert region = sentinel `one` + `k`
    trailing blanks) the loop HALT-REJECTS within `2|lc| + 2|rc| + Kc + n + q + 19` steps,
    running throughout. -/
theorem driverLoop_exhaust_tape_loopBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (lc rc : List Symbol) (Kc k : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hlcb : ∀ s ∈ lc, s ≠ Symbol.blank) (hlcm : ∀ s ∈ lc, s ≠ Symbol.mark)
    (hrcb : ∀ s ∈ rc, s ≠ Symbol.blank) :
    ∃ M tout, M ≤ 2 * lc.length + 2 * rc.length + Kc + n + q.val + 19 ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ rc Kc (Symbol.one :: List.replicate k Symbol.blank)⟩ M
        = ⟨MachineState.halted HaltState.reject, tout⟩
      ∧ ∀ a < M, ∃ qq, (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTape q lc σ rc Kc (Symbol.one :: List.replicate k Symbol.blank)⟩ a).state
          = MachineState.running qq := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have hqlt : q.val < n := q.isLt
  have hn : 0 < n := by omega
  have hsplit : cfgList q lc σ rc Kc (Symbol.one :: List.replicate k Symbol.blank)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
          ++ Symbol.mark :: (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank
            ++ (Symbol.one :: List.replicate k Symbol.blank))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q lc σ rc Kc (Symbol.one :: List.replicate k Symbol.blank) ≠ [] by
      rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTape q lc σ rc Kc (Symbol.one :: List.replicate k Symbol.blank)
      = ⟨[Symbol.blank], c, cs⟩ := by
    unfold cfgTape headAt; rw [hcs]; rfl
  have hpre : ∀ s ∈ List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc,
      s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact hlcm s h2
  have hsc := simStepCLQ_exhaust_reject_runBounded D' (ntm.choices q σ) σ rc
    ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc).reverse
      ++ Symbol.zero :: (List.replicate q.val Symbol.one ++ [Symbol.blank])) Kc k hrcb
  have hsq := simStepQ_reject_run_runBounded (D' + 1) ntm q σ rc _ _ Kc _ _ hsc
  have hqleafq := qLeafQ_reject_runBounded (D' + 1) ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: lc)
    (code σ ++ rc ++ List.replicate (Kc + 2) Symbol.blank
      ++ (Symbol.one :: List.replicate k Symbol.blank)) _ _ hpre hsq
  have hleaf := qLeafLoop_reject_runBounded (D' + 1) ntm q _ _ _ hqleafq
  have hbody := driverLoopBody_reject_runBounded (D' + 1) ntm q [Symbol.blank] _ c cs _ _
    (hcs.symm.trans hsplit) hleaf
  obtain ⟨S, hSle, hScfg, hSrun⟩ := driverLoopBody_reject_loopBounded (D' + 1) ntm hn
    ⟨[Symbol.blank], c, cs⟩ _ _ hc hbody
  refine ⟨S, _, ?_, by rw [hin]; exact hScfg, by rw [hin]; exact hSrun⟩
  have hb := hSle
  simp only [List.length_append, List.length_reverse, List.length_replicate, List.length_cons,
    List.length_nil] at hb
  omega

/-- **`driverLoop_exhaust_loopBounded`** — cfgTapeOf form of the exhaustion halting bound (cert
    region = sentinel `one` + `k` trailing blanks). -/
theorem driverLoop_exhaust_loopBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (t : Tape) (Kc k : Nat)
    (hn2 : 2 ≤ n) (hD : 0 < D) :
    ∃ M tout, M ≤ 2 * (2 * t.left.length) + 2 * (2 * t.right.length) + Kc + n + q.val + 19 ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q t Kc (Symbol.one :: List.replicate k Symbol.blank)⟩ M
        = ⟨MachineState.halted HaltState.reject, tout⟩
      ∧ ∀ a < M, ∃ qq, (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q t Kc (Symbol.one :: List.replicate k Symbol.blank)⟩ a).state
          = MachineState.running qq := by
  obtain ⟨M, tout, hMle, hcfg, hrun⟩ := driverLoop_exhaust_tape_loopBounded D ntm q t.head
    (t.left.reverse.flatMap code) (t.right.flatMap code) Kc k hn2 hD
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
  refine ⟨M, tout, ?_, hcfg, hrun⟩
  rw [flatMap_code_length, flatMap_code_length, List.length_reverse] at hMle
  omega

/-- **`driverLoop_exhausts_of_run_bounded`** — the FULL cert-exhaustion HALTING bound: replaying
    a running `is` then hitting the `[one]` sentinel, the loop HALT-REJECTS within `B_body·(|is|+1)`
    steps. The bounded mirror of `driverLoop_exhausts_of_run`; with `|is|` bounded by the cert
    region this is the driver loop's poly halting bound on (exhausting) inputs. -/
theorem driverLoop_exhausts_of_run_bounded (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q qf : Fin n) (Kc Sz Kcm B_body k : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hSize : c.tape.left.length + c.tape.right.length + is.length ≤ Sz)
    (hKc : Kc + sumPlus is ≤ Kcm)
    (hBdef : 4 * Sz + 6 * n + 2 * Kcm + 3 * D + 47 ≤ B_body)
    (hqf : (ntm.runChoices c is).state = MachineState.running qf) :
    ∃ M tout, M ≤ B_body * (is.length + 1) ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ Symbol.one :: List.replicate k Symbol.blank)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  have hrun := runChoices_running_prefix ntm c is qf hqf
  obtain ⟨M1, qf', h1, hstate1, hM1le, _⟩ := driverLoop_runMany_bounded D ntm is c q Kc Sz Kcm B_body
    (Symbol.one :: List.replicate k Symbol.blank) hq hrun hiD hpadL hpadR hSize hKc hBdef
  obtain ⟨M2, tout, hM2le, h2, _⟩ := driverLoop_exhaust_loopBounded D ntm qf'
    (ntm.runChoices c is).tape (Kc + sumPlus is) k hn2 hD
  refine ⟨M1 + M2, tout, ?_, by rw [steps_add, h1]; exact h2⟩
  -- M1 ≤ B_body·|is|; M2 ≤ exhaust bound ≤ B_body; so M1+M2 ≤ B_body·(|is|+1).
  have htot := runChoices_total_length_le ntm is c
  have hqf'lt : qf'.val < n := qf'.isLt
  have hM2 : M2 ≤ 2 * (2 * (ntm.runChoices c is).tape.left.length)
      + 2 * (2 * (ntm.runChoices c is).tape.right.length) + (Kc + sumPlus is) + n + qf'.val + 19 := hM2le
  have hsz : (ntm.runChoices c is).tape.left.length + (ntm.runChoices c is).tape.right.length ≤ Sz := by
    omega
  have hM2B : M2 ≤ B_body := by omega
  calc M1 + M2 ≤ B_body * is.length + B_body := by omega
    _ = B_body * (is.length + 1) := by rw [Nat.mul_succ]

-- ============================================================================
-- B_loop — the ACCEPT step halting bound (cfgTapeOf form, all moves).
-- ============================================================================

/-- **`driverLoop_accept_loopBounded`** — step-bounded mirror of `driverLoop_accept`: from
    `cfgTapeOf q t Kc (1^i 0 :: more)` whose `i`-th choice resolves to `halted accept`, the loop
    HALT-ACCEPTS within `4|t.left| + 4|t.right| + 4n + 2Kc + 3i + 48 + 2q` steps. Cases on the
    move; each uses the accept body step (`driverLoopBody_accept_step_*_runBounded`) + the
    bounded closer (`driverLoop_accept_from_body_bounded`). -/
theorem driverLoop_accept_loopBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (t : Tape) (i : Nat)
    (more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n)
    (hiD : i < D)
    (hns : (((ntm.choices q t.head).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.accept)
    (hEL : (((ntm.choices q t.head).drop i).headD rejectTr).move = Direction.left →
      t.left ≠ []) :
    ∃ M tout, M ≤ 4 * t.left.length + 4 * t.right.length + 4 * n + 2 * Kc + 3 * i + 48 + 2 * q.val ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q t Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
  have hn : 0 < n := by omega
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc
        (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: (t.left.reverse.flatMap code))
          ++ Symbol.mark :: (code t.head ++ (t.right.flatMap code) ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc
        (List.replicate i Symbol.one ++ Symbol.zero :: more) ≠ [] by rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTapeOf q t Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTapeOf cfgTape headAt; rw [hcs]; rfl
  rw [hin]
  cases hmove : (((ntm.choices q t.head).drop i).headD rejectTr).move with
  | stay =>
      have hbody := driverLoopBody_accept_step_stay_runBounded D ntm q t.head i
        (t.left.reverse.flatMap code) (t.right.flatMap code) more Kc c cs hn2 hiD
        (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
        (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
        (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
        (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
        hns hmove (hcs.symm.trans hsplit)
      obtain ⟨M, tout, hMle, hcfg⟩ := driverLoop_accept_from_body_bounded D ntm c cs _ _ hn hc hbody
      refine ⟨M, tout, ?_, hcfg⟩
      simp only [flatMap_code_length, List.length_reverse] at hMle
      omega
  | right =>
      have hbody := driverLoopBody_accept_step_right_runBounded D ntm q t.head i
        (t.left.reverse.flatMap code) (t.right.flatMap code) more Kc c cs hn2 hiD
        (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
        (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
        (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
        (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
        hns hmove (hcs.symm.trans hsplit)
      obtain ⟨M, tout, hMle, hcfg⟩ := driverLoop_accept_from_body_bounded D ntm c cs _ _ hn hc hbody
      refine ⟨M, tout, ?_, hcfg⟩
      simp only [flatMap_code_length, List.length_reverse] at hMle
      omega
  | left =>
      obtain ⟨lh, lt, hl⟩ := List.exists_cons_of_ne_nil (hEL hmove)
      have hdecomp : (t.left.reverse.flatMap code).reverse
          = (code2 lh).2 :: (code2 lh).1 :: (lt.reverse.flatMap code).reverse := by
        rw [hl]
        simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.reverse_append, code_eq_code2 lh, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append]
      have hbody := driverLoopBody_accept_step_left_runBounded D ntm q t.head i
        (t.left.reverse.flatMap code) (t.right.flatMap code) more Kc
        (code2 lh).2 (code2 lh).1 (lt.reverse.flatMap code).reverse c cs hn2 hiD
        (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
        (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
        (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
        (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
        hns hmove hdecomp (hcs.symm.trans hsplit)
      obtain ⟨M, tout, hMle, hcfg⟩ := driverLoop_accept_from_body_bounded D ntm c cs _ _ hn hc hbody
      refine ⟨M, tout, ?_, hcfg⟩
      simp only [flatMap_code_length, List.length_reverse] at hMle
      omega

/-- **`driverLoop_accepts_bounded`** — step-bounded mirror of `driverLoop_accepts`: a running
    prefix `is` then a final accepting `lastIdx` drives the loop to HALT-ACCEPT within
    `B_body·(|is|+1)` steps (uniform `B_body` via `Sz`/`Kcm`/`hBdef`). -/
theorem driverLoop_accepts_bounded (D : Nat) (ntm : EffNTM n) (is : List Nat) (lastIdx : Nat)
    (c : Config n) (q qf : Fin n) (Kc Sz Kcm B_body : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hq : c.state = MachineState.running q)
    (hrun : ∀ k, k ≤ is.length →
      ∃ qk, (ntm.runChoices c (is.take k)).state = MachineState.running qk)
    (hqf : (ntm.runChoices c is).state = MachineState.running qf)
    (hiD : ∀ i ∈ is, i < D) (hlast : lastIdx < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hSize : c.tape.left.length + c.tape.right.length + is.length ≤ Sz)
    (hKc : Kc + sumPlus is ≤ Kcm)
    (hBdef : 4 * Sz + 6 * n + 2 * Kcm + 3 * D + 47 ≤ B_body)
    (haccept : (ntm.runChoices c (is ++ [lastIdx])).state = MachineState.halted HaltState.accept)
    (hEL : (((ntm.choices qf (ntm.runChoices c is).tape.head).drop lastIdx).headD rejectTr).move
        = Direction.left → (ntm.runChoices c is).tape.left ≠ []) :
    ∃ M tout, M ≤ B_body * (is.length + 1) ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym (is ++ [lastIdx]) ++ more)⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
  obtain ⟨M1, qf', h1, hstate1, hM1le, _⟩ := driverLoop_runMany_bounded D ntm is c q Kc Sz Kcm B_body
    (encSym [lastIdx] ++ more) hq hrun hiD hpadL hpadR hSize hKc hBdef
  have hqfeq : qf' = qf := MachineState.running.inj (hstate1.symm.trans hqf)
  subst hqfeq
  have hcs : (ntm.choiceStep (ntm.runChoices c is) lastIdx).state
      = MachineState.halted HaltState.accept := by
    have h := haccept; rw [EffNTM.runChoices_append] at h; exact h
  have haccept' := choiceStep_accept_imp ntm (ntm.runChoices c is) lastIdx qf' hstate1 hcs
  obtain ⟨M2, tout, hM2le, h2⟩ := driverLoop_accept_loopBounded D ntm qf'
    (ntm.runChoices c is).tape lastIdx more (Kc + sumPlus is) hn2 hlast haccept' hEL
  refine ⟨M1 + M2, tout, ?_, ?_⟩
  · have htot := runChoices_total_length_le ntm is c
    have hsz : (ntm.runChoices c is).tape.left.length + (ntm.runChoices c is).tape.right.length ≤ Sz := by
      omega
    have hqf'lt : qf'.val < n := qf'.isLt
    have hM2B : M2 ≤ B_body := by omega
    rw [Nat.mul_succ]; omega
  · rw [show encSym (is ++ [lastIdx]) ++ more = encSym is ++ (encSym [lastIdx] ++ more) from by
      rw [encSym_append, List.append_assoc]]
    rw [steps_add, h1, show encSym [lastIdx] ++ more
        = List.replicate lastIdx Symbol.one ++ Symbol.zero :: more from by
      rw [encSym_singleton]; simp]
    exact h2

-- ============================================================================
-- B_loop — the REJECT step halting bound (cfgTapeOf form) + the full reject run.
-- ============================================================================

/-- **`driverLoop_reject_loopBounded`** — step-bounded mirror of `driverLoop_reject`: from
    `cfgTapeOf q t Kc (1^i 0 :: more)` whose `i`-th choice resolves to `halted reject`, the loop
    HALT-REJECTS within `4|t.left| + 4|t.right| + 4n + 2Kc + 3i + 46` steps (move-independent). -/
theorem driverLoop_reject_loopBounded (D : Nat) (ntm : EffNTM n) (q : Fin n) (t : Tape) (i : Nat)
    (more : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n) (hiD : i < D)
    (hns : (((ntm.choices q t.head).drop i).headD rejectTr).nextState
      = MachineState.halted HaltState.reject) :
    ∃ M tout, M ≤ 4 * t.left.length + 4 * t.right.length + 4 * n + 2 * Kc + 3 * i + 46 ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q t Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  have hn : 0 < n := by omega
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc
        (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: (t.left.reverse.flatMap code))
          ++ Symbol.mark :: (code t.head ++ (t.right.flatMap code) ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate i Symbol.one ++ Symbol.zero :: more))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc
        (List.replicate i Symbol.one ++ Symbol.zero :: more) ≠ [] by rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTapeOf q t Kc (List.replicate i Symbol.one ++ Symbol.zero :: more)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTapeOf cfgTape headAt; rw [hcs]; rfl
  obtain ⟨tout, hbody⟩ := driverLoopBody_reject_step_runBounded D ntm q t.head i
    (t.left.reverse.flatMap code) (t.right.flatMap code) more Kc c cs hiD
    (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
    (fun s hs h => flatMap_code_ne_mark _ (h ▸ hs))
    hns (hcs.symm.trans hsplit)
  obtain ⟨S, hSle, hScfg, _⟩ := driverLoopBody_reject_loopBounded D ntm hn
    ⟨[Symbol.blank], c, cs⟩ tout _ hc hbody
  refine ⟨S, tout, ?_, by rw [hin]; exact hScfg⟩
  simp only [flatMap_code_length, List.length_reverse] at hSle
  omega

/-- **`driverLoop_rejects_bounded`** — step-bounded mirror of `driverLoop_rejects`: a running
    prefix `is` then a final rejecting `lastIdx` drives the loop to HALT-REJECT within
    `B_body·(|is|+1)` steps. -/
theorem driverLoop_rejects_bounded (D : Nat) (ntm : EffNTM n) (is : List Nat) (lastIdx : Nat)
    (c : Config n) (q qf : Fin n) (Kc Sz Kcm B_body : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hq : c.state = MachineState.running q)
    (hrun : ∀ k, k ≤ is.length →
      ∃ qk, (ntm.runChoices c (is.take k)).state = MachineState.running qk)
    (hqf : (ntm.runChoices c is).state = MachineState.running qf)
    (hiD : ∀ i ∈ is, i < D) (hlast : lastIdx < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hSize : c.tape.left.length + c.tape.right.length + is.length ≤ Sz)
    (hKc : Kc + sumPlus is ≤ Kcm)
    (hBdef : 4 * Sz + 6 * n + 2 * Kcm + 3 * D + 47 ≤ B_body)
    (hreject : (ntm.runChoices c (is ++ [lastIdx])).state = MachineState.halted HaltState.reject) :
    ∃ M tout, M ≤ B_body * (is.length + 1) ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym (is ++ [lastIdx]) ++ more)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  obtain ⟨M1, qf', h1, hstate1, hM1le, _⟩ := driverLoop_runMany_bounded D ntm is c q Kc Sz Kcm B_body
    (encSym [lastIdx] ++ more) hq hrun hiD hpadL hpadR hSize hKc hBdef
  have hqfeq : qf' = qf := MachineState.running.inj (hstate1.symm.trans hqf)
  subst hqfeq
  have hcs : (ntm.choiceStep (ntm.runChoices c is) lastIdx).state
      = MachineState.halted HaltState.reject := by
    have h := hreject; rw [EffNTM.runChoices_append] at h; exact h
  have hreject' := choiceStep_reject_imp ntm (ntm.runChoices c is) lastIdx qf' hstate1 hcs
  obtain ⟨M2, tout, hM2le, h2⟩ := driverLoop_reject_loopBounded D ntm qf'
    (ntm.runChoices c is).tape lastIdx more (Kc + sumPlus is) hn2 hlast hreject'
  refine ⟨M1 + M2, tout, ?_, ?_⟩
  · have htot := runChoices_total_length_le ntm is c
    have hsz : (ntm.runChoices c is).tape.left.length + (ntm.runChoices c is).tape.right.length ≤ Sz := by
      omega
    have hM2B : M2 ≤ B_body := by omega
    rw [Nat.mul_succ]; omega
  · rw [show encSym (is ++ [lastIdx]) ++ more = encSym is ++ (encSym [lastIdx] ++ more) from by
      rw [encSym_append, List.append_assoc]]
    rw [steps_add, h1, show encSym [lastIdx] ++ more
        = List.replicate lastIdx Symbol.one ++ Symbol.zero :: more from by
      rw [encSym_singleton]; simp]
    exact h2

/-- `sumPlus` is additive over append. -/
theorem sumPlus_append (xs ys : List Nat) : sumPlus (xs ++ ys) = sumPlus xs + sumPlus ys := by
  induction xs with
  | nil => simp [sumPlus]
  | cons i xs ih => rw [List.cons_append, sumPlus_cons, sumPlus_cons, ih]; omega

/-- **`driverLoop_rejects_of_run_bounded`** — step-bounded mirror of `driverLoop_rejects_of_run`:
    if replaying `is` ends `halted reject`, the loop HALT-REJECTS within `B_body·(|is|+1)` steps.
    Splits `is` at the first reject (`runChoices_first_reject`) and applies `driverLoop_rejects_bounded`
    on the prefix. -/
theorem driverLoop_rejects_of_run_bounded (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc Sz Kcm B_body : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hSize : c.tape.left.length + c.tape.right.length + is.length ≤ Sz)
    (hKc : Kc + sumPlus is ≤ Kcm)
    (hBdef : 4 * Sz + 6 * n + 2 * Kcm + 3 * D + 47 ≤ B_body)
    (hrej : (ntm.runChoices c is).state = MachineState.halted HaltState.reject) :
    ∃ M tout, M ≤ B_body * (is.length + 1) ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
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
  have hsumle : sumPlus pre ≤ sumPlus is := by
    rw [his_eq, sumPlus_append]; omega
  obtain ⟨M, tout, hMle, h⟩ := driverLoop_rejects_bounded D ntm pre lastIdx c q qf Kc Sz Kcm B_body
    (encSym suf ++ more) hn2 hq hrun hqf hpreD hlastD hpadL' hpadR' (by omega) (by omega) hBdef hlast
  refine ⟨M, tout, ?_, ?_⟩
  · have : B_body * (pre.length + 1) ≤ B_body * (is.length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [show encSym is ++ more = encSym (pre ++ [lastIdx]) ++ (encSym suf ++ more) from by
      rw [his_eq]
      simp only [encSym, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]]
    exact h

/-- **`driverLoop_accepts_of_run_bounded`** — step-bounded mirror of `driverLoop_accepts_of_run`:
    if replaying `is` ends `halted accept`, the loop HALT-ACCEPTS within `B_body·(|is|+1)` steps.
    Splits at the first accept (`runChoices_first_accept`); the left-edge `hEL` is discharged via
    `runChoices_left_length_ge` (the prefix is shorter than `is`, padded `≥ |is|`). -/
theorem driverLoop_accepts_of_run_bounded (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc Sz Kcm B_body : Nat) (more : List Symbol) (hn2 : 2 ≤ n)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hSize : c.tape.left.length + c.tape.right.length + is.length ≤ Sz)
    (hKc : Kc + sumPlus is ≤ Kcm)
    (hBdef : 4 * Sz + 6 * n + 2 * Kcm + 3 * D + 47 ≤ B_body)
    (hacc : (ntm.runChoices c is).state = MachineState.halted HaltState.accept) :
    ∃ M tout, M ≤ B_body * (is.length + 1) ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ more)⟩ M
      = ⟨MachineState.halted HaltState.accept, tout⟩ := by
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
  have hsumle : sumPlus pre ≤ sumPlus is := by
    rw [his_eq, sumPlus_append]; omega
  have hEL : (((ntm.choices qf (ntm.runChoices c pre).tape.head).drop lastIdx).headD rejectTr).move
      = Direction.left → (ntm.runChoices c pre).tape.left ≠ [] := by
    intro _ hnil
    have hge := runChoices_left_length_ge ntm pre c
    rw [hnil, List.length_nil] at hge
    omega
  obtain ⟨M, tout, hMle, h⟩ := driverLoop_accepts_bounded D ntm pre lastIdx c q qf Kc Sz Kcm B_body
    (encSym suf ++ more) hn2 hq hrun hqf hpreD hlastD hpadL' hpadR' (by omega) (by omega) hBdef hlast hEL
  refine ⟨M, tout, ?_, ?_⟩
  · have : B_body * (pre.length + 1) ≤ B_body * (is.length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [show encSym is ++ more = encSym (pre ++ [lastIdx]) ++ (encSym suf ++ more) from by
      rw [his_eq]
      simp only [encSym, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]]
    exact h

/-- **`driverLoop_haltsIn`** — the UNIFIED driver-loop HALTING bound. From `cfgTapeOf q c.tape Kc
    (encSym is ++ one :: replicate k blank)` (the choices `is`, the cert-end sentinel `one`, and
    `k` trailing blanks), the loop HALTS (accept OR reject) within `B_body·(|is|+1) + 1` steps,
    regardless of the run outcome. Cases on `(runChoices c is).state`: running → exhaust, accept →
    accepts, reject → rejects. This is `B_loop` (the driver loop's poly halting bound; `|is|`
    bounded by the cert region length; the trailing blanks match the runtime-pad layout). -/
theorem driverLoop_haltsIn (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc Sz Kcm B_body k : Nat) (hn2 : 2 ≤ n) (hD : 0 < D)
    (hq : c.state = MachineState.running q)
    (hiD : ∀ i ∈ is, i < D)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hSize : c.tape.left.length + c.tape.right.length + is.length ≤ Sz)
    (hKc : Kc + sumPlus is ≤ Kcm)
    (hBdef : 4 * Sz + 6 * n + 2 * Kcm + 3 * D + 47 ≤ B_body) :
    ∃ M hres tout, M ≤ B_body * (is.length + 1) + 1 ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ Symbol.one :: List.replicate k Symbol.blank)⟩ M
      = ⟨MachineState.halted hres, tout⟩ := by
  rcases hst : (ntm.runChoices c is).state with qf | hh
  · obtain ⟨M, tout, hMle, hcfg⟩ := driverLoop_exhausts_of_run_bounded D ntm is c q qf Kc Sz Kcm B_body k
      hn2 hD hq hiD hpadL hpadR hSize hKc hBdef hst
    exact ⟨M, HaltState.reject, tout, by omega, hcfg⟩
  · cases hh with
    | accept =>
        obtain ⟨M, tout, hMle, hcfg⟩ := driverLoop_accepts_of_run_bounded D ntm is c q Kc Sz Kcm B_body
          (Symbol.one :: List.replicate k Symbol.blank) hn2 hq hiD hpadL hpadR hSize hKc hBdef hst
        exact ⟨M, HaltState.accept, tout, by omega, hcfg⟩
    | reject =>
        obtain ⟨M, tout, hMle, hcfg⟩ := driverLoop_rejects_of_run_bounded D ntm is c q Kc Sz Kcm B_body
          (Symbol.one :: List.replicate k Symbol.blank) hn2 hq hiD hpadL hpadR hSize hKc hBdef hst
        exact ⟨M, HaltState.reject, tout, by omega, hcfg⟩

-- ============================================================================
-- B_loop — connecting the loop input to `encSym is` (the verifier's cert region).
-- ============================================================================

/-- **`certPad2_eq_encSym`** — the verifier's effective cert region `cert.map ++ [0,0]` (the
    `certPad2` output) is exactly `encSym is` for `is = decodeChoiceSeq cert ++ [t, 0]` (the
    decoded choices, then one block absorbing the `1^t` trailing ones, then a final `[0]`). So the
    driver loop's cert region `(cert.map ++ [0,0]) ++ one :: blanks` is `encSym is ++ one :: blanks`
    — the shape `driverLoop_haltsIn` consumes. `|is| = |decodeChoiceSeq cert| + 2`. -/
theorem certPad2_eq_encSym (cert : BitString) :
    ∃ is, cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero] = encSym is
        ∧ is.length = (decodeChoiceSeq cert).length + 2 := by
  obtain ⟨t, ht⟩ := decode_trailing cert
  refine ⟨decodeChoiceSeq cert ++ [t, 0], ?_, ?_⟩
  · rw [ht, encSym_append, List.append_assoc]
    congr 1
    show List.replicate t Symbol.one ++ [Symbol.zero, Symbol.zero]
        = encSym [t, 0]
    rw [encSym_cons, encSym_singleton]
    simp
  · rw [List.length_append]; rfl

/-- `|encSym is| = sumPlus is` (each block `1^i 0` contributes `i + 1`). -/
theorem encSym_length (is : List Nat) : (encSym is).length = sumPlus is := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
      rw [encSym_cons, List.length_append, List.length_replicate, List.length_cons, ih, sumPlus_cons]
      omega

-- ============================================================================
-- B_loop — the BOTTOM reject (index ≥ D), step-bounded. Covers adversarial certs
-- whose decoded indices exceed the fanout bound `D`.
-- ============================================================================

/-- `resolveApplyFQ (D'+1)` reading a `≥ D` choice block `1^(D'+1) ++ X` halt-REJECTS within
    `2D' + 3` steps (bounded mirror of `resolveApplyFQ_bottom_reject`). -/
theorem resolveApplyFQ_bottom_reject_runBounded (D' : Nat) (cl : List (Transition n))
    (X L : List Symbol) :
    ∃ tout, RunRejectBounded (resolveApplyFQ (D' + 1) cl)
      ⟨L, Symbol.one, List.replicate D' Symbol.one ++ X⟩ tout (2 * D' + 3) := by
  induction D' generalizing cl X L with
  | zero =>
      refine ⟨⟨Symbol.blank :: L, X.headD Symbol.blank, X.tail⟩, ?_⟩
      have hw : RunBounded (writeAndHalt Symbol.blank Direction.right)
          ⟨L, Symbol.one, List.replicate 0 Symbol.one ++ X⟩
          ⟨Symbol.blank :: L, X.headD Symbol.blank, X.tail⟩ 1 := by
        refine runBounded_of_step _ _ _ 1 ?_ (Nat.le_refl 1)
        have h := step_writeAndHalt Symbol.blank Direction.right
          ⟨L, Symbol.one, List.replicate 0 Symbol.one ++ X⟩
        rw [show applyMove ((⟨L, Symbol.one, List.replicate 0 Symbol.one ++ X⟩ : Tape).write
              Symbol.blank) Direction.right
            = (⟨Symbol.blank :: L, X.headD Symbol.blank, X.tail⟩ : Tape) from by
          cases X <;> simp [Tape.write, applyMove, Tape.moveRight]] at h
        exact h
      have hrej : RunRejectBounded (resolveApplyFQ 0 cl.tail)
          ⟨Symbol.blank :: L, X.headD Symbol.blank, X.tail⟩
          ⟨Symbol.blank :: L, X.headD Symbol.blank, X.tail⟩ 1 := rejectTMn_rejectBounded _
      show RunRejectBounded (dispatch_by_bit (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
          (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ 0 cl.tail)))
          ⟨L, Symbol.one, List.replicate 0 Symbol.one ++ X⟩
          ⟨Symbol.blank :: L, X.headD Symbol.blank, X.tail⟩ (2 * 0 + 3)
      exact runRejectBounded_mono (by omega) (dispatch_one_runRBounded _ _ _ _ _ rfl
        (seqAR_rejectBounded hw hrej))
  | succ d ih =>
      obtain ⟨tout, ht⟩ := ih cl.tail X (Symbol.blank :: L)
      refine ⟨tout, ?_⟩
      have hw : RunBounded (writeAndHalt Symbol.blank Direction.right)
          ⟨L, Symbol.one, List.replicate (d + 1) Symbol.one ++ X⟩
          ⟨Symbol.blank :: L, Symbol.one, List.replicate d Symbol.one ++ X⟩ 1 := by
        refine runBounded_of_step _ _ _ 1 ?_ (Nat.le_refl 1)
        have h := step_writeAndHalt Symbol.blank Direction.right
          ⟨L, Symbol.one, List.replicate (d + 1) Symbol.one ++ X⟩
        rw [show applyMove ((⟨L, Symbol.one, List.replicate (d + 1) Symbol.one ++ X⟩ : Tape).write
              Symbol.blank) Direction.right
            = (⟨Symbol.blank :: L, Symbol.one, List.replicate d Symbol.one ++ X⟩ : Tape) from by
          rw [List.replicate_succ]; simp [Tape.write, applyMove, Tape.moveRight]] at h
        exact h
      show RunRejectBounded (dispatch_by_bit (contApplyLeafOf (cl.headD rejectTr) (cl.headD rejectTr).nextState)
          (seq (writeAndHalt Symbol.blank Direction.right) (resolveApplyFQ (d + 1) cl.tail)))
          ⟨L, Symbol.one, List.replicate (d + 1) Symbol.one ++ X⟩ tout (2 * (d + 1) + 3)
      exact runRejectBounded_mono (by omega) (dispatch_one_runRBounded _ _ _ _ _ rfl
        (seqAR_rejectBounded hw ht))

/-- **`simStepCLQ` bottom reject, bounded** (`|rightCodes| + Kc + 2D' + 10`). -/
theorem simStepCLQ_bottom_reject_runBounded (D' : Nat) (cl : List (Transition n)) (σ : Symbol)
    (rightCodes markLeft X : List Symbol) (Kc : Nat)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank) :
    ∃ tout, RunRejectBounded (simStepCLQ (D' + 1) cl)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate (D' + 1) Symbol.one ++ X)⟩ tout
      (rightCodes.length + Kc + 2 * D' + 10) := by
  have ha : (code2 σ).1 ≠ Symbol.blank := by cases σ <;> decide
  have hb : (code2 σ).2 ≠ Symbol.blank := by cases σ <;> decide
  have hcode : code σ ++ rightCodes = (code2 σ).1 :: (code2 σ).2 :: rightCodes := by
    rw [code_eq_code2]; rfl
  have hrev : (code σ).reverse = [(code2 σ).2, (code2 σ).1] := by cases σ <;> rfl
  have hmtc := markToChoicesSkip_runBounded (code2 σ).1 (code2 σ).2 rightCodes markLeft Kc
    Symbol.one (List.replicate D' Symbol.one ++ X) ha hb hrcb (by decide)
  obtain ⟨tout, hbot⟩ := resolveApplyFQ_bottom_reject_runBounded D' cl X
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
  exact runRejectBounded_mono (by omega) (seqAR_rejectBounded hmtc hbot)

/-- **`simStepQ` bottom reject, bounded.** -/
theorem simStepQ_bottom_reject_runBounded (D' : Nat) (ntm : EffNTM n) (q : Fin n) (σ : Symbol)
    (rightCodes markLeft X : List Symbol) (Kc : Nat)
    (hrcb : ∀ s ∈ rightCodes, s ≠ Symbol.blank) :
    ∃ tout, RunRejectBounded (simStepQ (D' + 1) ntm q)
      ⟨markLeft, Symbol.mark, code σ ++ rightCodes
          ++ List.replicate (Kc + 2) Symbol.blank
          ++ (List.replicate (D' + 1) Symbol.one ++ X)⟩ tout
      (rightCodes.length + Kc + 2 * D' + 16) := by
  obtain ⟨tout, hsc⟩ := simStepCLQ_bottom_reject_runBounded D' (ntm.choices q σ) σ rightCodes markLeft X Kc hrcb
  exact ⟨tout, simStepQ_reject_run_runBounded (D' + 1) ntm q σ rightCodes markLeft
    (List.replicate (D' + 1) Symbol.one ++ X) Kc _ _ hsc⟩

/-- **The bottom reject step (cfgTapeOf form), bounded.** From `cfgTapeOf q t Kc (1^(D'+1) ++ X)`
    the loop HALT-REJECTS within `4|t.left| + 4|t.right| + Kc + 2D' + n + q + 25` steps. -/
theorem driverLoop_reject_bottom_loopBounded (D' : Nat) (ntm : EffNTM n) (q : Fin n) (t : Tape)
    (X : List Symbol) (Kc : Nat) (hn2 : 2 ≤ n) :
    ∃ M tout, M ≤ 4 * t.left.length + 4 * t.right.length + Kc + 2 * D' + n + q.val + 25 ∧
      steps (loop_with_exit (driverLoopBody (D' + 1) ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody (D' + 1) ntm).start,
          cfgTapeOf q t Kc (List.replicate (D' + 1) Symbol.one ++ X)⟩ M
      = ⟨MachineState.halted HaltState.reject, tout⟩ := by
  have hn : 0 < n := by omega
  have hqlt : q.val < n := q.isLt
  have hsplit : cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc
        (List.replicate (D' + 1) Symbol.one ++ X)
      = List.replicate q.val Symbol.one ++ Symbol.zero ::
        ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: (t.left.reverse.flatMap code))
          ++ Symbol.mark :: (code t.head ++ (t.right.flatMap code) ++ List.replicate (Kc + 2) Symbol.blank ++
            (List.replicate (D' + 1) Symbol.one ++ X))) := by
    unfold cfgList
    rw [show n - q.val = (n - q.val - 1) + 1 from by omega, List.replicate_succ]
    simp [List.append_assoc]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil
    (show cfgList q (t.left.reverse.flatMap code) t.head (t.right.flatMap code) Kc
        (List.replicate (D' + 1) Symbol.one ++ X) ≠ [] by rw [hsplit]; cases q.val <;> simp)
  have hc : c ≠ Symbol.mark := by
    rw [hsplit] at hcs
    cases hq0 : q.val with
    | zero => rw [hq0] at hcs; simp only [List.replicate_zero, List.nil_append] at hcs
              injection hcs with h _; rw [← h]; decide
    | succ k => rw [hq0] at hcs; rw [List.replicate_succ, List.cons_append] at hcs
                injection hcs with h _; rw [← h]; decide
  have hin : cfgTapeOf q t Kc (List.replicate (D' + 1) Symbol.one ++ X)
      = ⟨[Symbol.blank], c, cs⟩ := by unfold cfgTapeOf cfgTape headAt; rw [hcs]; rfl
  have hpre : ∀ s ∈ List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: (t.left.reverse.flatMap code),
      s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rcases List.mem_cons.1 h with rfl | h2
      · decide
      · exact fun heq => flatMap_code_ne_mark _ (heq ▸ h2)
  obtain ⟨tout0, hsimstep⟩ := simStepQ_bottom_reject_runBounded D' ntm q t.head (t.right.flatMap code)
    ((List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: (t.left.reverse.flatMap code)).reverse
      ++ Symbol.zero :: (List.replicate q.val Symbol.one ++ [Symbol.blank])) X Kc
    (fun s hs h => flatMap_code_ne_blank _ (h ▸ hs))
  have hqleafq := qLeafQ_reject_runBounded (D' + 1) ntm q (List.replicate q.val Symbol.one ++ [Symbol.blank])
    (List.replicate (n - q.val - 1) Symbol.zero ++ Symbol.blank :: (t.left.reverse.flatMap code))
    (code t.head ++ (t.right.flatMap code) ++ List.replicate (Kc + 2) Symbol.blank ++
      (List.replicate (D' + 1) Symbol.one ++ X)) _ _ hpre hsimstep
  have hleaf := qLeafLoop_reject_runBounded (D' + 1) ntm q _ _ _ hqleafq
  have hbody := driverLoopBody_reject_runBounded (D' + 1) ntm q [Symbol.blank] _ c cs _ _
    (hcs.symm.trans hsplit) hleaf
  obtain ⟨S, hSle, hScfg, _⟩ := driverLoopBody_reject_loopBounded (D' + 1) ntm hn
    ⟨[Symbol.blank], c, cs⟩ _ _ hc hbody
  refine ⟨S, _, ?_, by rw [hin]; exact hScfg⟩
  have hb := hSle
  simp only [flatMap_code_length, List.length_append, List.length_reverse, List.length_replicate,
    List.length_cons] at hb
  omega

/-- **`driverLoop_haltsIn_gen`** — the driver-loop HALTING bound with NO global index bound
    (`hiD`), only `hDf : ntm.fanout ≤ D`. From `cfgTapeOf q c.tape Kc (encSym is ++ one ::
    replicate k blank)` the loop HALTS within `B_body·(|is|+1) + 1` steps for ANY `is` (indices
    unbounded — adversarial certs handled by the bottom reject). The running prefix's indices are
    `< fanout ≤ D` via `runChoices_indices_lt_fanout`; a rejecting `lastIdx ≥ D` uses
    `driverLoop_reject_bottom_loopBounded`. THE form the verifier's loop input needs. -/
theorem driverLoop_haltsIn_gen (D : Nat) (ntm : EffNTM n) (is : List Nat) (c : Config n)
    (q : Fin n) (Kc Sz Kcm B_body k : Nat) (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D)
    (hq : c.state = MachineState.running q)
    (hpadL : is.length ≤ c.tape.left.length) (hpadR : is.length ≤ c.tape.right.length)
    (hSize : c.tape.left.length + c.tape.right.length + is.length ≤ Sz)
    (hKc : Kc + sumPlus is ≤ Kcm)
    (hBdef : 4 * Sz + 6 * n + 2 * Kcm + 3 * D + 47 ≤ B_body) :
    ∃ M hres tout, M ≤ B_body * (is.length + 1) + 1 ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf q c.tape Kc (encSym is ++ Symbol.one :: List.replicate k Symbol.blank)⟩ M
      = ⟨MachineState.halted hres, tout⟩ := by
  have hcertX : ∀ (pre : List Nat) (lastIdx : Nat) (suf : List Nat), is = pre ++ lastIdx :: suf →
      encSym is ++ Symbol.one :: List.replicate k Symbol.blank
        = encSym pre ++ (List.replicate lastIdx Symbol.one
            ++ Symbol.zero :: (encSym suf ++ Symbol.one :: List.replicate k Symbol.blank)) := by
    intro pre lastIdx suf hpre
    rw [hpre, encSym_append, encSym_cons]; simp [List.append_assoc]
  have hcertY : ∀ (pre : List Nat) (lastIdx : Nat) (suf : List Nat), is = pre ++ lastIdx :: suf →
      encSym is ++ Symbol.one :: List.replicate k Symbol.blank
        = encSym (pre ++ [lastIdx]) ++ (encSym suf ++ Symbol.one :: List.replicate k Symbol.blank) := by
    intro pre lastIdx suf hpre
    rw [show is = (pre ++ [lastIdx]) ++ suf from by rw [hpre]; simp, encSym_append, List.append_assoc]
  rcases hst : (ntm.runChoices c is).state with qf | hh
  · -- running: cert exhausts
    have hrun_all := runChoices_running_prefix ntm c is qf hst
    have hiD : ∀ i ∈ is, i < D :=
      fun i hi => Nat.lt_of_lt_of_le (runChoices_indices_lt_fanout ntm c q is hq hrun_all i hi) hDf
    obtain ⟨M, tout, hMle, hcfg⟩ := driverLoop_exhausts_of_run_bounded D ntm is c q qf Kc Sz Kcm B_body k
      hn2 hD hq hiD hpadL hpadR hSize hKc hBdef hst
    exact ⟨M, HaltState.reject, tout, by omega, hcfg⟩
  · cases hh with
    | accept =>
        obtain ⟨pre, lastIdx, suf, qf, his_eq, hqf, hlast⟩ :=
          runChoices_first_accept ntm c q is hq hst
        have hrun := runChoices_running_prefix ntm c pre qf hqf
        have hpreD : ∀ i ∈ pre, i < D :=
          fun i hi => Nat.lt_of_lt_of_le (runChoices_indices_lt_fanout ntm c q pre hq hrun i hi) hDf
        have hlastD : lastIdx < D := by
          have hcs : (ntm.choiceStep (ntm.runChoices c pre) lastIdx).state
              = MachineState.halted HaltState.accept := by
            have h := hlast; rw [EffNTM.runChoices_append] at h; exact h
          have hlf : lastIdx < ntm.fanout := by
            cases hidx : (ntm.choices qf (ntm.runChoices c pre).tape.read)[lastIdx]? with
            | none => exfalso; rw [EffNTM.choiceStep_running_none ntm _ lastIdx hqf hidx] at hcs; simp at hcs
            | some tr =>
                have hlt : lastIdx < (ntm.choices qf (ntm.runChoices c pre).tape.read).length := by
                  rw [List.getElem?_eq_some_iff] at hidx; exact hidx.1
                exact Nat.lt_of_lt_of_le hlt (EffNTM.choices_length_le ntm qf _)
          exact Nat.lt_of_lt_of_le hlf hDf
        have hprelt : pre.length < is.length := by
          rw [his_eq, List.length_append, List.length_cons]; omega
        have hpadL' : pre.length ≤ c.tape.left.length := by omega
        have hpadR' : pre.length ≤ c.tape.right.length := by omega
        have hsumle : sumPlus pre ≤ sumPlus is := by rw [his_eq, sumPlus_append]; omega
        have hEL : (((ntm.choices qf (ntm.runChoices c pre).tape.head).drop lastIdx).headD rejectTr).move
            = Direction.left → (ntm.runChoices c pre).tape.left ≠ [] := by
          intro _ hnil
          have hge := runChoices_left_length_ge ntm pre c
          rw [hnil, List.length_nil] at hge; omega
        obtain ⟨M, tout, hMle, h⟩ := driverLoop_accepts_bounded D ntm pre lastIdx c q qf Kc Sz Kcm B_body
          (encSym suf ++ Symbol.one :: List.replicate k Symbol.blank) hn2 hq hrun hqf hpreD hlastD
          hpadL' hpadR' (by omega) (by omega) hBdef hlast hEL
        refine ⟨M, HaltState.accept, tout, ?_, ?_⟩
        · have : B_body * (pre.length + 1) ≤ B_body * (is.length + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        · rw [hcertY pre lastIdx suf his_eq]; exact h
    | reject =>
        obtain ⟨pre, lastIdx, suf, qf, his_eq, hqf, hlast⟩ :=
          runChoices_first_reject ntm c q is hq hst
        have hrun := runChoices_running_prefix ntm c pre qf hqf
        have hpreD : ∀ i ∈ pre, i < D :=
          fun i hi => Nat.lt_of_lt_of_le (runChoices_indices_lt_fanout ntm c q pre hq hrun i hi) hDf
        have hprelen : pre.length ≤ is.length := by
          rw [his_eq, List.length_append, List.length_cons]; omega
        have hpadL' : pre.length ≤ c.tape.left.length := Nat.le_trans hprelen hpadL
        have hpadR' : pre.length ≤ c.tape.right.length := Nat.le_trans hprelen hpadR
        have hsumle : sumPlus pre ≤ sumPlus is := by rw [his_eq, sumPlus_append]; omega
        rcases Nat.lt_or_ge lastIdx D with hlt | hge
        · obtain ⟨M, tout, hMle, h⟩ := driverLoop_rejects_bounded D ntm pre lastIdx c q qf Kc Sz Kcm B_body
            (encSym suf ++ Symbol.one :: List.replicate k Symbol.blank) hn2 hq hrun hqf hpreD hlt
            hpadL' hpadR' (by omega) (by omega) hBdef hlast
          refine ⟨M, HaltState.reject, tout, ?_, ?_⟩
          · have : B_body * (pre.length + 1) ≤ B_body * (is.length + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          · rw [hcertY pre lastIdx suf his_eq]; exact h
        · obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
          obtain ⟨M1, qf', h1, hstate1, hM1le, _⟩ := driverLoop_runMany_bounded (D' + 1) ntm pre c q Kc Sz Kcm B_body
            (List.replicate lastIdx Symbol.one ++ Symbol.zero
              :: (encSym suf ++ Symbol.one :: List.replicate k Symbol.blank))
            hq hrun hpreD hpadL' hpadR' (by omega) (by omega) hBdef
          have hqfeq : qf' = qf := MachineState.running.inj (hstate1.symm.trans hqf)
          subst hqfeq
          have hsum : (D' + 1) + (lastIdx - (D' + 1)) = lastIdx := Nat.add_sub_cancel' hge
          have hX : List.replicate lastIdx Symbol.one ++ Symbol.zero
                :: (encSym suf ++ Symbol.one :: List.replicate k Symbol.blank)
              = List.replicate (D' + 1) Symbol.one
                ++ (List.replicate (lastIdx - (D' + 1)) Symbol.one
                    ++ Symbol.zero :: (encSym suf ++ Symbol.one :: List.replicate k Symbol.blank)) := by
            rw [show List.replicate lastIdx Symbol.one
                  = List.replicate (D' + 1) Symbol.one ++ List.replicate (lastIdx - (D' + 1)) Symbol.one
                  from by rw [List.replicate_append_replicate, hsum], List.append_assoc]
          obtain ⟨M2, tout, hM2le, h2⟩ := driverLoop_reject_bottom_loopBounded D' ntm qf'
            (ntm.runChoices c pre).tape
            (List.replicate (lastIdx - (D' + 1)) Symbol.one
              ++ Symbol.zero :: (encSym suf ++ Symbol.one :: List.replicate k Symbol.blank))
            (Kc + sumPlus pre) hn2
          refine ⟨M1 + M2, HaltState.reject, tout, ?_, ?_⟩
          · have htot := runChoices_total_length_le ntm pre c
            have hsz : (ntm.runChoices c pre).tape.left.length
                + (ntm.runChoices c pre).tape.right.length ≤ Sz := by omega
            have hqf'lt : qf'.val < n := qf'.isLt
            have hM2B : M2 ≤ B_body := by omega
            have hle : B_body * (pre.length + 1) ≤ B_body * (is.length + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_succ] at hle; omega
          · rw [hcertX pre lastIdx suf his_eq, steps_add, h1, hX]
            exact h2

-- ============================================================================
-- B_loop — instantiation at the verifier's actual loop input (the B_pre output).
-- ============================================================================

/-- **`loop_haltsIn_decodeSetup`** — the driver loop HALTS on the verifier's loop-start config
    (the `decodeRuntimePadSetup2_run` output) within a bound POLYNOMIAL in `|cert|`, `|bs|`, `n`, `D`.
    The cert region `(cert.map++[0,0]) ++ one :: blanks = encSym is ++ one :: blanks`
    (`certPad2_eq_encSym`); `driverLoop_haltsIn_gen` applies (`is` arbitrary, indices unbounded).
    `sumPlus is = |encSym is| = |cert|+2` (`encSym_length`), `|is| ≤ |cert|+2`
    (`decodeChoiceSeq_length_le`). This is `B_loop` at the verifier input — ready for `seq_haltsIn`. -/
theorem loop_haltsIn_decodeSetup (ntm : EffNTM n) (D : Nat) (b : Bit) (bs cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D) :
    ∃ N hres tout,
      N ≤ (4 * (3 * (cert.length + 2) + bs.length) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
          * (cert.length + 3) + 1 ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf ntm.start
            (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
            ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
              List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)⟩ N
      = ⟨MachineState.halted hres, tout⟩ := by
  obtain ⟨is, hcert_eq, his_len⟩ := certPad2_eq_encSym cert
  have hel : (encSym is).length = cert.length + 2 := by
    rw [← hcert_eq]; simp [List.length_append, List.length_map]
  have hisl : is.length ≤ cert.length + 2 := by
    rw [his_len]; have := decodeChoiceSeq_length_le cert; omega
  rw [hcert_eq]
  obtain ⟨M, hres, tout, hMle, hcfg⟩ := driverLoop_haltsIn_gen D ntm is
    ⟨MachineState.running ntm.start, padTape (initTape (b :: bs)) (encSym is).length⟩ ntm.start 0
    (3 * (cert.length + 2) + bs.length) (cert.length + 2)
    (4 * (3 * (cert.length + 2) + bs.length) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
    ((encSym is).length + 1) hn2 hD hDf rfl
    (by simp only [padTape_left_length, initTape, List.length_nil]; omega)
    (by simp only [padTape_right_length, initTape, List.length_map]; omega)
    (by simp only [padTape_left_length, padTape_right_length, initTape, List.length_nil,
          List.length_map]; omega)
    (by rw [Nat.zero_add, encSym_length] at *; omega)
    (by omega)
  refine ⟨M, hres, tout, ?_, hcfg⟩
  have : (4 * (3 * (cert.length + 2) + bs.length) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
      * (is.length + 1)
      ≤ (4 * (3 * (cert.length + 2) + bs.length) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
          * (cert.length + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

-- ============================================================================
-- B₂ — verifierRT2 halts on valid input = B_pre + B_loop (via seq_haltsIn).
-- ============================================================================

/-- **`vfPolyBound`** — an explicit single-variable polynomial dominating the `verifierFull`
    halting bound on valid inputs: `B₁ + B_pre + B_loop` with every length (`(b::bs).length`,
    `bs.length`, `cert.length` — all `≤ |input|`) replaced by `m`. The `f` of `polyTime_of_
    haltsBound`; the verifierRT2 bound `B_pre+B_loop ≤ vfPolyBound (|input|)` follows by monotonicity. -/
def vfPolyBound (n D : Nat) (m : Nat) : Nat :=
  (2 * m + 7)
  + ((4 * m + 10)
     + ((2 * (2 * m) + 2 * m + 14)
        + ((8 * (2 * m) + 17 * (m + 2) + ((m + 2) + 1) * (4 * (m + 2) + 19)
            + (m + 2) * (6 * (2 * m) + 28 * (m + 2) + 77) + 110)
           + (2 * (m + 2) + 3 * n + 8))))
  + ((4 * (3 * (m + 2) + m) + 6 * n + 2 * (m + 2) + 3 * D + 47) * (m + 3) + 1)

/-- `vfPolyBound n D` is `PolyDom` (a polynomial in `m`, built from `+`/`*`/constants/`id`). -/
theorem polyDom_vfPolyBound (n D : Nat) : Polynomial.PolyDom (vfPolyBound n D) := by
  unfold vfPolyBound
  repeat' first
    | exact Polynomial.polyDom_id
    | exact Polynomial.polyDom_const _
    | apply Polynomial.polyDom_add
    | apply Polynomial.polyDom_mul

/-- **`verifierRT2_haltsIn`** — on a valid input `encodeSD (b::bs) cert`, `verifierRT2` HALTS
    within `vfPolyBound n D |input|`: the pre-loop chain (`decodeRuntimePadSetup2_runBounded`,
    `B_pre`) accepts to the loop-start config, then the driver loop HALTS (`loop_haltsIn_decodeSetup`,
    `B_loop`). `seq_haltsIn` gives halting in `Npre+Nloop`; the bound `Npre+Nloop ≤ vfPolyBound |input|`
    is monotonicity (`encodeSD_length` gives `(b::bs).length, bs.length, cert.length ≤ |input|`;
    the 3 product terms via `Nat.mul_le_mul`). This is `B₂`. -/
theorem verifierRT2_haltsIn (ntm : EffNTM n) (D : Nat) (b : Bit) (bs cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D) :
    ∃ B, B ≤ vfPolyBound n D (encodeSD (b :: bs) cert).length ∧
      Config.IsHalted (steps (verifierRT2 ntm D)
      ⟨MachineState.running (verifierRT2 ntm D).start, initTape (encodeSD (b :: bs) cert)⟩ B) := by
  obtain ⟨Npre, hNpre, hcfgpre, hrunpre⟩ := decodeRuntimePadSetup2_runBounded ntm b bs cert
  obtain ⟨Nloop, hres, tout, hNloop, hcfgloop⟩ := loop_haltsIn_decodeSetup ntm D b bs cert hn2 hD hDf
  refine ⟨Npre + Nloop, ?_, ?_⟩
  · -- monotonicity: Npre + Nloop ≤ vfPolyBound n D |input|
    have hlen := encodeSD_length (b :: bs) cert
    have hbs : (b :: bs).length ≤ (encodeSD (b :: bs) cert).length := by omega
    have hcert : cert.length ≤ (encodeSD (b :: bs) cert).length := by omega
    have hbs' : bs.length ≤ (encodeSD (b :: bs) cert).length := by
      simp only [List.length_cons] at hlen; omega
    have hP1 : ((cert.length + 2) + 1) * (4 * (cert.length + 2) + 19)
        ≤ (((encodeSD (b :: bs) cert).length + 2) + 1)
            * (4 * ((encodeSD (b :: bs) cert).length + 2) + 19) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hP2 : (cert.length + 2) * (6 * (2 * (b :: bs).length) + 28 * (cert.length + 2) + 77)
        ≤ ((encodeSD (b :: bs) cert).length + 2)
            * (6 * (2 * (encodeSD (b :: bs) cert).length)
                + 28 * ((encodeSD (b :: bs) cert).length + 2) + 77) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hP3 : (4 * (3 * (cert.length + 2) + bs.length) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
          * (cert.length + 3)
        ≤ (4 * (3 * ((encodeSD (b :: bs) cert).length + 2) + (encodeSD (b :: bs) cert).length)
              + 6 * n + 2 * ((encodeSD (b :: bs) cert).length + 2) + 3 * D + 47)
            * ((encodeSD (b :: bs) cert).length + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold vfPolyBound
    omega
  show Config.IsHalted (steps (seq (seq markedDecode (seq certPad2 (seq runtimePad (setupQ ntm.start))))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark))
    ⟨MachineState.running _, initTape (encodeSD (b :: bs) cert)⟩ (Npre + Nloop))
  refine seq_haltsIn _ _ _ Npre Nloop ?_ ?_
  · exact ⟨HaltState.accept, by rw [hcfgpre]⟩
  · intro tmid j hj hjacc
    have hjN : j = Npre := by
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · obtain ⟨qq, hqq⟩ := hrunpre j hlt
        rw [hjacc] at hqq; exact absurd hqq (by simp)
      · exact heq
    subst hjN
    have htmid : tmid = cfgTapeOf ntm.start
        (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank) :=
      congrArg Config.tape (hjacc.symm.trans hcfgpre)
    subst htmid
    refine ⟨hres, ?_⟩
    show (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf ntm.start
            (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
            ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
              List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1)
                Symbol.blank)⟩ Nloop).state = MachineState.halted hres
    rw [hcfgloop]

/-- **`verifierFull_haltsIn` (nonempty valid input)** — `verifierFull` HALTS on `encodeSD (b::bs)
    cert`: the front-end halts within `B₁` (`frontend_haltsIn`); it ACCEPTS leaving `tmid ≈ initTape`
    (`frontend_run`, identity-up-to-`TapeEquiv`); `verifierRT2` halts on `tmid` (transport of
    `verifierRT2_haltsIn` via `isHalted_steps_TapeEquiv`). Composed by `seq_haltsIn`. **verifierFull
    is total on valid nonempty inputs** — the structural skeleton for `polyTime` (modulo the poly
    bound + the input=[]/malformed cases). -/
theorem verifierFull_haltsIn (ntm : EffNTM n) (D : Nat) (b : Bit) (bs cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D) :
    ∃ B, B ≤ (((encodeSD (b :: bs) cert).length + 2) + ((encodeSD (b :: bs) cert).length + 2 + 3))
        + vfPolyBound n D (encodeSD (b :: bs) cert).length ∧
      Config.IsHalted (steps (verifierFull ntm D)
      ⟨MachineState.running (verifierFull ntm D).start, initTape (encodeSD (b :: bs) cert)⟩ B) := by
  obtain ⟨Nf, hNf, hNf_run⟩ := frontend_run (b :: bs) cert
  obtain ⟨B2, hB2, hRT2⟩ := verifierRT2_haltsIn ntm D b bs cert hn2 hD hDf
  have hfront := frontend_haltsIn (encodeSD (b :: bs) cert)
  refine ⟨(((encodeSD (b :: bs) cert).length + 2) + ((encodeSD (b :: bs) cert).length + 2 + 3)) + B2,
    by omega, ?_⟩
  refine seq_haltsIn (seq validateSD resetToStart) (verifierRT2 ntm D)
    (initTape (encodeSD (b :: bs) cert))
    (((encodeSD (b :: bs) cert).length + 2) + ((encodeSD (b :: bs) cert).length + 2 + 3)) B2 hfront ?_
  intro tmid j hj hjacc
  have htmid : tmid = (Tape.moveLeft (initTape (encodeSD (b :: bs) cert))).moveRight := by
    rcases Nat.lt_or_ge j Nf with hlt | hge
    · obtain ⟨qq, hqq⟩ := hNf_run j hlt
      rw [hjacc] at hqq; exact absurd hqq (by simp)
    · have hstepeq : steps (seq validateSD resetToStart)
          ⟨MachineState.running (seq validateSD resetToStart).start, initTape (encodeSD (b :: bs) cert)⟩ j
          = steps (seq validateSD resetToStart)
          ⟨MachineState.running (seq validateSD resetToStart).start, initTape (encodeSD (b :: bs) cert)⟩ Nf := by
        obtain ⟨d, rfl⟩ : ∃ d, j = Nf + d := ⟨j - Nf, by omega⟩
        rw [steps_add, hNf]
        exact steps_halted_fixed (seq validateSD resetToStart) _ ⟨HaltState.accept, rfl⟩ d
      rw [hstepeq, hNf] at hjacc
      exact (congrArg Config.tape hjacc).symm
  subst htmid
  exact isHalted_steps_TapeEquiv (verifierRT2 ntm D) _
    (Tape.moveRight_moveLeft _).symm B2 hRT2

/-- **`frontend_accepts_valid`** — if the front-end (`seq validateSD resetToStart`) HALT-ACCEPTS
    on `input`, then `input` is a valid encoding `encodeSD x cert`. `validateSD` is total
    (`validateSD_haltsIn`); were its first halt a REJECT, the seq would halt-reject
    (`steps_seq_reject_config`), contradicting the accept by determinism (halt config is fixed);
    so `validateSD` accepts, and `validateSD_accept_valid` extracts the encoding. -/
theorem frontend_accepts_valid (input : BitString) {j : Nat}
    (hacc : (steps (seq validateSD resetToStart)
      ⟨MachineState.running (seq validateSD resetToStart).start, initTape input⟩ j).state
      = MachineState.halted HaltState.accept) :
    ∃ x cert, input = encodeSD x cert := by
  obtain ⟨jf, hjfle, hjfhalt, hjfrun⟩ := exists_first_halt validateSD
    ⟨MachineState.running validateSD.start, initTape input⟩ (input.length + 2)
    (validateSD_haltsIn input)
  obtain ⟨hs, hstate⟩ := hjfhalt
  cases hs with
  | accept => exact validateSD_accept_valid input ⟨jf, hstate⟩
  | reject =>
      exfalso
      obtain ⟨jf', rfl⟩ : ∃ jf', jf = jf' + 1 := by
        cases jf with
        | zero => rw [steps_zero] at hstate; exact absurd hstate (by simp)
        | succ k => exact ⟨k, rfl⟩
      have hr : (steps (seq validateSD resetToStart)
          ⟨MachineState.running (seq validateSD resetToStart).start, initTape input⟩ (jf' + 1)).state
          = MachineState.halted HaltState.reject :=
        steps_seq_reject_config validateSD resetToStart
          ⟨MachineState.running validateSD.start, initTape input⟩ jf'
          (fun i hi => running_of_not_halted (hjfrun i (by omega))) hstate
      have ha2 : (steps (seq validateSD resetToStart)
          ⟨MachineState.running (seq validateSD resetToStart).start, initTape input⟩
          (j + (jf' + 1))).state = MachineState.halted HaltState.accept := by
        rw [steps_add, steps_halted_fixed _ _ ⟨HaltState.accept, hacc⟩]; exact hacc
      have hr2 : (steps (seq validateSD resetToStart)
          ⟨MachineState.running (seq validateSD resetToStart).start, initTape input⟩
          (j + (jf' + 1))).state = MachineState.halted HaltState.reject := by
        rw [show j + (jf' + 1) = (jf' + 1) + j from by omega, steps_add,
          steps_halted_fixed _ _ ⟨HaltState.reject, hr⟩]; exact hr
      rw [ha2] at hr2; exact absurd hr2 (by simp)

-- ============================================================================
-- polyTime — the bridge from a uniform `PolyDom` halting bound to `polyTime`.
-- ============================================================================

/-- **`polyTime_of_haltsBound`** — if every input HALTS within `f |input|` steps and `f` is
    `PolyDom`, the machine runs in polynomial time. The clean reduction `polyTime` needs: pick the
    dominating polynomial `p ≥ f` and lift each per-input halt to step `eval p |input|`
    (`isHalted_steps_mono`). The final glue for `polyTime verifierFull` once the uniform halting
    bound (across reject / valid-nonempty / valid-empty inputs) is assembled. -/
theorem polyTime_of_haltsBound {m : Nat} (tm : TM m) (f : Nat → Nat)
    (hf : Polynomial.PolyDom f)
    (hh : ∀ input : BitString,
      Config.IsHalted (steps tm (initConfig tm input) (f input.length))) :
    polyTime tm := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨p, fun input => ?_⟩
  show Config.IsHalted (steps tm (initConfig tm input) (Polynomial.eval p input.length))
  exact isHalted_steps_mono (hp input.length) (hh input)

/-- **`polyTime_verifierFull`** — `verifierFull` runs in POLYNOMIAL TIME, *given* that `verifierRT2`
    halts (within `vfPolyBound`) on every empty-prefix valid input `encodeSD [] cert` (`hempty` — the
    sole remaining x=[] decode lemma). Assembly: `polyTime_of_haltsBound` with `f m = (B₁ m) +
    vfPolyBound n D m` (`PolyDom`); for every input, `seq_haltsIn` of front-end (`frontend_haltsIn`,
    `B₁`) + `verifierRT2` (`B₂ = vfPolyBound`). The `h2` (front-end accepts ⟹ verifierRT2 halts on the
    output) is discharged by `frontend_accepts_valid` (input `= encodeSD x cert`) then casing on `x`:
    nonempty ⟹ `verifierRT2_haltsIn`, empty ⟹ `hempty`; both transported onto the front-end output
    `tmid ≈ initTape` via `isHalted_steps_TapeEquiv` + bounded by `isHalted_steps_mono`. Reject inputs:
    `h2` is vacuous, the seq halts in `B₁`. **Everything but `hempty` (the x=[] decode) is proven.** -/
theorem polyTime_verifierFull (ntm : EffNTM n) (D : Nat)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D)
    (hempty : ∀ cert : BitString, ∃ B,
      B ≤ vfPolyBound n D (encodeSD [] cert).length ∧
      Config.IsHalted (steps (verifierRT2 ntm D)
        ⟨MachineState.running (verifierRT2 ntm D).start, initTape (encodeSD [] cert)⟩ B)) :
    polyTime (verifierFull ntm D) := by
  refine polyTime_of_haltsBound (verifierFull ntm D)
    (fun m => ((m + 2) + (m + 2 + 3)) + vfPolyBound n D m) ?_ ?_
  · apply Polynomial.polyDom_add
    · repeat' first
        | exact Polynomial.polyDom_id
        | exact Polynomial.polyDom_const _
        | apply Polynomial.polyDom_add
        | apply Polynomial.polyDom_mul
    · exact polyDom_vfPolyBound n D
  · intro input
    show Config.IsHalted (steps (seq (seq validateSD resetToStart) (verifierRT2 ntm D))
      ⟨MachineState.running _, initTape input⟩
      (((input.length + 2) + (input.length + 2 + 3)) + vfPolyBound n D input.length))
    refine seq_haltsIn (seq validateSD resetToStart) (verifierRT2 ntm D) (initTape input)
      ((input.length + 2) + (input.length + 2 + 3)) (vfPolyBound n D input.length)
      (frontend_haltsIn input) ?_
    intro tmid jacc hjle hjacc
    obtain ⟨x, cert, rfl⟩ := frontend_accepts_valid input (congrArg Config.state hjacc)
    obtain ⟨Nf, hNf, hNf_run⟩ := frontend_run x cert
    have htmid : tmid = (Tape.moveLeft (initTape (encodeSD x cert))).moveRight := by
      rcases Nat.lt_or_ge jacc Nf with hlt | hge
      · obtain ⟨qq, hqq⟩ := hNf_run jacc hlt
        rw [hjacc] at hqq; exact absurd hqq (by simp)
      · have hstepeq : steps (seq validateSD resetToStart)
            ⟨MachineState.running (seq validateSD resetToStart).start, initTape (encodeSD x cert)⟩ jacc
            = steps (seq validateSD resetToStart)
            ⟨MachineState.running (seq validateSD resetToStart).start, initTape (encodeSD x cert)⟩ Nf := by
          obtain ⟨d, rfl⟩ : ∃ d, jacc = Nf + d := ⟨jacc - Nf, by omega⟩
          rw [steps_add, hNf]
          exact steps_halted_fixed (seq validateSD resetToStart) _ ⟨HaltState.accept, rfl⟩ d
        rw [hstepeq, hNf] at hjacc
        exact (congrArg Config.tape hjacc).symm
    subst htmid
    -- verifierRT2 halts on the front-end output `tmid ≈ initTape` within `vfPolyBound`.
    have hTE : Tape.TapeEquiv (initTape (encodeSD x cert))
        ((Tape.moveLeft (initTape (encodeSD x cert))).moveRight) :=
      (Tape.moveRight_moveLeft _).symm
    cases x with
    | nil =>
        obtain ⟨B, hBle, hRT2⟩ := hempty cert
        exact isHalted_steps_mono hBle
          (isHalted_steps_TapeEquiv (verifierRT2 ntm D) _ hTE B hRT2)
    | cons b bs =>
        obtain ⟨B, hBle, hRT2⟩ := verifierRT2_haltsIn ntm D b bs cert hn2 hD hDf
        exact isHalted_steps_mono hBle
          (isHalted_steps_TapeEquiv (verifierRT2 ntm D) _ hTE B hRT2)

-- ============================================================================
-- verifierRT2g halting — wiring the growHead gadget into a poly-time halting
-- bound for BOTH empty and nonempty valid inputs (discharges hempty for g).
-- ============================================================================

/-- **`RunBounded` is invariant under `TapeEquiv` (transport).** If `M` halt-accepts within `B`
    from `t₁` and `t₁ ≈ t₂`, then `M` halt-accepts within the same `B` from `t₂`, reaching a
    final tape `TapeEquiv` to the original. (Used to push the empty grow gadget's trailing-blank
    output onto the clean rest chain, whose `certPad2`/`runtimePad` preconditions need a blank-free
    cert region.) -/
theorem runBounded_tapeEquiv {k : Nat} (M : TM k) {t₁ t₂ tfin : Tape} {B : Nat}
    (h : RunBounded M t₁ tfin B) (hTE : Tape.TapeEquiv t₁ t₂) :
    ∃ tfin2, RunBounded M t₂ tfin2 B ∧ Tape.TapeEquiv tfin tfin2 := by
  obtain ⟨N, hN, hcfg, hrun⟩ := h
  refine ⟨(steps M ⟨MachineState.running M.start, t₂⟩ N).tape,
    runBounded_of_parts M t₂ N _ B ?_ rfl ?_ hN, ?_⟩
  · rw [← (steps_TapeEquiv M (MachineState.running M.start) hTE N).1]
    exact congrArg Config.state hcfg
  · intro i hi
    obtain ⟨q, hq⟩ := hrun i hi
    exact ⟨q, by rw [← (steps_TapeEquiv M (MachineState.running M.start) hTE i).1]; exact hq⟩
  · have h2 := (steps_TapeEquiv M (MachineState.running M.start) hTE N).2
    rw [congrArg Config.tape hcfg] at h2; exact h2

/-- **`decodeRuntimePadSetup2g_runBounded` (nonempty)** — the `g`-prefix
    `markedDecode·growHead·certPad2·runtimePad·setupQ` as a `RunBounded`, reaching the SAME loop-start
    config as `decodeRuntimePadSetup2_runBounded` (the no-op `growHead` adds 2 steps). -/
theorem decodeRuntimePadSetup2g_runBounded (ntm : EffNTM n) (b : Bit) (bs cert : BitString) :
    RunBounded (seq markedDecode (seq growHead (seq certPad2 (seq runtimePad (setupQ ntm.start)))))
      (initTape (encodeSD (b :: bs) cert))
      (cfgTapeOf ntm.start
        (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank))
      (2 + ((4 * (b :: bs).length + 10)
        + ((2 * (2 * (b :: bs).length) + 2 * cert.length + 14)
        + ((8 * (2 * (b :: bs).length) + 17 * (cert.length + 2)
            + ((cert.length + 2) + 1) * (4 * (cert.length + 2) + 19)
            + (cert.length + 2) * (6 * (2 * (b :: bs).length) + 28 * (cert.length + 2) + 77) + 110)
        + (2 * (cert.length + 2) + 3 * n + 8))))) := by
  have hlay_in : layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)
      = ⟨[], Symbol.mark, (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
          ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩ := by
    unfold layoutTape2; simp [initTape, List.append_assoc]
  have hnoop : RunBounded growHead (layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol))
      (layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)) 2 := by
    rw [hlay_in]
    have hsplit : (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
          ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol
        = bitToSymbol b :: ([bitToSymbol b] ++ (bs.map bitToSymbol).flatMap code
            ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol) := by
      cases b <;> simp [code, bitToSymbol]
    rw [hsplit]
    exact growHead_runBounded_nonempty (bitToSymbol b) _ (by cases b <;> simp [bitToSymbol])
  -- the markedDecode·certPad2·runtimePad·setupQ stages (identical to the non-g lemma)
  have hbase := decodeRuntimePadSetup2_runBounded ntm b bs cert
  -- re-derive the staged pieces so we can splice in `hnoop`
  have hcodesb : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.blank := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_blank _ (heq ▸ h)
    · exact flatMap_code_ne_blank _ (heq ▸ h)
  have hcodesm : ∀ s ∈ code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code, s ≠ Symbol.mark := by
    intro s hs heq; rcases List.mem_append.1 hs with h | h
    · exact code_ne_mark _ (heq ▸ h)
    · exact flatMap_code_ne_mark _ (heq ▸ h)
  have hmapb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hmapm : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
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
  have h1 := decodeToLayout_runBounded b bs cert
  have h2 := certPad2_runBounded (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol) hcodesb hcodesm hmapb hmapm
  have h3 := runtimePad_run'_runBounded (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code)
    (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) Symbol.zero Symbol.zero
    (cert.map bitToSymbol).reverse hcodesb hcodesm hcr hcertb hcertbit
  have h4 := setupQ_runBounded (n := n) ntm.start (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length)
    ((bs.map bitToSymbol).flatMap code ++ padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length)
    ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
      List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)
    (bitToSymbol b) (padCodesL_ne_blank _)
  rw [show (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code) ++ padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length
        = code (bitToSymbol b) ++ ((bs.map bitToSymbol).flatMap code ++ padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) from by
      simp [List.append_assoc]] at h3
  have hcfg : cfgTapeOf ntm.start (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)
      = cfgTape ntm.start (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) (bitToSymbol b)
          ((bs.map bitToSymbol).flatMap code ++ padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
          ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
            List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank) := by
    unfold cfgTapeOf padTape padCodesL; simp [initTape, List.flatMap_append, List.append_assoc]
  have hcodeslen : (code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code).length
      = 2 * (b :: bs).length := by
    rw [List.length_append, code_length, flatMap_code_length, List.length_map, List.length_cons]; omega
  have hcert'len : (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length = cert.length + 2 := by
    rw [List.length_append, List.length_map]; rfl
  have hmaplen : (cert.map bitToSymbol).length = cert.length := List.length_map ..
  have hpadlen : (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length).length
      = 2 * (cert.length + 2) := by rw [padCodesL_length, hcert'len]
  rw [hcfg]
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ (hlay_in ▸ h1)
    (seq_runBounded_compose _ _ _ _ _ _ _ hnoop
      (seq_runBounded_compose _ _ _ _ _ _ _ (hlay_in ▸ h2)
        (seq_runBounded_compose _ _ _ _ _ _ _ h3 h4))))
  rw [hpadlen, hcert'len, hcodeslen, hmaplen]
  omega

/-- **`loop_haltsIn_growEmpty`** — the driver loop HALTS on the SYMMETRIC empty loop-start config
    (`cfgTapeOf ntm.start (padTape (initTape []) M)`, both pads `= M = |cert|+2`), the config the
    grown empty chain produces. Mirror of `loop_haltsIn_decodeSetup` with `initTape []` (no head
    bit; right pad `= M ≥ is.length`, so the off-by-one of the un-grown empty layout is gone). -/
theorem loop_haltsIn_growEmpty (ntm : EffNTM n) (D : Nat) (cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D) :
    ∃ N hres tout,
      N ≤ (4 * (3 * (cert.length + 2)) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
          * (cert.length + 3) + 1 ∧
      steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
        ⟨MachineState.running (driverLoopBody D ntm).start,
          cfgTapeOf ntm.start
            (padTape (initTape []) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
            ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
              List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)⟩ N
      = ⟨MachineState.halted hres, tout⟩ := by
  obtain ⟨is, hcert_eq, his_len⟩ := certPad2_eq_encSym cert
  have hel : (encSym is).length = cert.length + 2 := by
    rw [← hcert_eq]; simp [List.length_append, List.length_map]
  have hisl : is.length ≤ cert.length + 2 := by
    rw [his_len]; have := decodeChoiceSeq_length_le cert; omega
  rw [hcert_eq]
  obtain ⟨M, hres, tout, hMle, hcfg⟩ := driverLoop_haltsIn_gen D ntm is
    ⟨MachineState.running ntm.start, padTape (initTape []) (encSym is).length⟩ ntm.start 0
    (3 * (cert.length + 2)) (cert.length + 2)
    (4 * (3 * (cert.length + 2)) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
    ((encSym is).length + 1) hn2 hD hDf rfl
    (by simp only [padTape_left_length, initTape, List.length_nil]; omega)
    (by simp only [padTape_right_length, initTape, List.length_nil]; omega)
    (by simp only [padTape_left_length, padTape_right_length, initTape, List.length_nil]; omega)
    (by rw [Nat.zero_add, encSym_length] at *; omega)
    (by omega)
  refine ⟨M, hres, tout, ?_, hcfg⟩
  have : (4 * (3 * (cert.length + 2)) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
      * (is.length + 1)
      ≤ (4 * (3 * (cert.length + 2)) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
          * (cert.length + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- **`restCleanEmpty_runBounded`** — the clean rest chain `certPad2·runtimePad·setupQ` on the
    materialised-head empty tape `⟨[], mark, [zero,one] ++ blank::blank::cert.map⟩` (head code
    `[zero,one] = code blank`) reaches the SYMMETRIC loop-start config. -/
theorem restCleanEmpty_runBounded (ntm : EffNTM n) (cert : BitString) :
    RunBounded (seq certPad2 (seq runtimePad (setupQ ntm.start)))
      ⟨[], Symbol.mark, (code Symbol.blank) ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩
      (cfgTapeOf ntm.start
        (padTape (initTape []) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank))
      ((2 * 2 + 2 * cert.length + 14)
        + ((8 * 2 + 17 * (cert.length + 2) + ((cert.length + 2) + 1) * (4 * (cert.length + 2) + 19)
            + (cert.length + 2) * (6 * 2 + 28 * (cert.length + 2) + 77) + 110)
        + (2 * (cert.length + 2) + 3 * n + 8))) := by
  have hcodesb : ∀ s ∈ code Symbol.blank, s ≠ Symbol.blank := by decide
  have hcodesm : ∀ s ∈ code Symbol.blank, s ≠ Symbol.mark := by decide
  have hmapb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hmapm : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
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
  have h2 := certPad2_runBounded (code Symbol.blank) (cert.map bitToSymbol) hcodesb hcodesm hmapb hmapm
  have h3 := runtimePad_run'_runBounded (code Symbol.blank)
    (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) Symbol.zero Symbol.zero
    (cert.map bitToSymbol).reverse hcodesb hcodesm hcr hcertb hcertbit
  have h4 := setupQ_runBounded (n := n) ntm.start
    (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length)
    (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length)
    ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
      List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)
    Symbol.blank (padCodesL_ne_blank _)
  have hcfg : cfgTapeOf ntm.start (padTape (initTape []) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)
      = cfgTape ntm.start (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) Symbol.blank
          (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
          ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
            List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank) := by
    unfold cfgTapeOf padTape padCodesL; simp [initTape, List.flatMap_append, List.append_assoc]
  have hmaplen : (cert.map bitToSymbol).length = cert.length := List.length_map ..
  have hcert'len : (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length = cert.length + 2 := by
    rw [List.length_append, List.length_map]; rfl
  have hpadlen : (padCodesL (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length).length
      = 2 * (cert.length + 2) := by rw [padCodesL_length, hcert'len]
  rw [hcfg]
  refine runBounded_mono ?_ (seq_runBounded_compose _ _ _ _ _ _ _ h2
    (seq_runBounded_compose _ _ _ _ _ _ _ h3 h4))
  rw [hpadlen, hcert'len, hmaplen]
  simp only [show (code Symbol.blank).length = 2 from rfl]
  omega

/-- **`growEmpty_pre_runBounded`** — the full `g`-prefix
    `markedDecode·growHead·certPad2·runtimePad·setupQ` on `encodeSD [] cert`. `markedDecode` yields
    the head-less layout `⟨[], mark, blank::blank::cert.map⟩`; `growHead` GROWS a blank head-code
    (with a trailing-blank artifact); the artifact tape is `TapeEquiv` to the clean materialised-head
    tape, on which the rest chain reaches the SYMMETRIC loop-start config (`runBounded_tapeEquiv`
    pushes the rest chain onto the artifact tape, reaching a `TapeEquiv`-clean dirty config). -/
theorem growEmpty_pre_runBounded (ntm : EffNTM n) (cert : BitString) :
    ∃ tdirty,
      RunBounded (seq markedDecode (seq growHead (seq certPad2 (seq runtimePad (setupQ ntm.start)))))
        (initTape (encodeSD [] cert)) tdirty
        (10 + ((8 * cert.length + 49)
          + ((2 * 2 + 2 * cert.length + 14)
            + ((8 * 2 + 17 * (cert.length + 2) + ((cert.length + 2) + 1) * (4 * (cert.length + 2) + 19)
                + (cert.length + 2) * (6 * 2 + 28 * (cert.length + 2) + 77) + 110)
            + (2 * (cert.length + 2) + 3 * n + 8))))) ∧
      Tape.TapeEquiv
        (cfgTapeOf ntm.start
          (padTape (initTape []) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
          ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
            List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank))
        tdirty := by
  have hmapb : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  have hmapm : ∀ s ∈ cert.map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> decide
  -- markedDecode: head-less layout
  have hmd : RunBounded markedDecode (initTape (encodeSD [] cert))
      ⟨[], Symbol.mark, Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩ 10 := by
    have h := markedDecode_decodeSD_runBounded [] cert; simpa using h
  -- growHead: GROW (cell after head-mark is blank)
  have hgrow := growHead_runBounded_empty (cert.map bitToSymbol) hmapb hmapm
  have hmaplen : (cert.map bitToSymbol).length = cert.length := List.length_map ..
  rw [hmaplen] at hgrow
  -- clean rest chain on the materialised-head tape
  have hrest := restCleanEmpty_runBounded ntm cert
  -- TapeEquiv: clean tape ≈ growHead's trailing-blank output
  have hCD : Tape.TapeEquiv
      (⟨[], Symbol.mark, code Symbol.blank ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol⟩ : Tape)
      (⟨[], Symbol.mark, Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank ::
          (cert.map bitToSymbol ++ [Symbol.blank])⟩ : Tape) := by
    refine ⟨rfl, Tape.ListEquiv.refl [], ?_⟩
    show Tape.ListEquiv (code Symbol.blank ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol)
        (Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cert.map bitToSymbol ++ [Symbol.blank]))
    rw [show (Symbol.zero :: Symbol.one :: Symbol.blank :: Symbol.blank :: (cert.map bitToSymbol ++ [Symbol.blank]))
          = (code Symbol.blank ++ Symbol.blank :: Symbol.blank :: cert.map bitToSymbol) ++ [Symbol.blank] from by
        simp [code]]
    exact (listEquiv_append_blank _).symm
  obtain ⟨tdirty, hrestD, hTEcd⟩ := runBounded_tapeEquiv _ hrest hCD
  refine ⟨tdirty, ?_, hTEcd⟩
  exact runBounded_mono (by omega) (seq_runBounded_compose _ _ _ _ _ _ _ hmd
    (seq_runBounded_compose _ _ _ _ _ _ _ hgrow hrestD))

/-- **`emptyBoundG n D m`** — the explicit polynomial dominating the empty-input (`x=[]`) halting
    bound of `verifierRT2g` (`B_pre` from `growEmpty_pre_runBounded` + `B_loop` from
    `loop_haltsIn_growEmpty`, with `cert.length` replaced by `m`). -/
def emptyBoundG (n D m : Nat) : Nat :=
  (10 + ((8 * m + 49)
    + ((2 * 2 + 2 * m + 14)
      + ((8 * 2 + 17 * (m + 2) + ((m + 2) + 1) * (4 * (m + 2) + 19)
          + (m + 2) * (6 * 2 + 28 * (m + 2) + 77) + 110)
      + (2 * (m + 2) + 3 * n + 8)))))
  + ((4 * (3 * (m + 2)) + 6 * n + 2 * (m + 2) + 3 * D + 47) * (m + 3) + 1)

theorem polyDom_emptyBoundG (n D : Nat) : Polynomial.PolyDom (emptyBoundG n D) := by
  unfold emptyBoundG
  repeat' first
    | exact Polynomial.polyDom_id
    | exact Polynomial.polyDom_const _
    | apply Polynomial.polyDom_add
    | apply Polynomial.polyDom_mul

/-- **`verifierRT2g_hempty`** — `verifierRT2g` HALTS on every empty-prefix valid input
    `encodeSD [] cert` within `emptyBoundG n D |input|`. (The grow gadget discharges the empty
    decode: `growEmpty_pre_runBounded` reaches the symmetric loop-start config, then
    `loop_haltsIn_growEmpty` halts the driver loop; transported across the trailing-blank artifact
    by `isHalted_steps_TapeEquiv`.) This is `hempty` for `verifierRT2g`. -/
theorem verifierRT2g_hempty (ntm : EffNTM n) (D : Nat) (cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D) :
    ∃ B, B ≤ emptyBoundG n D (encodeSD [] cert).length ∧
      Config.IsHalted (steps (verifierRT2g ntm D)
        ⟨MachineState.running (verifierRT2g ntm D).start, initTape (encodeSD [] cert)⟩ B) := by
  obtain ⟨tdirty, hpre, hTEcd⟩ := growEmpty_pre_runBounded ntm cert
  obtain ⟨Npre, hNpre, hcfgpre, hrunpre⟩ := hpre
  obtain ⟨Nloop, hres, tout, hNloop, hcfgloop⟩ := loop_haltsIn_growEmpty ntm D cert hn2 hD hDf
  refine ⟨Npre + Nloop, ?_, ?_⟩
  · -- monotonicity: Npre + Nloop ≤ emptyBoundG n D |input|
    have hcert : cert.length ≤ (encodeSD [] cert).length := by
      have hlen := encodeSD_length ([] : BitString) cert
      simp only [List.length_nil] at hlen; omega
    have hP1 : ((cert.length + 2) + 1) * (4 * (cert.length + 2) + 19)
        ≤ (((encodeSD [] cert).length + 2) + 1) * (4 * ((encodeSD [] cert).length + 2) + 19) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hP2 : (cert.length + 2) * (6 * 2 + 28 * (cert.length + 2) + 77)
        ≤ ((encodeSD [] cert).length + 2) * (6 * 2 + 28 * ((encodeSD [] cert).length + 2) + 77) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hP3 : (4 * (3 * (cert.length + 2)) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
          * (cert.length + 3)
        ≤ (4 * (3 * ((encodeSD [] cert).length + 2)) + 6 * n + 2 * ((encodeSD [] cert).length + 2)
              + 3 * D + 47) * ((encodeSD [] cert).length + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold emptyBoundG
    omega
  show Config.IsHalted (steps (seq (seq markedDecode (seq growHead (seq certPad2 (seq runtimePad (setupQ ntm.start)))))
    (loop_with_exit (driverLoopBody D ntm) Symbol.mark))
    ⟨MachineState.running _, initTape (encodeSD [] cert)⟩ (Npre + Nloop))
  refine seq_haltsIn _ _ _ Npre Nloop ⟨HaltState.accept, by rw [hcfgpre]⟩ ?_
  intro tmid j hj hjacc
  have hjN : j = Npre := by
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · obtain ⟨qq, hqq⟩ := hrunpre j hlt
      rw [hjacc] at hqq; exact absurd hqq (by simp)
    · exact heq
  subst hjN
  have htmid : tmid = tdirty := congrArg Config.tape (hjacc.symm.trans hcfgpre)
  subst htmid
  have hcl : Config.IsHalted (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
      ⟨MachineState.running (driverLoopBody D ntm).start,
        cfgTapeOf ntm.start
          (padTape (initTape []) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
          ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
            List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank)⟩
      Nloop) := ⟨hres, by rw [hcfgloop]⟩
  exact isHalted_steps_TapeEquiv (loop_with_exit (driverLoopBody D ntm) Symbol.mark) _ hTEcd Nloop hcl

/-- **`vfPolyBoundG`** — single-variable polynomial dominating the `verifierRT2g` halting bound on
    ALL valid inputs: `2 + vfPolyBound` (nonempty: the no-op `growHead` adds ≤ 2) plus `emptyBoundG`
    (empty: the grow gadget + symmetric loop). Each case's bound is `≤` this sum. -/
def vfPolyBoundG (n D m : Nat) : Nat := (2 + vfPolyBound n D m) + emptyBoundG n D m

theorem polyDom_vfPolyBoundG (n D : Nat) : Polynomial.PolyDom (vfPolyBoundG n D) := by
  have h1 : Polynomial.PolyDom (fun m => 2 + vfPolyBound n D m) :=
    Polynomial.polyDom_add (Polynomial.polyDom_const 2) (polyDom_vfPolyBound n D)
  exact Polynomial.polyDom_add h1 (polyDom_emptyBoundG n D)

/-- **`verifierRT2g_haltsIn`** — `verifierRT2g` HALTS on EVERY valid input `encodeSD x cert` within
    `vfPolyBoundG n D |input|`, for BOTH `x = []` (`verifierRT2g_hempty`, grow gadget) and `x = b::bs`
    (`decodeRuntimePadSetup2g_runBounded` + `loop_haltsIn_decodeSetup`, no-op `growHead`). This is the
    unconditional `B₂` for `verifierRT2g` — `hempty` is no longer a hypothesis. -/
theorem verifierRT2g_haltsIn (ntm : EffNTM n) (D : Nat) (x cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D) :
    ∃ B, B ≤ vfPolyBoundG n D (encodeSD x cert).length ∧
      Config.IsHalted (steps (verifierRT2g ntm D)
        ⟨MachineState.running (verifierRT2g ntm D).start, initTape (encodeSD x cert)⟩ B) := by
  cases x with
  | nil =>
      obtain ⟨B, hBle, hB⟩ := verifierRT2g_hempty ntm D cert hn2 hD hDf
      exact ⟨B, by unfold vfPolyBoundG; omega, hB⟩
  | cons b bs =>
      obtain ⟨Npre, hNpre, hcfgpre, hrunpre⟩ := decodeRuntimePadSetup2g_runBounded ntm b bs cert
      obtain ⟨Nloop, hres, tout, hNloop, hcfgloop⟩ := loop_haltsIn_decodeSetup ntm D b bs cert hn2 hD hDf
      refine ⟨Npre + Nloop, ?_, ?_⟩
      · have hlen := encodeSD_length (b :: bs) cert
        have hbs : (b :: bs).length ≤ (encodeSD (b :: bs) cert).length := by omega
        have hcert : cert.length ≤ (encodeSD (b :: bs) cert).length := by omega
        have hbs' : bs.length ≤ (encodeSD (b :: bs) cert).length := by
          simp only [List.length_cons] at hlen; omega
        have hP1 : ((cert.length + 2) + 1) * (4 * (cert.length + 2) + 19)
            ≤ (((encodeSD (b :: bs) cert).length + 2) + 1)
                * (4 * ((encodeSD (b :: bs) cert).length + 2) + 19) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hP2 : (cert.length + 2) * (6 * (2 * (b :: bs).length) + 28 * (cert.length + 2) + 77)
            ≤ ((encodeSD (b :: bs) cert).length + 2)
                * (6 * (2 * (encodeSD (b :: bs) cert).length)
                    + 28 * ((encodeSD (b :: bs) cert).length + 2) + 77) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hP3 : (4 * (3 * (cert.length + 2) + bs.length) + 6 * n + 2 * (cert.length + 2) + 3 * D + 47)
              * (cert.length + 3)
            ≤ (4 * (3 * ((encodeSD (b :: bs) cert).length + 2) + (encodeSD (b :: bs) cert).length)
                  + 6 * n + 2 * ((encodeSD (b :: bs) cert).length + 2) + 3 * D + 47)
                * ((encodeSD (b :: bs) cert).length + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
        unfold vfPolyBoundG vfPolyBound
        omega
      show Config.IsHalted (steps (seq (seq markedDecode (seq growHead (seq certPad2 (seq runtimePad (setupQ ntm.start)))))
        (loop_with_exit (driverLoopBody D ntm) Symbol.mark))
        ⟨MachineState.running _, initTape (encodeSD (b :: bs) cert)⟩ (Npre + Nloop))
      refine seq_haltsIn _ _ _ Npre Nloop ⟨HaltState.accept, by rw [hcfgpre]⟩ ?_
      intro tmid j hj hjacc
      have hjN : j = Npre := by
        rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · obtain ⟨qq, hqq⟩ := hrunpre j hlt
          rw [hjacc] at hqq; exact absurd hqq (by simp)
        · exact heq
      subst hjN
      have htmid : tmid = cfgTapeOf ntm.start
          (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
          ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
            List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank) :=
        congrArg Config.tape (hjacc.symm.trans hcfgpre)
      subst htmid
      refine ⟨hres, ?_⟩
      show (steps (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
          ⟨MachineState.running (driverLoopBody D ntm).start,
            cfgTapeOf ntm.start
              (padTape (initTape (b :: bs)) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
              ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
                List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1)
                  Symbol.blank)⟩ Nloop).state = MachineState.halted hres
      rw [hcfgloop]

/-- **The total (always-halting) GROW verifier** — front-end + `verifierRT2g`. Unlike `verifierFull`,
    its `verifierRT2g` provably halts on EVERY valid input (incl. `x=[]`), so this is poly-time
    UNCONDITIONALLY. -/
def verifierFullg {n : Nat} (ntm : EffNTM n) (D : Nat) :=
  seq (seq validateSD resetToStart) (verifierRT2g ntm D)

/-- **`verifierFullg` accepts a valid encoding iff `verifierRT2g` does** (front-end identity-up-to-
    `TapeEquiv`; same proof as `verifierFull_accepts_iff`). -/
theorem verifierFullg_accepts_iff {n : Nat} (ntm : EffNTM n) (D : Nat) (x cert : BitString) :
    accepts (verifierFullg ntm D) (encodeSD x cert)
      ↔ accepts (verifierRT2g ntm D) (encodeSD x cert) := by
  obtain ⟨tmid, hrun, hTE⟩ := frontend_run_tapeEquiv x cert
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨k', hk'⟩ := seq_accept_decompose (seq validateSD resetToStart) (verifierRT2g ntm D)
      (initTape (encodeSD x cert)) tmid hrun hK
    exact (accepts_TapeEquiv (verifierRT2g ntm D)
      (MachineState.running (verifierRT2g ntm D).start) hTE).1 ⟨k', hk'⟩
  · intro hacc
    obtain ⟨k', hk'⟩ := (accepts_TapeEquiv (verifierRT2g ntm D)
      (MachineState.running (verifierRT2g ntm D).start) hTE).2 hacc
    exact seq_accept_compose (seq validateSD resetToStart) (verifierRT2g ntm D)
      (initTape (encodeSD x cert)) tmid hrun hk'

/-- **`polyTime_verifierFullg`** — `verifierFullg` runs in POLYNOMIAL TIME, UNCONDITIONALLY. Same
    assembly as `polyTime_verifierFull` but with `verifierRT2g` whose halting bound
    (`verifierRT2g_haltsIn`) covers `x=[]` and `x=b::bs` alike — so no `hempty` hypothesis. -/
theorem polyTime_verifierFullg (ntm : EffNTM n) (D : Nat)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D) :
    polyTime (verifierFullg ntm D) := by
  refine polyTime_of_haltsBound (verifierFullg ntm D)
    (fun m => ((m + 2) + (m + 2 + 3)) + vfPolyBoundG n D m) ?_ ?_
  · apply Polynomial.polyDom_add
    · repeat' first
        | exact Polynomial.polyDom_id
        | exact Polynomial.polyDom_const _
        | apply Polynomial.polyDom_add
        | apply Polynomial.polyDom_mul
    · exact polyDom_vfPolyBoundG n D
  · intro input
    show Config.IsHalted (steps (seq (seq validateSD resetToStart) (verifierRT2g ntm D))
      ⟨MachineState.running _, initTape input⟩
      (((input.length + 2) + (input.length + 2 + 3)) + vfPolyBoundG n D input.length))
    refine seq_haltsIn (seq validateSD resetToStart) (verifierRT2g ntm D) (initTape input)
      ((input.length + 2) + (input.length + 2 + 3)) (vfPolyBoundG n D input.length)
      (frontend_haltsIn input) ?_
    intro tmid jacc hjle hjacc
    obtain ⟨x, cert, rfl⟩ := frontend_accepts_valid input (congrArg Config.state hjacc)
    obtain ⟨Nf, hNf, hNf_run⟩ := frontend_run x cert
    have htmid : tmid = (Tape.moveLeft (initTape (encodeSD x cert))).moveRight := by
      rcases Nat.lt_or_ge jacc Nf with hlt | hge
      · obtain ⟨qq, hqq⟩ := hNf_run jacc hlt
        rw [hjacc] at hqq; exact absurd hqq (by simp)
      · have hstepeq : steps (seq validateSD resetToStart)
            ⟨MachineState.running (seq validateSD resetToStart).start, initTape (encodeSD x cert)⟩ jacc
            = steps (seq validateSD resetToStart)
            ⟨MachineState.running (seq validateSD resetToStart).start, initTape (encodeSD x cert)⟩ Nf := by
          obtain ⟨d, rfl⟩ : ∃ d, jacc = Nf + d := ⟨jacc - Nf, by omega⟩
          rw [steps_add, hNf]
          exact steps_halted_fixed (seq validateSD resetToStart) _ ⟨HaltState.accept, rfl⟩ d
        rw [hstepeq, hNf] at hjacc
        exact (congrArg Config.tape hjacc).symm
    subst htmid
    have hTE : Tape.TapeEquiv (initTape (encodeSD x cert))
        ((Tape.moveLeft (initTape (encodeSD x cert))).moveRight) :=
      (Tape.moveRight_moveLeft _).symm
    obtain ⟨B, hBle, hRT2⟩ := verifierRT2g_haltsIn ntm D x cert hn2 hD hDf
    exact isHalted_steps_mono hBle
      (isHalted_steps_TapeEquiv (verifierRT2g ntm D) _ hTE B hRT2)

-- ============================================================================
-- The input = [] acceptance IFF edge (empty soundness + completeness for the
-- GROW verifier). The grow gadget makes the empty layout a SYMMETRIC NTM config
-- on `initTape []`, so the GENERAL loop-correctness bridges apply directly.
-- ============================================================================

/-- **`verifierRT2g` empty soundness** — `verifierRT2g` accepting `encodeSD [] cert` ⟹
    `nAccepts_eff ntm []`. The `g`-prefix reaches the grown (symmetric) loop-start config
    (`growEmpty_pre_runBounded`, up to the trailing-blank artifact); the loop accepts there, so
    `loop_accept_imp_nAccepts_gen` (general over input, here `[]`) concludes the NTM accepts. -/
theorem verifierRT2g_sound_empty (D : Nat) (ntm : EffNTM n) (cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D)
    (hacc : accepts (verifierRT2g ntm D) (encodeSD [] cert)) :
    nAccepts_eff ntm [] := by
  obtain ⟨K, hK⟩ := hacc
  obtain ⟨tdirty, hpre, hTEcd⟩ := growEmpty_pre_runBounded ntm cert
  obtain ⟨k, hk⟩ := seq_accept_decompose _ _ (initTape (encodeSD [] cert)) tdirty
    (runBounded_to_run hpre) hK
  have hTEstrip : Tape.TapeEquiv
      (cfgTapeOf ntm.start (padTape (initTape []) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank))
      (cfgTapeOf ntm.start (padTape (initTape []) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ [Symbol.one])) := by
    have h := cfgTapeOf_trailing_blank_TapeEquiv ntm.start
      (padTape (initTape []) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
      ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1)
      ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ [Symbol.one])
    rwa [show ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ [Symbol.one]) ++
          List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank
          = (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one ::
            List.replicate ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length + 1) Symbol.blank
          from by simp] at h
  have hchainTE : Tape.TapeEquiv tdirty
      (cfgTapeOf ntm.start (padTape (initTape []) (cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length) 0
        ((cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero]) ++ [Symbol.one])) :=
    hTEcd.symm.trans hTEstrip
  obtain ⟨k', hk'⟩ := (accepts_TapeEquiv (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (MachineState.running (loop_with_exit (driverLoopBody D ntm) Symbol.mark).start) hchainTE).1 ⟨k, hk⟩
  have hmap : cert.map bitToSymbol ++ [Symbol.zero, Symbol.zero] = (cert ++ [false, false]).map bitToSymbol := by
    rw [List.map_append]; rfl
  rw [hmap] at hk'
  have hP : (decodeChoiceSeq (cert ++ [false, false])).length
      ≤ ((cert ++ [false, false]).map bitToSymbol).length := by
    rw [show ((cert ++ [false, false]).map bitToSymbol).length = (cert ++ [false, false]).length from by simp]
    exact decodeChoiceSeq_length_le _
  exact loop_accept_imp_nAccepts_gen D ntm [] (cert ++ [false, false])
    ((cert ++ [false, false]).map bitToSymbol).length 0
    hn2 hD hDf hP (config_state_accept _ hk')

/-- **`verifierRT2g` empty completeness** — an accepting choice run of `ntm` on `[]` makes
    `verifierRT2g` accept `encodeSD [] (encodeChoiceSeq is)`. `nAccepts_imp_loop_accept` (general)
    drives the loop to accept from the symmetric config; transported onto the `g`-prefix output
    (`growEmpty_pre_runBounded`, via the trailing-blank `TapeEquiv`) and composed. -/
theorem verifierRT2g_complete_empty (D : Nat) (ntm : EffNTM n) (is : List Nat)
    (hn2 : 2 ≤ n) (hiD : ∀ i ∈ is, i < D)
    (hacc_init : (ntm.runChoices (EffNTM.initConfig ntm []) is).state
      = MachineState.halted HaltState.accept) :
    ∃ K, (steps (verifierRT2g ntm D)
        ⟨MachineState.running (verifierRT2g ntm D).start,
          initTape (encodeSD [] (encodeChoiceSeq is))⟩ K).state
      = MachineState.halted HaltState.accept := by
  obtain ⟨M, hM⟩ : ∃ M, M = ((encodeChoiceSeq is).map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length := ⟨_, rfl⟩
  have hP : is.length ≤ M := by
    rw [hM, show ((encodeChoiceSeq is).map bitToSymbol ++ [Symbol.zero, Symbol.zero]).length
          = (encodeChoiceSeq is).length + 2 from by simp]
    exact Nat.le_trans (length_le_encodeChoiceSeq is) (by omega)
  obtain ⟨Mstep, ta, hloop⟩ := nAccepts_imp_loop_accept D ntm [] is M 0
    (Symbol.zero :: Symbol.zero :: Symbol.one :: List.replicate (M + 1) Symbol.blank)
    hn2 hiD hP hacc_init
  obtain ⟨tdirty, hpre, hTEcd⟩ := growEmpty_pre_runBounded ntm (encodeChoiceSeq is)
  rw [encodeChoiceSeq_map_bitToSymbol is] at hTEcd hM
  rw [← hM, show (encSym is ++ [Symbol.zero, Symbol.zero]) ++ Symbol.one :: List.replicate (M + 1) Symbol.blank
        = encSym is ++ Symbol.zero :: Symbol.zero :: Symbol.one :: List.replicate (M + 1) Symbol.blank
        from by simp] at hTEcd
  -- hTEcd : TapeEquiv (loop-start config = nAccepts_imp config) tdirty
  obtain ⟨k', hk'⟩ := (accepts_TapeEquiv (loop_with_exit (driverLoopBody D ntm) Symbol.mark)
    (MachineState.running (loop_with_exit (driverLoopBody D ntm) Symbol.mark).start) hTEcd).1
    ⟨Mstep, congrArg Config.state hloop⟩
  exact seq_accept_compose _ _ (initTape (encodeSD [] (encodeChoiceSeq is))) tdirty
    (runBounded_to_run hpre) hk'

-- ============================================================================
-- The full forward-direction theorem: inNP_eff_to_verifier_sd.
-- ============================================================================

/-- **Verifier characterisation of `L` on ALL inputs, with a POLY-TIME verifier.** From
    `inNP_eff L` we build the always-halting GROW verifier `verifierFullg` (poly-time
    unconditionally) and a polynomial `q` such that `L input ↔ ∃ cert short, accepts verifier
    (encodeSD input cert)` for EVERY `input`. Nonempty: `verifierRT2_iff` transported onto
    `verifierFullg` (front-end + no-op `growHead`). Empty: `verifierRT2g_{sound,complete}_empty`. -/
theorem verifier_iff_full {L : Problems.Language} (h : inNP_eff L) :
    ∃ (m : Nat) (tm : TM m) (p : Polynomial),
      polyTime tm ∧
      ∀ input, L input ↔
        ∃ cert : BitString, cert.length ≤ Polynomial.eval p input.length ∧
          accepts tm (encodeSD input cert) := by
  obtain ⟨n, ntm, hrec, hpt⟩ := h
  obtain ⟨ntm', hrec', hpt'⟩ := exists_ge2_states ntm hrec hpt
  obtain ⟨q, hq⟩ := forward_cert_short ntm' hpt'
  refine ⟨_, verifierFullg ntm' (max ntm'.fanout 1), q,
    polyTime_verifierFullg ntm' (max ntm'.fanout 1) (by omega) (by omega) (by omega), fun input => ?_⟩
  cases input with
  | nil =>
      rw [← hrec' []]
      constructor
      · intro hnacc
        obtain ⟨cs, hlen, hbnd, hrun⟩ := hq [] hnacc
        have hiD : ∀ i ∈ cs, i < max ntm'.fanout 1 := fun i hi => Nat.lt_of_lt_of_le (hbnd i hi) (by omega)
        exact ⟨encodeChoiceSeq cs, hlen,
          (verifierFullg_accepts_iff ntm' (max ntm'.fanout 1) [] (encodeChoiceSeq cs)).2
            (verifierRT2g_complete_empty (max ntm'.fanout 1) ntm' cs (by omega) hiD hrun)⟩
      · rintro ⟨cert, _, hacc⟩
        exact verifierRT2g_sound_empty (max ntm'.fanout 1) ntm' cert (by omega) (by omega) (by omega)
          ((verifierFullg_accepts_iff ntm' (max ntm'.fanout 1) [] cert).1 hacc)
  | cons b bs =>
      rw [← hrec' (b :: bs),
        verifierRT2_iff ntm' b bs (max ntm'.fanout 1) (by omega) (by omega) (by omega) q hq]
      have hbridge : ∀ cert, accepts (verifierFullg ntm' (max ntm'.fanout 1)) (encodeSD (b :: bs) cert)
          ↔ accepts (verifierRT2 ntm' (max ntm'.fanout 1)) (encodeSD (b :: bs) cert) := fun cert =>
        (verifierFullg_accepts_iff ntm' (max ntm'.fanout 1) (b :: bs) cert).trans
          (verifierRT2g_accepts_iff_nonempty ntm' (max ntm'.fanout 1) b bs cert)
      constructor
      · rintro ⟨cert, hlen, hacc⟩
        exact ⟨cert, hlen, (hbridge cert).2 hacc⟩
      · rintro ⟨cert, hlen, hacc⟩
        exact ⟨cert, hlen, (hbridge cert).1 hacc⟩

/-- **`inNP_eff_to_verifier_sd`** — the forward direction of the verifier characterisation of NP:
    every effectively-recognised poly-time language has a poly-time deterministic verifier on the
    self-delimiting encoding. (Phase 07 goal; discharges the role of the `np_to_verifier_principle`
    axiom for the effective formulation.) -/
theorem inNP_eff_to_verifier_sd {L : Problems.Language} (h : inNP_eff L) :
    inNP_verifier_sd L := verifier_iff_full h

/-- **`inNP_to_verifier_sd`** — the forward direction against the FULL (relational) NP class:
    every `inNP` language has a poly-time deterministic self-delimiting verifier. Composes the
    finiteness bridge `inNP_to_inNP_eff` (relational ⇒ effective NTM, `Transition n` finite) with
    the verifier construction `inNP_eff_to_verifier_sd`. Axiom-clean; this is the forward content the
    `np_to_verifier_principle` axiom stood in for, now a theorem for the self-delimiting encoding. -/
theorem inNP_to_verifier_sd {L : Problems.Language} (h : inNP L) :
    inNP_verifier_sd L := inNP_eff_to_verifier_sd (inNP_to_inNP_eff h)

/-- **`verifierFullg` is sound for ANY certificate length.** If `verifierFullg` accepts
    `encodeSD input cert` for *any* `cert` (no length bound), then `ntm` accepts `input`. (The
    length bound in `inNP_verifier_sd` is only needed for the completeness/short-witness direction;
    soundness is unconditional. This is the key to the backward `inNP_verifier_sd → inNP` reduction,
    which uses arbitrary-length certificates.) Assembled from `verifierRT2g_sound_empty` (x=[]) and
    `verifierRT2_sound` via `verifierRT2g_accepts_iff_nonempty` (x=b::bs), plus
    `verifierFullg_accepts_iff`. -/
theorem verifierFullg_sound_any (ntm : EffNTM n) (D : Nat) (input cert : BitString)
    (hn2 : 2 ≤ n) (hD : 0 < D) (hDf : ntm.fanout ≤ D)
    (hacc : accepts (verifierFullg ntm D) (encodeSD input cert)) :
    nAccepts_eff ntm input := by
  have hRT2g : accepts (verifierRT2g ntm D) (encodeSD input cert) :=
    (verifierFullg_accepts_iff ntm D input cert).1 hacc
  cases input with
  | nil => exact verifierRT2g_sound_empty D ntm cert hn2 hD hDf hRT2g
  | cons b bs =>
      obtain ⟨K, hK⟩ := (verifierRT2g_accepts_iff_nonempty ntm D b bs cert).1 hRT2g
      exact verifierRT2_sound D ntm b bs cert hn2 hD hDf hK

end PNP.Complexity
