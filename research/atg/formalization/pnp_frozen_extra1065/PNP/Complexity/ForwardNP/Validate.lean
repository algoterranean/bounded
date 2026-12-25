import PNP.Complexity.ForwardNP.Foundations

/-!
# The self-delimiting-shape validator (poly-time totality front-end)

`polyTime tm` requires `tm` to **halt on every input** within `p |input|` steps —
not merely on well-formed `encodeSD` encodings. The simulation verifier
(`verifierRT2`) is **not** total: its decode front-end (`markedDecode` →
`walkRightToSep`) walks right forever on a malformed input that contains no
`zero,one` separator pair (e.g. an all-zeros bitstring).

This file builds `validateSD`, a 3-state left-to-right scanner that recognises
**exactly** the `encodeSD` shape and HALTS on every input in linearly-many steps.
Composed in front of the verifier (`seq validateSD verifier`), it rejects malformed
inputs fast (so the verifier never reaches its non-terminating walk) while passing
valid encodings through, making the whole machine poly-time on all inputs.

This file proves the load-bearing **totality** fact `validateSD_haltsIn`: the
validator halts on every input within `|input| + 2` steps. (The accept/reject
characterisation and head-reset, used to compose with the verifier and re-prove the
iff, are follow-ups.)
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM

/-- **The self-delimiting-shape validator.** A 3-state scanner reading the raw input
    in pairs: state `0` expects the first cell of a pair, states `1`/`2` remember a
    leading `zero`/`one`. `00`/`11` data pairs continue (back to state `0`); the `01`
    pair ⇒ ACCEPT; anything else (`10`, an unpaired cell, an early `blank`/`mark`) ⇒
    REJECT. **Every running transition moves RIGHT**, so the head can only advance into
    the finite non-blank region and then hit a `blank` — hence it halts on *every*
    input. -/
def validateSD : TM 3 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    match q.val, r with
    | 0, Symbol.zero =>
        { nextState := MachineState.running ⟨1, by omega⟩, write := Symbol.zero, move := Direction.right }
    | 0, Symbol.one =>
        { nextState := MachineState.running ⟨2, by omega⟩, write := Symbol.one, move := Direction.right }
    | 1, Symbol.zero =>
        { nextState := MachineState.running ⟨0, by omega⟩, write := Symbol.zero, move := Direction.right }
    | 1, Symbol.one =>
        { nextState := MachineState.halted HaltState.accept, write := Symbol.one, move := Direction.stay }
    | 2, Symbol.one =>
        { nextState := MachineState.running ⟨0, by omega⟩, write := Symbol.one, move := Direction.right }
    | _, s =>
        { nextState := MachineState.halted HaltState.reject, write := s, move := Direction.stay }

-- ============================================================================
-- Generic step-fixedness for halted configs (local, to avoid extra imports)
-- ============================================================================

/-- Stepping a halted configuration leaves it unchanged. -/
theorem steps_fixed_of_halted {n : Nat} {tm : TM n} {c : Config n}
    (h : Config.IsHalted c) (j : Nat) : steps tm c j = c := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [steps_succ, ih]
      obtain ⟨hh, hstate⟩ := h
      simp only [step, hstate]

/-- Halting is monotone in the step budget. -/
theorem isHalted_steps_mono {n : Nat} {tm : TM n} {c : Config n} {k K : Nat}
    (hk : k ≤ K) (h : Config.IsHalted (steps tm c k)) :
    Config.IsHalted (steps tm c K) := by
  obtain ⟨d, rfl⟩ : ∃ d, K = k + d := ⟨K - k, by omega⟩
  rw [steps_add, steps_fixed_of_halted h d]
  exact h

-- ============================================================================
-- Totality of `validateSD`
-- ============================================================================

/-- **One-step progress.** From any running config, one step either HALTS or moves the
    head one cell to the RIGHT (staying running). -/
theorem validateSD_progress (q : Fin 3) (L R : List Symbol) (c : Symbol) :
    Config.IsHalted (step validateSD ⟨MachineState.running q, ⟨L, c, R⟩⟩) ∨
    ∃ q' : Fin 3, step validateSD ⟨MachineState.running q, ⟨L, c, R⟩⟩
      = ⟨MachineState.running q', (⟨L, c, R⟩ : Tape).moveRight⟩ := by
  have hstep : step validateSD ⟨MachineState.running q, ⟨L, c, R⟩⟩
      = ⟨(validateSD.transition q c).nextState,
         applyMove ((⟨L, c, R⟩ : Tape).write (validateSD.transition q c).write)
           (validateSD.transition q c).move⟩ := rfl
  rw [hstep]
  match q, c with
  | ⟨0, _⟩, Symbol.zero => right; exact ⟨_, rfl⟩
  | ⟨0, _⟩, Symbol.one => right; exact ⟨_, rfl⟩
  | ⟨1, _⟩, Symbol.zero => right; exact ⟨_, rfl⟩
  | ⟨2, _⟩, Symbol.one => right; exact ⟨_, rfl⟩
  | ⟨0, _⟩, Symbol.blank => left; exact ⟨_, rfl⟩
  | ⟨0, _⟩, Symbol.mark => left; exact ⟨_, rfl⟩
  | ⟨1, _⟩, Symbol.one => left; exact ⟨_, rfl⟩
  | ⟨1, _⟩, Symbol.blank => left; exact ⟨_, rfl⟩
  | ⟨1, _⟩, Symbol.mark => left; exact ⟨_, rfl⟩
  | ⟨2, _⟩, Symbol.zero => left; exact ⟨_, rfl⟩
  | ⟨2, _⟩, Symbol.blank => left; exact ⟨_, rfl⟩
  | ⟨2, _⟩, Symbol.mark => left; exact ⟨_, rfl⟩
  | ⟨n + 3, h⟩, _ => exact absurd h (by omega)

/-- Reading a `blank` halts (in any running state). -/
theorem validateSD_blank_halts (q : Fin 3) (L R : List Symbol) :
    Config.IsHalted (step validateSD ⟨MachineState.running q, ⟨L, Symbol.blank, R⟩⟩) := by
  refine ⟨HaltState.reject, ?_⟩
  match q with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨n + 3, h⟩ => exact absurd h (by omega)

/-- **Totality (existential form).** From any running config the scanner halts within
    `|R| + 2` steps, where `R` is the tape's right list. -/
theorem validateSD_halts_exists : ∀ (R L : List Symbol) (c : Symbol) (q : Fin 3),
    ∃ k, k ≤ R.length + 2 ∧
      Config.IsHalted (steps validateSD ⟨MachineState.running q, ⟨L, c, R⟩⟩ k)
  | [], L, c, q => by
      rcases validateSD_progress q L [] c with hhalt | ⟨q', hstep⟩
      · exact ⟨1, by omega, hhalt⟩
      · refine ⟨2, by omega, ?_⟩
        have h1 : steps validateSD ⟨MachineState.running q, ⟨L, c, []⟩⟩ 1
            = ⟨MachineState.running q', ⟨c :: L, Symbol.blank, []⟩⟩ := by
          show step validateSD ⟨MachineState.running q, ⟨L, c, []⟩⟩ = _
          rw [hstep]; rfl
        have h2 : steps validateSD ⟨MachineState.running q, ⟨L, c, []⟩⟩ 2
            = step validateSD ⟨MachineState.running q', ⟨c :: L, Symbol.blank, []⟩⟩ := by
          rw [show (2 : Nat) = 1 + 1 from rfl, steps_add, h1]; rfl
        rw [h2]
        exact validateSD_blank_halts q' (c :: L) []
  | r :: R', L, c, q => by
      rcases validateSD_progress q L (r :: R') c with hhalt | ⟨q', hstep⟩
      · exact ⟨1, by omega, hhalt⟩
      · obtain ⟨k, hk, hhalt⟩ := validateSD_halts_exists R' (c :: L) r q'
        refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
        rw [show k + 1 = 1 + k from by omega, steps_add]
        have h1 : steps validateSD ⟨MachineState.running q, ⟨L, c, r :: R'⟩⟩ 1
            = ⟨MachineState.running q', ⟨c :: L, r, R'⟩⟩ := by
          show step validateSD ⟨MachineState.running q, ⟨L, c, r :: R'⟩⟩ = _
          rw [hstep]; rfl
        rw [h1]
        exact hhalt

/-- **Totality.** `validateSD` halts on EVERY input within `|input| + 2` steps. This is
    the fact that lets `seq validateSD verifier` be poly-time on all inputs (the verifier
    itself loops on malformed inputs). -/
theorem validateSD_haltsIn (input : BitString) :
    haltsIn validateSD input (input.length + 2) := by
  unfold haltsIn initConfig
  cases input with
  | nil =>
      obtain ⟨k, hk, hh⟩ := validateSD_halts_exists [] [] Symbol.blank validateSD.start
      exact isHalted_steps_mono (by simpa using hk) hh
  | cons b bs =>
      obtain ⟨k, hk, hh⟩ :=
        validateSD_halts_exists (bs.map bitToSymbol) [] (bitToSymbol b) validateSD.start
      refine isHalted_steps_mono ?_ hh
      simp only [List.length_cons, List.length_map] at hk ⊢
      omega

-- ============================================================================
-- `validateSD` accepts valid `encodeSD` encodings
-- ============================================================================

/-- Two steps consume one `[sb, sb]` data pair (state `0` → `0`, head advances by 2). -/
theorem validateSD_pair (b : Bit) (L : List Symbol) (z0 : Symbol) (Z' : List Symbol) :
    steps validateSD ⟨MachineState.running ⟨0, by omega⟩,
        ⟨L, bitToSymbol b, bitToSymbol b :: z0 :: Z'⟩⟩ 2
      = ⟨MachineState.running ⟨0, by omega⟩,
          ⟨bitToSymbol b :: bitToSymbol b :: L, z0, Z'⟩⟩ := by
  cases b <;> rfl

/-- **The validator scans a doubled-input prefix and accepts at the separator.** From
    state `0` on a tape whose forward content is `(dbl x).map ++ zero :: one :: rest`,
    `validateSD` reaches `halted accept` with the head on the separator's `one`. -/
theorem validateSD_scan (x : BitString) : ∀ (L rest : List Symbol) (h : Symbol) (t : List Symbol),
    h :: t = (dbl x).map bitToSymbol ++ Symbol.zero :: Symbol.one :: rest →
    ∃ k, steps validateSD ⟨MachineState.running ⟨0, by omega⟩, ⟨L, h, t⟩⟩ k
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.zero :: ((dbl x).map bitToSymbol).reverse ++ L, Symbol.one, rest⟩⟩ := by
  induction x with
  | nil =>
      intro L rest h t hc
      simp only [dbl, List.map_nil, List.nil_append] at hc
      obtain ⟨rfl, rfl⟩ := List.cons.inj hc
      exact ⟨2, by simp only [dbl, List.map_nil, List.reverse_nil]; rfl⟩
  | cons b bs ih =>
      intro L rest h t hc
      simp only [dbl, List.map_cons, List.cons_append] at hc
      obtain ⟨rfl, rfl⟩ := List.cons.inj hc
      -- the inner content list is nonempty
      obtain ⟨z0, Z', hZ⟩ : ∃ z0 Z',
          (dbl bs).map bitToSymbol ++ Symbol.zero :: Symbol.one :: rest = z0 :: Z' := by
        cases (dbl bs).map bitToSymbol with
        | nil => exact ⟨_, _, rfl⟩
        | cons a as => exact ⟨_, _, rfl⟩
      obtain ⟨k, hk⟩ := ih (bitToSymbol b :: bitToSymbol b :: L) rest z0 Z' hZ.symm
      refine ⟨2 + k, ?_⟩
      rw [steps_add, hZ, validateSD_pair b L z0 Z', hk]
      simp only [dbl, List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]

-- ============================================================================
-- Accept-characterisation: `validateSD` accepts ONLY valid encodings
-- (needed for poly-time: accept ⇒ input valid ⇒ verifierRT2 terminates)
-- ============================================================================

/-- A run that is running before step `j` and rejecting at step `j` never accepts. -/
theorem validateSD_no_accept_of_reject_step (config : Config 3) (j : Nat)
    (hrun : ∀ i < j, ∃ q, (steps validateSD config i).state = MachineState.running q)
    (hrej : (steps validateSD config j).state = MachineState.halted HaltState.reject) :
    ∀ k, (steps validateSD config k).state ≠ MachineState.halted HaltState.accept := by
  intro k h
  rcases Nat.lt_or_ge k j with hk | hk
  · obtain ⟨q, hq⟩ := hrun k hk; rw [hq] at h; exact MachineState.noConfusion h
  · obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
    rw [steps_add, steps_fixed_of_halted ⟨HaltState.reject, hrej⟩ d, hrej] at h
    injection h with h'; exact absurd h' (by decide)

/-- One step from a `blank`-reading running state halt-rejects. -/
theorem validateSD_blank_step_reject (q : Fin 3) (L R : List Symbol) :
    (step validateSD ⟨MachineState.running q, ⟨L, Symbol.blank, R⟩⟩).state
      = MachineState.halted HaltState.reject := by
  match q with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨m + 3, hm⟩ => exact absurd hm (by omega)

/-- A `blank`-reading running config never accepts. -/
theorem validateSD_blank_no_accept (q : Fin 3) (L R : List Symbol) :
    ∀ k, (steps validateSD ⟨MachineState.running q, ⟨L, Symbol.blank, R⟩⟩ k).state
      ≠ MachineState.halted HaltState.accept := by
  refine validateSD_no_accept_of_reject_step _ 1 (fun i hi => ?_) ?_
  · obtain rfl : i = 0 := by omega
    exact ⟨q, rfl⟩
  · show (step validateSD ⟨MachineState.running q, ⟨L, Symbol.blank, R⟩⟩).state = _
    exact validateSD_blank_step_reject q L R

/-- The config built from a bit list (the head over the first bit, blanks past the end). -/
def tapeOfBits (L : List Symbol) : BitString → Tape
  | []      => ⟨L, Symbol.blank, []⟩
  | b :: bs => ⟨L, bitToSymbol b, bs.map bitToSymbol⟩

/-- Two steps over an equal-bit pair (`00`/`11`), threaded through `tapeOfBits`. -/
theorem tapeOfBits_pair (a : Bit) (L : List Symbol) (rest : BitString) :
    ((⟨L, bitToSymbol a, bitToSymbol a :: rest.map bitToSymbol⟩ : Tape).moveRight).moveRight
      = tapeOfBits (bitToSymbol a :: bitToSymbol a :: L) rest := by
  cases rest <;> rfl

/-- `validateSD` from state 0 takes 2 steps over an equal-bit pair. -/
theorem validateSD_pair_gen (a : Bit) (L R : List Symbol) :
    steps validateSD ⟨MachineState.running ⟨0, by omega⟩, ⟨L, bitToSymbol a, bitToSymbol a :: R⟩⟩ 2
      = ⟨MachineState.running ⟨0, by omega⟩,
          ((⟨L, bitToSymbol a, bitToSymbol a :: R⟩ : Tape).moveRight).moveRight⟩ := by
  cases a <;> rfl

/-- **Accept-characterisation.** If `validateSD` accepts on `tapeOfBits L inp`, then `inp`
    is a valid encoding `encodeSD x cert`. (So `validateSD` accepts *only* well-formed
    inputs — the key fact letting the front-end guarantee the verifier never runs on a
    malformed tape.) -/
theorem validateSD_accept_bits : (inp : BitString) → (L : List Symbol) → (k : Nat) →
    (steps validateSD ⟨MachineState.running ⟨0, by omega⟩, tapeOfBits L inp⟩ k).state
      = MachineState.halted HaltState.accept →
    ∃ x cert, inp = encodeSD x cert
  | [], L, k, hacc => by
      exact absurd hacc (validateSD_blank_no_accept _ L [] k)
  | [a], L, k, hacc => by
      -- one step → blank config in state 1/2 → never accepts
      refine absurd hacc (validateSD_no_accept_of_reject_step _ 2 (fun i hi => ?_) ?_ k)
      · match i, hi with
        | 0, _ => exact ⟨_, rfl⟩
        | 1, _ => cases a <;> exact ⟨_, rfl⟩
        | n + 2, h => exact absurd h (by omega)
      · cases a <;> rfl
  | a :: b :: rest, L, k, hacc => by
      cases a <;> cases b
      -- false,false : 00 data pair → recurse
      · rcases Nat.lt_or_ge k 2 with hk | hk
        · match k, hk with
          | 0, _ => exact absurd hacc (by intro h; exact MachineState.noConfusion h)
          | 1, _ => exact absurd hacc (by intro h; exact MachineState.noConfusion h)
          | n + 2, h => exact absurd h (by omega)
        · obtain ⟨d, rfl⟩ : ∃ d, k = 2 + d := ⟨k - 2, by omega⟩
          rw [steps_add,
              show tapeOfBits L (false :: false :: rest)
                = ⟨L, bitToSymbol false, bitToSymbol false :: rest.map bitToSymbol⟩ from rfl,
              validateSD_pair_gen false L (rest.map bitToSymbol),
              tapeOfBits_pair false L rest] at hacc
          obtain ⟨x', cert, hx⟩ := validateSD_accept_bits rest
            (bitToSymbol false :: bitToSymbol false :: L) d hacc
          exact ⟨false :: x', cert, by
            rw [show encodeSD (false :: x') cert = false :: false :: encodeSD x' cert from rfl, ← hx]⟩
      -- false,true : 01 separator → accept; inp = encodeSD [] rest
      · exact ⟨[], rest, rfl⟩
      -- true,false : 10 → reject → never accepts
      · refine absurd hacc (validateSD_no_accept_of_reject_step _ 2 (fun i hi => ?_) ?_ k)
        · match i, hi with
          | 0, _ => exact ⟨_, rfl⟩
          | 1, _ => exact ⟨_, rfl⟩
          | n + 2, h => exact absurd h (by omega)
        · rfl
      -- true,true : 11 data pair → recurse
      · rcases Nat.lt_or_ge k 2 with hk | hk
        · match k, hk with
          | 0, _ => exact absurd hacc (by intro h; exact MachineState.noConfusion h)
          | 1, _ => exact absurd hacc (by intro h; exact MachineState.noConfusion h)
          | n + 2, h => exact absurd h (by omega)
        · obtain ⟨d, rfl⟩ : ∃ d, k = 2 + d := ⟨k - 2, by omega⟩
          rw [steps_add,
              show tapeOfBits L (true :: true :: rest)
                = ⟨L, bitToSymbol true, bitToSymbol true :: rest.map bitToSymbol⟩ from rfl,
              validateSD_pair_gen true L (rest.map bitToSymbol),
              tapeOfBits_pair true L rest] at hacc
          obtain ⟨x', cert, hx⟩ := validateSD_accept_bits rest
            (bitToSymbol true :: bitToSymbol true :: L) d hacc
          exact ⟨true :: x', cert, by
            rw [show encodeSD (true :: x') cert = true :: true :: encodeSD x' cert from rfl, ← hx]⟩
  termination_by inp => inp.length
  decreasing_by all_goals (simp only [List.length_cons]; omega)

/-- **`validateSD` accepts an input iff it is a valid encoding.** Acceptance-side: if the
    validator accepts `input`, then `input = encodeSD x cert` for some `x`, `cert`. -/
theorem validateSD_accept_valid (input : BitString) (hacc : accepts validateSD input) :
    ∃ x cert, input = encodeSD x cert := by
  obtain ⟨k, hk⟩ := hacc
  refine validateSD_accept_bits input [] k ?_
  show (steps validateSD ⟨MachineState.running ⟨0, by omega⟩, tapeOfBits [] input⟩ k).state
    = MachineState.halted HaltState.accept
  rw [show tapeOfBits [] input = initTape input from by cases input <;> rfl] at *
  exact hk

/-- **The validator accepts every valid encoding** `encodeSD x cert`. (So composing it
    in front of the verifier does not reject valid inputs — the iff is preserved.) -/
theorem validateSD_accepts_encodeSD (x cert : BitString) :
    accepts validateSD (encodeSD x cert) := by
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
  obtain ⟨k, hk⟩ := validateSD_scan x [] (cert.map bitToSymbol)
    (bitToSymbol a) (l'.map bitToSymbol) hcontent
  refine ⟨k, ?_⟩
  unfold initConfig
  rw [hal]
  show (steps validateSD ⟨MachineState.running ⟨0, by omega⟩,
      ⟨[], bitToSymbol a, l'.map bitToSymbol⟩⟩ k).state = MachineState.halted HaltState.accept
  rw [hk]

end PNP.Complexity
