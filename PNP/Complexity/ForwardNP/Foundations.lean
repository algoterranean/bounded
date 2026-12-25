import PNP.Complexity.ClassNP
import PNP.Complexity.Verifier

/-!
# Forward direction — Phase 01: Foundations (model & encoding decisions)

This file pins the definitional refinements that make a *provable* forward
direction `inNP → inNP_verifier`, resolving the two foundational obstructions
documented in `doc/plan/np_to_verifier/00_PLAN.md §2`:

- **O1** — the flat encoding `encode input cert := input ++ cert` has no
  recoverable input/cert boundary, so soundness of any verifier fails for
  adversarial certificates. **Fix D1:** a *self-delimiting* encoding `encodeSD`
  (double each input bit, then a `01` terminator, then the raw certificate) from
  which the verifier recovers `input` exactly, for *any* certificate suffix.

- **O2** — `NTM.transition : … → Prop` is an arbitrary relation carrying no
  decidability/finiteness witness, so an abstract `inNP` NTM need not be
  effectively simulable. **Fix D2:** an *effective* NTM `EffNTM` whose
  transitions are finite **choice lists** (data, not a Prop).

We follow **route R-dual** (`00_PLAN.md §3`): the existing `encode`, `inNP`,
`inNP_verifier`, `np_equiv`, `verifier_to_np` are left **untouched** (preserving
their axiom-free status), and the forward direction is delivered for the new,
self-contained notions `inNP_eff` / `inNP_verifier_sd`. The abstract
`np_to_verifier_principle` axiom is the *idealized* statement that the effective
version `inNP_eff_to_verifier_sd` (Phase 07) faithfully realizes.

This phase writes **no Turing machine** — only definitions, bridge lemmas, and
the route decision. Every later phase consumes these definitions.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

-- ============================================================================
-- Section 1: Decision D2 — the effective NTM model
-- ============================================================================

/-- An **effective NTM**: at each `(state, symbol)` the allowed moves are a
    *finite list* of transitions (data, not a `Prop` relation). The list may be
    empty (a dead configuration). This is the smallest refinement of `NTM` that
    lets a deterministic machine *enumerate/resolve* the choices — exactly what
    the verifier (Phases 03–07) needs, and what kills obstruction O2. -/
structure EffNTM (n : Nat) where
  choices : Fin n → Symbol → List (Transition n)
  start   : Fin n

namespace EffNTM

/-- The initial configuration for an input — same shape as `NTM.initConfig`. -/
def initConfig (M : EffNTM n) (input : BitString) : Config n :=
  { state := MachineState.running M.start, tape := initTape input }

/-- One-step nondeterministic transition over the **choice list**: in a running
    state `q`, the successor uses some `tr` that is a *member* of the finite list
    `M.choices q (read)`. Halted configurations are fixed points. -/
def stepRel (M : EffNTM n) (c c' : Config n) : Prop :=
  match c.state with
  | MachineState.halted _  => c' = c
  | MachineState.running q =>
      ∃ tr ∈ M.choices q c.tape.read,
        c' = { state := tr.nextState,
               tape  := applyMove (c.tape.write tr.write) tr.move }

/-- `c'` is reachable from `c` in exactly `k` effective steps. -/
def reachIn (M : EffNTM n) : Config n → Config n → Nat → Prop
  | c, c', 0     => c' = c
  | c, c', k + 1 => ∃ c'', reachIn M c c'' k ∧ stepRel M c'' c'

end EffNTM

/-- An effective NTM accepts an input if some path reaches an accepting halt. -/
def nAccepts_eff (M : EffNTM n) (input : BitString) : Prop :=
  ∃ k c, EffNTM.reachIn M (EffNTM.initConfig M input) c k ∧
         c.state = MachineState.halted HaltState.accept

/-- An effective NTM runs in polynomial time if every accepted input has some
    accepting path of polynomial length. -/
def nPolyTime_eff (M : EffNTM n) : Prop :=
  ∃ p : Polynomial,
    ∀ input, nAccepts_eff M input →
      ∃ k c, EffNTM.reachIn M (EffNTM.initConfig M input) c k ∧
             c.state = MachineState.halted HaltState.accept ∧
             k ≤ Polynomial.eval p input.length

/-- A language is in `NP_eff` if some polynomial-time *effective* NTM
    recognizes it. -/
def inNP_eff (L : Language) : Prop :=
  ∃ n, ∃ M : EffNTM n,
    (∀ input, nAccepts_eff M input ↔ L input) ∧
    nPolyTime_eff M

-- ----------------------------------------------------------------------------
-- 1a. Bridge `EffNTM ↔ NTM`
-- ----------------------------------------------------------------------------

/-- Forget the list structure: the relational NTM whose transition predicate is
    "list membership" in the choice list. -/
def EffNTM.toNTM (M : EffNTM n) : NTM n :=
  { transition := fun q s tr => tr ∈ M.choices q s,
    start      := M.start }

/-- The effective initial configuration is the relational one. -/
theorem EffNTM.initConfig_toNTM (M : EffNTM n) (input : BitString) :
    EffNTM.initConfig M input = NTM.initConfig (EffNTM.toNTM M) input := rfl

/-- The effective step relation is exactly the relational step relation of the
    forgetful `toNTM` (definitional: `∃ tr ∈ l, P` is `∃ tr, tr ∈ l ∧ P`). -/
theorem EffNTM.stepRel_iff (M : EffNTM n) (c c' : Config n) :
    EffNTM.stepRel M c c' ↔ NTM.stepRel (EffNTM.toNTM M) c c' := by
  unfold EffNTM.stepRel NTM.stepRel EffNTM.toNTM
  cases c.state with
  | halted _  => exact Iff.rfl
  | running q => exact Iff.rfl

/-- Reachability agrees across the bridge. -/
theorem EffNTM.reachIn_iff (M : EffNTM n) (c c' : Config n) :
    ∀ k, EffNTM.reachIn M c c' k ↔ NTM.reachIn (EffNTM.toNTM M) c c' k
  | 0     => Iff.rfl
  | k + 1 => by
      constructor
      · intro ⟨c'', hreach, hstep⟩
        exact ⟨c'', (EffNTM.reachIn_iff M c c'' k).mp hreach,
                (EffNTM.stepRel_iff M c'' c').mp hstep⟩
      · intro ⟨c'', hreach, hstep⟩
        exact ⟨c'', (EffNTM.reachIn_iff M c c'' k).mpr hreach,
                (EffNTM.stepRel_iff M c'' c').mpr hstep⟩

/-- Acceptance agrees across the bridge. -/
theorem nAccepts_eff_iff (M : EffNTM n) (input : BitString) :
    nAccepts_eff M input ↔ nAccepts (EffNTM.toNTM M) input := by
  unfold nAccepts_eff nAccepts
  constructor
  · intro ⟨k, c, hreach, hacc⟩
    exact ⟨k, c, (EffNTM.reachIn_iff M _ _ k).mp hreach, hacc⟩
  · intro ⟨k, c, hreach, hacc⟩
    exact ⟨k, c, (EffNTM.reachIn_iff M _ _ k).mpr hreach, hacc⟩

/-- The effective class is *contained in* the abstract one: a refinement is a
    restriction, as expected. (Documents the relationship; not used by the
    forward proof itself.) -/
theorem inNP_eff_subset_inNP {L : Language} (h : inNP_eff L) : inNP L := by
  obtain ⟨n, M, hrec, hpt⟩ := h
  refine ⟨n, EffNTM.toNTM M, ?_, ?_⟩
  · intro input
    rw [← nAccepts_eff_iff]; exact hrec input
  · obtain ⟨p, hp⟩ := hpt
    refine ⟨p, ?_⟩
    intro input hnacc
    have hnacc_eff : nAccepts_eff M input := (nAccepts_eff_iff M input).mpr hnacc
    obtain ⟨k, c, hreach, hacc, hk⟩ := hp input hnacc_eff
    exact ⟨k, c, (EffNTM.reachIn_iff M _ _ k).mp hreach, hacc, hk⟩

-- ----------------------------------------------------------------------------
-- 1a''. Bridge `inNP → inNP_eff` — the abstract class is contained in the
-- effective one too (so they coincide). KEY: `Transition n` is a FINITE type
-- (`MachineState n × Symbol × Direction`), so an arbitrary relational transition
-- picks out a finite subset, which IS a choice list. The list exists classically
-- (the relation carries no decidability witness ⇒ the `EffNTM` is noncomputable),
-- but that suffices for the existence statement `inNP_eff`. This dissolves the O2
-- obstruction: relational NP and effective NP are the same class.
-- ----------------------------------------------------------------------------

/-- Every machine state of `MachineState n`: the `n` running states plus the two halts. -/
def allMachineStates (n : Nat) : List (MachineState n) :=
  (List.finRange n).map MachineState.running
    ++ [MachineState.halted HaltState.accept, MachineState.halted HaltState.reject]

theorem mem_allMachineStates (ms : MachineState n) : ms ∈ allMachineStates n := by
  cases ms with
  | running q => exact List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩)
  | halted h => cases h <;> simp [allMachineStates]

/-- Every symbol. -/
def allSymbols : List Symbol := [Symbol.zero, Symbol.one, Symbol.blank, Symbol.mark]

theorem mem_allSymbols (s : Symbol) : s ∈ allSymbols := by cases s <;> simp [allSymbols]

/-- Every direction. -/
def allDirections : List Direction := [Direction.left, Direction.right, Direction.stay]

theorem mem_allDirections (d : Direction) : d ∈ allDirections := by cases d <;> simp [allDirections]

/-- A finite enumeration of EVERY transition (the type `Transition n` is finite). -/
def allTransitions (n : Nat) : List (Transition n) :=
  (allMachineStates n).flatMap (fun ns =>
    allSymbols.flatMap (fun w =>
      allDirections.map (fun m => ⟨ns, w, m⟩)))

theorem mem_allTransitions (tr : Transition n) : tr ∈ allTransitions n := by
  obtain ⟨ns, w, m⟩ := tr
  refine List.mem_flatMap.2 ⟨ns, mem_allMachineStates ns, ?_⟩
  refine List.mem_flatMap.2 ⟨w, mem_allSymbols w, ?_⟩
  exact List.mem_map.2 ⟨m, mem_allDirections m, rfl⟩

/-- A relational NTM as an effective one: the choice list at `(q, s)` is the
    finite transition enumeration filtered by the (classically decidable) relation.
    Noncomputable in general (the relation has no decidability witness), but the
    list exists because `Transition n` is finite. -/
noncomputable def NTM.toEffNTM (ntm : NTM n) : EffNTM n where
  choices := fun q s =>
    (allTransitions n).filter (fun tr => @decide (ntm.transition q s tr) (Classical.propDecidable _))
  start := ntm.start

/-- The constructed choice list contains exactly the related transitions. -/
theorem NTM.mem_toEffNTM_choices (ntm : NTM n) (q : Fin n) (s : Symbol) (tr : Transition n) :
    tr ∈ (NTM.toEffNTM ntm).choices q s ↔ ntm.transition q s tr := by
  unfold NTM.toEffNTM
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_allTransitions tr, h⟩⟩

-- Congruence: NTMs with pointwise-iff transitions (and equal start) have the same
-- step relation, reachability, acceptance, and polynomial-time behaviour.

theorem NTM.stepRel_congr {A B : NTM n}
    (htr : ∀ q s tr, A.transition q s tr ↔ B.transition q s tr) (c c' : Config n) :
    NTM.stepRel A c c' ↔ NTM.stepRel B c c' := by
  unfold NTM.stepRel
  cases c.state with
  | halted _ => exact Iff.rfl
  | running q =>
      constructor
      · rintro ⟨tr, ht, hc⟩; exact ⟨tr, (htr q c.tape.read tr).1 ht, hc⟩
      · rintro ⟨tr, ht, hc⟩; exact ⟨tr, (htr q c.tape.read tr).2 ht, hc⟩

theorem NTM.reachIn_congr {A B : NTM n}
    (htr : ∀ q s tr, A.transition q s tr ↔ B.transition q s tr) (c c' : Config n) :
    ∀ k, NTM.reachIn A c c' k ↔ NTM.reachIn B c c' k
  | 0     => Iff.rfl
  | k + 1 => by
      constructor
      · rintro ⟨c'', hr, hs⟩
        exact ⟨c'', (NTM.reachIn_congr htr c c'' k).1 hr, (NTM.stepRel_congr htr c'' c').1 hs⟩
      · rintro ⟨c'', hr, hs⟩
        exact ⟨c'', (NTM.reachIn_congr htr c c'' k).2 hr, (NTM.stepRel_congr htr c'' c').2 hs⟩

theorem nAccepts_congr {A B : NTM n} (hst : A.start = B.start)
    (htr : ∀ q s tr, A.transition q s tr ↔ B.transition q s tr) (input : BitString) :
    nAccepts A input ↔ nAccepts B input := by
  unfold nAccepts NTM.initConfig
  rw [hst]
  constructor
  · rintro ⟨k, c, hr, ha⟩; exact ⟨k, c, (NTM.reachIn_congr htr _ _ k).1 hr, ha⟩
  · rintro ⟨k, c, hr, ha⟩; exact ⟨k, c, (NTM.reachIn_congr htr _ _ k).2 hr, ha⟩

theorem nPolyTime_congr {A B : NTM n} (hst : A.start = B.start)
    (htr : ∀ q s tr, A.transition q s tr ↔ B.transition q s tr) :
    nPolyTime A → nPolyTime B := by
  rintro ⟨p, hp⟩
  refine ⟨p, fun input hnacc => ?_⟩
  obtain ⟨k, c, hr, ha, hk⟩ := hp input ((nAccepts_congr hst htr input).2 hnacc)
  refine ⟨k, c, ?_, ha, hk⟩
  unfold NTM.initConfig at hr ⊢
  rw [hst] at hr
  exact (NTM.reachIn_congr htr _ _ k).1 hr

/-- `nPolyTime_eff` of an effective NTM matches `nPolyTime` of its forgetful relational NTM. -/
theorem nPolyTime_eff_iff (M : EffNTM n) : nPolyTime_eff M ↔ nPolyTime (EffNTM.toNTM M) := by
  unfold nPolyTime_eff nPolyTime
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun input hnacc => ?_⟩
    obtain ⟨k, c, hr, ha, hk⟩ := hp input ((nAccepts_eff_iff M input).2 hnacc)
    exact ⟨k, c, (EffNTM.reachIn_iff M _ _ k).1 hr, ha, hk⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, fun input hnacc => ?_⟩
    obtain ⟨k, c, hr, ha, hk⟩ := hp input ((nAccepts_eff_iff M input).1 hnacc)
    exact ⟨k, c, (EffNTM.reachIn_iff M _ _ k).2 hr, ha, hk⟩

/-- **`inNP → inNP_eff`** — the abstract NP class is contained in the effective one,
    so (with `inNP_eff_subset_inNP`) they COINCIDE. The relational transition is
    filtered out of the finite transition enumeration; the forgetful NTM of the
    resulting `EffNTM` has a pointwise-iff transition relation, so acceptance and
    polynomial time transfer. -/
theorem inNP_to_inNP_eff {L : Language} (h : inNP L) : inNP_eff L := by
  obtain ⟨n, ntm, hrec, hpt⟩ := h
  have htr : ∀ q s tr, (EffNTM.toNTM (NTM.toEffNTM ntm)).transition q s tr ↔ ntm.transition q s tr :=
    fun q s tr => NTM.mem_toEffNTM_choices ntm q s tr
  refine ⟨n, NTM.toEffNTM ntm, ?_, ?_⟩
  · intro input
    rw [nAccepts_eff_iff]
    exact (nAccepts_congr (A := EffNTM.toNTM (NTM.toEffNTM ntm)) (B := ntm) rfl htr input).trans
      (hrec input)
  · rw [nPolyTime_eff_iff]
    exact nPolyTime_congr (A := ntm) (B := EffNTM.toNTM (NTM.toEffNTM ntm)) rfl
      (fun q s tr => (htr q s tr).symm) hpt

/-- **`inNP ↔ inNP_eff`** — relational and effective NP coincide (the transition
    space is finite). -/
theorem inNP_iff_inNP_eff {L : Language} : inNP L ↔ inNP_eff L :=
  ⟨inNP_to_inNP_eff, inNP_eff_subset_inNP⟩

-- ----------------------------------------------------------------------------
-- 1b. The backward construction is already effective (stub for Phase 07)
-- ----------------------------------------------------------------------------

/-- A deterministic TM as a 1-choice `EffNTM` (singleton choice list). Used only
    by route R-dual's backward half (Phase 07); included here as it is a
    one-liner and documents that deterministic machines are effective. -/
def TM.toEffNTM (tm : TM n) : EffNTM n :=
  { choices := fun q s => [tm.transition q s],
    start   := tm.start }

-- ============================================================================
-- Section 2: Decision D1 — the self-delimiting encoding
-- ============================================================================

/-- Double each bit: `b ↦ [b, b]`. A doubled string contains only `00`/`11`
    adjacent pairs at even offsets — never the `01` terminator. -/
def dbl : BitString → BitString
  | []      => []
  | b :: bs => b :: b :: dbl bs

/-- `|dbl s| = 2 · |s|`. -/
theorem dbl_length (s : BitString) : (dbl s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
      show (b :: b :: dbl bs).length = 2 * (bs.length + 1)
      simp only [List.length_cons, ih]
      omega

/-- **Self-delimiting pair encoding:** doubled input, the terminator pair `01`
    (`false :: true`), then the raw certificate. The verifier reads
    `dbl input ++ "01"` left-to-right (prefix-free, unambiguous for *any* suffix
    `cert`), recovering `input` exactly — this is what kills obstruction O1. -/
def encodeSD (input cert : BitString) : BitString :=
  dbl input ++ (false :: true :: cert)

/-- Length of a self-delimiting encoding: `2·|input| + 2 + |cert|`. -/
theorem encodeSD_length (input cert : BitString) :
    (encodeSD input cert).length = 2 * input.length + 2 + cert.length := by
  unfold encodeSD
  rw [List.length_append, dbl_length]
  show 2 * input.length + (cert.length + 2) = 2 * input.length + 2 + cert.length
  omega

/-- **Parse a self-delimiting string.** Scan pairs left to right:
    a `00`/`11` pair emits a data bit and continues; the `01` pair stops with the
    rest as the certificate; anything else (`10`, odd length) → `none`. Total and
    computable — it anchors the on-tape decode gadget (Phase 03). -/
def parseSD : BitString → Option (BitString × BitString)
  | false :: true  :: rest => some ([], rest)                               -- terminator "01"
  | false :: false :: rest => (parseSD rest).map (fun p => (false :: p.1, p.2))
  | true  :: true  :: rest => (parseSD rest).map (fun p => (true  :: p.1, p.2))
  | _                      => none                                          -- "10", or length < 2

/-- **Round-trip:** `parseSD` recovers `(input, cert)` from `encodeSD input cert`
    exactly, regardless of `cert`. -/
theorem decode_encodeSD (input cert : BitString) :
    parseSD (encodeSD input cert) = some (input, cert) := by
  induction input with
  | nil =>
      -- encodeSD [] cert = false :: true :: cert
      show parseSD (false :: true :: cert) = some ([], cert)
      rfl
  | cons b bs ih =>
      -- encodeSD (b::bs) cert = b :: b :: (dbl bs ++ false::true::cert)
      --                       = b :: b :: encodeSD bs cert
      have hunfold : encodeSD (b :: bs) cert
          = b :: b :: encodeSD bs cert := rfl
      rw [hunfold]
      cases b with
      | false =>
          show parseSD (false :: false :: encodeSD bs cert)
              = some (false :: bs, cert)
          show (parseSD (encodeSD bs cert)).map (fun p => (false :: p.1, p.2))
              = some (false :: bs, cert)
          rw [ih]; rfl
      | true =>
          show parseSD (true :: true :: encodeSD bs cert)
              = some (true :: bs, cert)
          show (parseSD (encodeSD bs cert)).map (fun p => (true :: p.1, p.2))
              = some (true :: bs, cert)
          rw [ih]; rfl

/-- **Robustness (kills O1's soundness gap):** `parseSD` recovers `input` exactly
    from `encodeSD input cert`, regardless of the certificate. -/
theorem parseSD_input_eq (input cert : BitString) :
    (parseSD (encodeSD input cert)).map Prod.fst = some input := by
  rw [decode_encodeSD]; rfl

-- ============================================================================
-- Section 3: The self-delimiting verifier-based NP
-- ============================================================================

/-- `L ∈ NP_verifier_sd`: a polynomial-time verifier and a polynomial certificate
    bound such that `x ∈ L` iff some short certificate makes the verifier accept
    the **self-delimiting** encoding `encodeSD x cert`. -/
def inNP_verifier_sd (L : Language) : Prop :=
  ∃ n, ∃ tm : TM n, ∃ p : Polynomial,
    polyTime tm ∧
    ∀ input, L input ↔
      ∃ cert : BitString,
        cert.length ≤ Polynomial.eval p input.length ∧
        accepts tm (encodeSD input cert)

-- ============================================================================
-- Section 4: The forward-direction contract (pinned; proved in Phase 07)
-- ============================================================================

/- **Contract for Phases 02–07.** The forward goal
   `theorem inNP_eff_to_verifier_sd {L : Language} (h : inNP_eff L) :
       inNP_verifier_sd L`
   type-checks against the definitions above; it is proved in Phase 07 (kept out
   of this file so no `sorry` is committed). -/

end PNP.Complexity
