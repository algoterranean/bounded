import PNP.Complexity.ForwardNP.Foundations

/-!
# Forward direction — Phase 02: Certificate format (choice sequences ↔ paths)

The certificate the verifier checks is the NTM's **nondeterministic choice
sequence**: at each step, *which element* of the finite choice list
`M.choices q s` was taken. This file pins that representation and proves the
Lean-level correspondence

    `∃ short accepting choice sequence`  ↔  `nAccepts_eff M input`

together with the certificate codec (a self-delimiting unary code) and its
round-trip / length lemmas. No Turing machine appears here — this is pure
`EffNTM` run semantics, the semantic contract Phases 04–07 must realize.

Depends on Phase 01 (`EffNTM`, `encodeSD`, `nAccepts_eff`, `nPolyTime_eff`).
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

-- ============================================================================
-- Section 0: Small list-indexing helpers (no Mathlib)
-- ============================================================================

/-- `l[i]? = some a` implies `a` is a member of `l`. -/
private theorem getElem?_mem {α : Type _} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : a ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x t ih =>
      cases i with
      | zero =>
          rw [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h; exact List.mem_cons_self ..
      | succ j =>
          rw [List.getElem?_cons_succ] at h
          exact List.mem_cons_of_mem _ (ih h)

/-- Membership gives some index whose `getElem?` recovers the element. -/
private theorem mem_imp_getElem? {α : Type _} {l : List α} {a : α}
    (h : a ∈ l) : ∃ i : Nat, l[i]? = some a := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
      rcases List.mem_cons.1 h with rfl | htl
      · exact ⟨0, by simp⟩
      · obtain ⟨i, hi⟩ := ih htl
        exact ⟨i + 1, by rw [List.getElem?_cons_succ]; exact hi⟩

/-- `l[i]? = some a` implies `i` is in range. -/
private theorem getElem?_lt {α : Type _} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons x t ih =>
      cases i with
      | zero => simp
      | succ j =>
          rw [List.getElem?_cons_succ] at h
          have := ih h
          simp only [List.length_cons]; omega

-- ============================================================================
-- Section 1: The choice sequence and its deterministic replay
-- ============================================================================

/-- A certificate, abstractly: at each step, the *index* into the choice list. -/
abbrev ChoiceSeq := List Nat

namespace EffNTM

/-- One replay step following a single choice index. A halted config is a fixed
    point; an **out-of-range index goes to `halted reject`** (so once stopped,
    stays stopped — this makes `runChoices` clean and matches the verifier's
    reject-on-bad-cert behaviour). -/
def choiceStep (M : EffNTM n) (c : Config n) (i : Nat) : Config n :=
  match c.state with
  | MachineState.halted _  => c
  | MachineState.running q =>
      match (M.choices q c.tape.read)[i]? with
      | none    => { state := MachineState.halted HaltState.reject, tape := c.tape }
      | some tr => { state := tr.nextState,
                     tape  := applyMove (c.tape.write tr.write) tr.move }

/-- `choiceStep` on a halted config is the identity. -/
theorem choiceStep_halted (M : EffNTM n) (c : Config n) (i : Nat) {hs : HaltState}
    (h : c.state = MachineState.halted hs) : choiceStep M c i = c := by
  simp only [choiceStep, h]

/-- `choiceStep` on a running config with an out-of-range index rejects. -/
theorem choiceStep_running_none (M : EffNTM n) (c : Config n) (i : Nat) {q : Fin n}
    (hq : c.state = MachineState.running q)
    (hidx : (M.choices q c.tape.read)[i]? = none) :
    choiceStep M c i = { state := MachineState.halted HaltState.reject, tape := c.tape } := by
  simp only [choiceStep, hq, hidx]

/-- `choiceStep` on a running config with a valid index applies that transition. -/
theorem choiceStep_running_some (M : EffNTM n) (c : Config n) (i : Nat) {q : Fin n}
    {tr : Transition n} (hq : c.state = MachineState.running q)
    (hidx : (M.choices q c.tape.read)[i]? = some tr) :
    choiceStep M c i =
      { state := tr.nextState, tape := applyMove (c.tape.write tr.write) tr.move } := by
  simp only [choiceStep, hq, hidx]

/-- Deterministically **replay** a choice sequence by folding `choiceStep`. -/
def runChoices (M : EffNTM n) : Config n → ChoiceSeq → Config n
  | c, []      => c
  | c, i :: is => runChoices M (choiceStep M c i) is

@[simp] theorem runChoices_nil (M : EffNTM n) (c : Config n) :
    runChoices M c [] = c := rfl

@[simp] theorem runChoices_cons (M : EffNTM n) (c : Config n) (i : Nat) (is : ChoiceSeq) :
    runChoices M c (i :: is) = runChoices M (choiceStep M c i) is := rfl

/-- A halted configuration is a fixed point of `runChoices`. -/
theorem runChoices_halted (M : EffNTM n) (c : Config n) (cs : ChoiceSeq)
    {hs : HaltState} (h : c.state = MachineState.halted hs) :
    runChoices M c cs = c := by
  induction cs generalizing c with
  | nil => rfl
  | cons i is ih =>
      rw [runChoices_cons, choiceStep_halted M c i h]
      exact ih c h

/-- **Append:** replaying `cs ++ ds` is replaying `ds` from where `cs` left off. -/
theorem runChoices_append (M : EffNTM n) (cs ds : ChoiceSeq) (c : Config n) :
    runChoices M c (cs ++ ds) = runChoices M (runChoices M c cs) ds := by
  induction cs generalizing c with
  | nil => rfl
  | cons i cs ih =>
      rw [List.cons_append, runChoices_cons, runChoices_cons, ih (choiceStep M c i)]

end EffNTM

-- ============================================================================
-- Section 2: `runChoices` ↔ `reachIn`
-- ============================================================================

namespace EffNTM

/-- Prepend a step to a reachability chain. -/
theorem reachIn_prepend (M : EffNTM n) {c c' : Config n} (hstep : stepRel M c c') :
    ∀ {X : Config n} {k : Nat}, reachIn M c' X k → reachIn M c X (k + 1)
  | X, 0,     h => ⟨c, rfl, by rw [show X = c' from h]; exact hstep⟩
  | X, k + 1, h => by
      obtain ⟨Y, hY, hYX⟩ := h
      exact ⟨Y, reachIn_prepend M hstep hY, hYX⟩

/-- `MachineState.halted reject ≠ halted accept` (no `DecidableEq` on `MachineState`). -/
private theorem reject_ne_accept :
    (MachineState.halted HaltState.reject : MachineState n)
      ≠ MachineState.halted HaltState.accept := by
  intro h; injection h with h'; exact absurd h' (by decide)

/-- If replay of `cs` from `c` ends accepting, that accepting config is reachable
    from `c`. (The reject-on-bad-index branch can't yield accept.) -/
theorem runChoices_reaches_of_accept (M : EffNTM n) (cs : ChoiceSeq) :
    ∀ (c : Config n),
      (runChoices M c cs).state = MachineState.halted HaltState.accept →
      ∃ k, reachIn M c (runChoices M c cs) k := by
  induction cs with
  | nil => intro c _; exact ⟨0, rfl⟩
  | cons i is ih =>
      intro c hacc
      rw [runChoices_cons] at hacc ⊢
      cases hstate : c.state with
      | halted hs =>
          rw [choiceStep_halted M c i hstate] at hacc ⊢
          exact ih c hacc
      | running q =>
          cases hidx : (M.choices q c.tape.read)[i]? with
          | none =>
              rw [choiceStep_running_none M c i hstate hidx] at hacc
              rw [runChoices_halted M _ is (hs := HaltState.reject) rfl] at hacc
              exact absurd hacc reject_ne_accept
          | some tr =>
              rw [choiceStep_running_some M c i hstate hidx] at hacc ⊢
              obtain ⟨k, hk⟩ := ih _ hacc
              have hstep : stepRel M c
                  { state := tr.nextState,
                    tape  := applyMove (c.tape.write tr.write) tr.move } := by
                unfold stepRel; rw [hstate]
                exact ⟨tr, getElem?_mem hidx, rfl⟩
              exact ⟨k + 1, reachIn_prepend M hstep hk⟩

/-- A reachability chain of length `k` is realized by some choice sequence of
    length `≤ k` whose indices are bounded by `F` (any uniform bound on choice
    lists). Threading `F` lets Phase 07 bound the certificate's bit-length. -/
theorem reach_imp_runChoices (M : EffNTM n) (F : Nat)
    (hF : ∀ (q : Fin n) (s : Symbol), (M.choices q s).length ≤ F) :
    ∀ (k : Nat) (c X : Config n), reachIn M c X k →
      ∃ cs : ChoiceSeq, runChoices M c cs = X ∧ cs.length ≤ k ∧ (∀ i ∈ cs, i < F) := by
  intro k
  induction k with
  | zero =>
      intro c X h
      exact ⟨[], by rw [runChoices_nil]; exact (show X = c from h).symm, Nat.le_refl 0, by simp⟩
  | succ k ih =>
      intro c X h
      obtain ⟨c'', hreach, hstep⟩ := h
      obtain ⟨cs, hcs, hlen, hbnd⟩ := ih c c'' hreach
      unfold stepRel at hstep
      cases hstate : c''.state with
      | halted hs =>
          rw [hstate] at hstep
          refine ⟨cs, ?_, Nat.le_trans hlen (Nat.le_succ k), hbnd⟩
          rw [hcs]; exact hstep.symm
      | running q =>
          rw [hstate] at hstep
          obtain ⟨tr, htr_mem, hX⟩ := hstep
          obtain ⟨i, hi⟩ := mem_imp_getElem? htr_mem
          refine ⟨cs ++ [i], ?_, ?_, ?_⟩
          · rw [runChoices_append, hcs, runChoices_cons,
                choiceStep_running_some M c'' i hstate hi, runChoices_nil]
            exact hX.symm
          · rw [List.length_append, List.length_cons, List.length_nil]; omega
          · intro j hj
            simp only [List.mem_append, List.mem_singleton] at hj
            rcases hj with hjcs | hjeq
            · exact hbnd j hjcs
            · subst hjeq
              exact Nat.lt_of_lt_of_le (getElem?_lt hi) (hF q (c''.tape.read))

end EffNTM

-- ============================================================================
-- Section 3: Fanout (uniform constant bound on choice indices)
-- ============================================================================

namespace EffNTM

/-- `x ∈ l ⇒ x ≤ foldr max 0 l`. -/
private theorem le_foldr_max : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | [],     x, h => by simp at h
  | a :: t, x, h => by
      rcases List.mem_cons.1 h with rfl | htl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max htl) (Nat.le_max_right _ _)

/-- The **fanout**: a uniform constant bounding every choice-list length, built
    as the max over the finitely many `(state, symbol)` pairs. -/
def fanout (M : EffNTM n) : Nat :=
  ((List.finRange n).flatMap (fun q =>
    [Symbol.zero, Symbol.one, Symbol.blank, Symbol.mark].map
      (fun s => (M.choices q s).length))).foldr max 0

/-- Every choice list is bounded by the fanout. -/
theorem choices_length_le (M : EffNTM n) (q : Fin n) (s : Symbol) :
    (M.choices q s).length ≤ M.fanout := by
  apply le_foldr_max
  rw [List.mem_flatMap]
  refine ⟨q, List.mem_finRange q, ?_⟩
  rw [List.mem_map]
  exact ⟨s, by cases s <;> simp, rfl⟩

end EffNTM

-- ============================================================================
-- Section 4: The core correspondence
-- ============================================================================

/-- **Core correspondence:** an accepting choice sequence on `input` exists iff
    the effective NTM accepts `input`. -/
theorem runChoices_accept_iff_reach (M : EffNTM n) (input : BitString) :
    (∃ cs : ChoiceSeq,
        (EffNTM.runChoices M (EffNTM.initConfig M input) cs).state
          = MachineState.halted HaltState.accept)
      ↔ nAccepts_eff M input := by
  constructor
  · rintro ⟨cs, hacc⟩
    obtain ⟨k, hk⟩ :=
      EffNTM.runChoices_reaches_of_accept M cs (EffNTM.initConfig M input) hacc
    exact ⟨k, _, hk, hacc⟩
  · rintro ⟨k, c, hreach, hacc⟩
    obtain ⟨cs, hcs, _, _⟩ :=
      EffNTM.reach_imp_runChoices M M.fanout (EffNTM.choices_length_le M)
        k (EffNTM.initConfig M input) c hreach
    exact ⟨cs, by rw [hcs]; exact hacc⟩

/-- **Short accepting choice sequence:** a poly-time effective NTM has, on each
    accepted input, an accepting choice sequence of polynomially bounded length
    whose indices are all `< fanout`. -/
theorem accept_choiceSeq_short (M : EffNTM n) (hpt : nPolyTime_eff M) :
    ∃ p : Polynomial, ∀ input, nAccepts_eff M input →
      ∃ cs : ChoiceSeq,
        cs.length ≤ Polynomial.eval p input.length ∧
        (∀ i ∈ cs, i < M.fanout) ∧
        (EffNTM.runChoices M (EffNTM.initConfig M input) cs).state
          = MachineState.halted HaltState.accept := by
  obtain ⟨p, hp⟩ := hpt
  refine ⟨p, ?_⟩
  intro input hacc
  obtain ⟨k, c, hreach, hcacc, hk⟩ := hp input hacc
  obtain ⟨cs, hcs, hlen, hbnd⟩ :=
    EffNTM.reach_imp_runChoices M M.fanout (EffNTM.choices_length_le M)
      k (EffNTM.initConfig M input) c hreach
  exact ⟨cs, Nat.le_trans hlen hk, hbnd, by rw [hcs]; exact hcacc⟩

-- ============================================================================
-- Section 5: The certificate codec (self-delimiting unary)
-- ============================================================================

/-- Unary code of one index: `i` `true`s then a `false` terminator. -/
def encodeNat (i : Nat) : BitString := List.replicate i true ++ [false]

/-- Encode a choice sequence: concatenate the per-index unary codes. -/
def encodeChoiceSeq (cs : ChoiceSeq) : BitString := cs.flatMap encodeNat

/-- Decode: read maximal runs of `true`, each terminated by a `false`. -/
def decodeAux : BitString → Nat → ChoiceSeq
  | [],            _   => []
  | true  :: rest, acc => decodeAux rest (acc + 1)
  | false :: rest, acc => acc :: decodeAux rest 0

def decodeChoiceSeq (bits : BitString) : ChoiceSeq := decodeAux bits 0

/-- One unary block decodes to `acc + i`, leaving the rest. -/
private theorem decodeAux_block (i acc : Nat) (rest : BitString) :
    decodeAux (List.replicate i true ++ [false] ++ rest) acc
      = (acc + i) :: decodeAux rest 0 := by
  induction i generalizing acc with
  | zero =>
      show decodeAux (false :: rest) acc = (acc + 0) :: decodeAux rest 0
      rw [Nat.add_zero]
      rfl
  | succ i ih =>
      show decodeAux (true :: (List.replicate i true ++ [false] ++ rest)) acc
         = (acc + (i + 1)) :: decodeAux rest 0
      show decodeAux (List.replicate i true ++ [false] ++ rest) (acc + 1)
         = (acc + (i + 1)) :: decodeAux rest 0
      rw [ih (acc + 1)]
      have h : acc + 1 + i = acc + (i + 1) := by omega
      rw [h]

/-- **Round-trip:** decoding an encoded choice sequence recovers it. -/
theorem decode_encode_choiceSeq (cs : ChoiceSeq) :
    decodeChoiceSeq (encodeChoiceSeq cs) = cs := by
  induction cs with
  | nil => rfl
  | cons j js ih =>
      unfold decodeChoiceSeq encodeChoiceSeq
      rw [List.flatMap_cons]
      show decodeAux (encodeNat j ++ js.flatMap encodeNat) 0 = j :: js
      rw [show encodeNat j = List.replicate j true ++ [false] from rfl,
          decodeAux_block j 0, Nat.zero_add]
      show j :: decodeAux (js.flatMap encodeNat) 0 = j :: js
      have ihu : decodeAux (js.flatMap encodeNat) 0 = js := ih
      rw [ihu]

/-- **Certificate-length bound:** if every index is `≤ b`, the encoded length is
    `≤ (b+1)·|cs|` — linear, since the fanout makes `b` a constant. -/
theorem encodeChoiceSeq_length_le (cs : ChoiceSeq) (b : Nat)
    (hb : ∀ i ∈ cs, i ≤ b) :
    (encodeChoiceSeq cs).length ≤ (b + 1) * cs.length := by
  induction cs with
  | nil => simp [encodeChoiceSeq]
  | cons j js ih =>
      unfold encodeChoiceSeq
      rw [List.flatMap_cons, List.length_append]
      have hj : (encodeNat j).length = j + 1 := by
        unfold encodeNat
        rw [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      have hjb : (encodeNat j).length ≤ b + 1 := by
        rw [hj]; exact Nat.add_le_add_right (hb j (List.mem_cons_self ..)) 1
      have ihjs : (js.flatMap encodeNat).length ≤ (b + 1) * js.length := by
        have := ih (fun i hi => hb i (List.mem_cons_of_mem j hi))
        unfold encodeChoiceSeq at this; exact this
      rw [List.length_cons, Nat.mul_add, Nat.mul_one,
          Nat.add_comm ((b + 1) * js.length) (b + 1)]
      exact Nat.add_le_add hjb ihjs

-- ============================================================================
-- Section 6: The verifier acceptance contract (target for Phases 04–07)
-- ============================================================================

/-- **CONTRACT.** The compiled verifier accepts `encodeSD input cert` iff
    decoding `cert` as a choice sequence (truncated to the step budget) drives
    `ntm` from `initConfig input` to an accepting halt. Phases 04–05 realize this
    on a Turing machine; Phase 07 combines it with the §4 correspondence. -/
def verifierAcceptSpec (ntm : EffNTM n) (Bsteps : BitString → Nat)
    (input cert : BitString) : Prop :=
  (EffNTM.runChoices ntm (EffNTM.initConfig ntm input)
      ((decodeChoiceSeq cert).take (Bsteps input))).state
    = MachineState.halted HaltState.accept

/-- **Forward certificate is polynomially short.** A poly-time effective NTM has, on each
    accepted input, an accepting choice sequence `cs` (indices `< fanout`) whose *encoded*
    certificate `encodeChoiceSeq cs` has length `≤ q.eval |input|` for one fixed polynomial
    `q := (fanout+1) · p`. Combines `accept_choiceSeq_short` (`|cs| ≤ p.eval |input|`) with
    `encodeChoiceSeq_length_le` (`|encodeChoiceSeq cs| ≤ (fanout+1)·|cs|`). This is the cert
    poly-bound `inNP_verifier_sd` requires (Phase-07 packaging). -/
theorem forward_cert_short (M : EffNTM n) (hpt : nPolyTime_eff M) :
    ∃ q : Polynomial, ∀ input, nAccepts_eff M input →
      ∃ cs : ChoiceSeq,
        (encodeChoiceSeq cs).length ≤ Polynomial.eval q input.length ∧
        (∀ i ∈ cs, i < M.fanout) ∧
        (EffNTM.runChoices M (EffNTM.initConfig M input) cs).state
          = MachineState.halted HaltState.accept := by
  obtain ⟨p, hp⟩ := accept_choiceSeq_short M hpt
  refine ⟨Polynomial.scalarMul (M.fanout + 1) p, ?_⟩
  intro input hacc
  obtain ⟨cs, hlen, hbnd, hrun⟩ := hp input hacc
  refine ⟨cs, ?_, hbnd, hrun⟩
  rw [Polynomial.eval_scalarMul]
  calc (encodeChoiceSeq cs).length
      ≤ (M.fanout + 1) * cs.length :=
        encodeChoiceSeq_length_le cs M.fanout (fun i hi => Nat.le_of_lt (hbnd i hi))
    _ ≤ (M.fanout + 1) * Polynomial.eval p input.length :=
        Nat.mul_le_mul (Nat.le_refl _) hlen

end PNP.Complexity
