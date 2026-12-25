import PNP.Complexity.ForwardNP.CertFormat

/-!
# Executable bounded nondeterministic acceptance

This is the semantic core of universal bounded NP acceptance. Finite transition
lists are executed by exhaustive search, and the Boolean result is proved
equivalent to the existing relational semantics. The search can be exponential;
we do not assert a polynomial-time deterministic decider or NP-completeness.
Machine/input/time serialization and a polynomial-time universal verifier remain
separate construction obligations.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

namespace EffNTM

/-- Enumerate actual successors. A dead running state has no successors;
    a halted state has itself as its sole successor. -/
def successors (M : EffNTM n) (c : Config n) : List (Config n) :=
  match c.state with
  | .halted _ => [c]
  | .running q => (M.choices q c.tape.read).map fun tr =>
      { state := tr.nextState, tape := applyMove (c.tape.write tr.write) tr.move }

theorem mem_successors (M : EffNTM n) (c d : Config n) :
    d ∈ successors M c ↔ stepRel M c d := by
  unfold successors stepRel
  cases c.state <;> simp [List.mem_map, eq_comm]

/-- The full frontier after exactly `fuel` steps. Repeated configurations are
    retained: correctness needs neither equality testing nor deduplication. -/
def frontier (M : EffNTM n) (c : Config n) : Nat → List (Config n)
  | 0 => [c]
  | fuel + 1 => (frontier M c fuel).flatMap (successors M)

theorem mem_frontier (M : EffNTM n) (c d : Config n) (fuel : Nat) :
    d ∈ frontier M c fuel ↔ reachIn M c d fuel := by
  induction fuel generalizing d with
  | zero => simp [frontier, reachIn]
  | succ fuel ih =>
      simp only [frontier, List.mem_flatMap, mem_successors, reachIn]
      constructor
      · rintro ⟨e, he, hd⟩
        exact ⟨e, (ih e).mp he, hd⟩
      · rintro ⟨e, he, hd⟩
        exact ⟨e, (ih e).mpr he, hd⟩

private theorem isAccept_eq_true (s : MachineState n) :
    s.isAccept = true ↔ s = .halted .accept := by
  cases s with
  | running _ => simp [MachineState.isAccept]
  | halted h => cases h <;> simp [MachineState.isAccept]

/-- A computable Boolean decision, with no classical decidability oracle. -/
def acceptsWithin (M : EffNTM n) (input : BitString) (fuel : Nat) : Bool :=
  (frontier M (initConfig M input) fuel).any fun c => c.state.isAccept

theorem acceptsWithin_iff_exact (M : EffNTM n) (input : BitString) (fuel : Nat) :
    acceptsWithin M input fuel = true ↔
      ∃ c, reachIn M (initConfig M input) c fuel ∧ c.state = .halted .accept := by
  simp only [acceptsWithin, List.any_eq_true, mem_frontier, isAccept_eq_true]

/-- The relational halt convention permits padding an accepting computation. -/
theorem reachIn_pad_halted (M : EffNTM n) {c d : Config n} {k : Nat}
    (hreach : reachIn M c d k) {hs : HaltState} (hhalt : d.state = .halted hs)
    (extra : Nat) : reachIn M c d (k + extra) := by
  induction extra with
  | zero => exact hreach
  | succ extra ih =>
      refine ⟨d, ih, ?_⟩
      simp [stepRel, hhalt]

theorem acceptsWithin_iff_bounded (M : EffNTM n) (input : BitString) (fuel : Nat) :
    acceptsWithin M input fuel = true ↔
      ∃ k, k ≤ fuel ∧ ∃ c, reachIn M (initConfig M input) c k ∧
        c.state = .halted .accept := by
  rw [acceptsWithin_iff_exact]
  constructor
  · rintro ⟨c, hc, ha⟩
    exact ⟨fuel, Nat.le_refl _, c, hc, ha⟩
  · rintro ⟨k, hk, c, hc, ha⟩
    refine ⟨c, ?_, ha⟩
    have h := reachIn_pad_halted M hc ha (fuel - k)
    simpa [Nat.add_sub_of_le hk] using h

theorem acceptsWithin_mono (M : EffNTM n) (input : BitString) {s t : Nat}
    (hst : s ≤ t) (h : acceptsWithin M input s = true) :
    acceptsWithin M input t = true := by
  obtain ⟨k, hk, c, hc, ha⟩ := (acceptsWithin_iff_bounded M input s).mp h
  exact (acceptsWithin_iff_bounded M input t).mpr
    ⟨k, Nat.le_trans hk hst, c, hc, ha⟩

theorem exists_acceptsWithin_iff (M : EffNTM n) (input : BitString) :
    (∃ fuel, acceptsWithin M input fuel = true) ↔ nAccepts_eff M input := by
  simp only [acceptsWithin_iff_exact, nAccepts_eff]

/-- Strengthen the existing replay theorem with the exact certificate step
    count. Halt padding is valid; invalid choice indices cannot lead to accept. -/
theorem runChoices_reachIn_length (M : EffNTM n) (cs : ChoiceSeq) (c : Config n)
    (hacc : (runChoices M c cs).state = .halted .accept) :
    reachIn M c (runChoices M c cs) cs.length := by
  induction cs generalizing c with
  | nil => rfl
  | cons i cs ih =>
      rw [runChoices_cons] at hacc ⊢
      cases hs : c.state with
      | halted h =>
          rw [choiceStep_halted M c i hs] at hacc ⊢
          exact reachIn_prepend M (by simp [stepRel, hs]) (ih c hacc)
      | running q =>
          cases hi : (M.choices q c.tape.read)[i]? with
          | none =>
              rw [choiceStep_running_none M c i hs hi,
                runChoices_halted M _ cs (hs := .reject) rfl] at hacc
              cases hacc
          | some tr =>
              rw [choiceStep_running_some M c i hs hi] at hacc ⊢
              apply reachIn_prepend M (c' :=
                {state := tr.nextState, tape := applyMove (c.tape.write tr.write) tr.move})
              · simp only [stepRel, hs]
                exact ⟨tr, List.mem_of_getElem? hi, rfl⟩
              · exact ih _ hacc

end EffNTM

/-- Every existing NP language has one fixed effective machine and polynomial
    whose executable bounded-acceptance test decides membership extensionally.
    This does not bound the deterministic search's runtime. -/
theorem inNP_has_bounded_test {L : Language} (h : inNP L) :
    ∃ n, ∃ M : EffNTM n, ∃ p : Polynomial, ∀ input,
      M.acceptsWithin input (Polynomial.eval p input.length) = true ↔ L input := by
  obtain ⟨n, M, hrec, p, hp⟩ := inNP_iff_inNP_eff.mp h
  refine ⟨n, M, p, ?_⟩
  intro input
  constructor
  · intro htest
    exact (hrec input).mp ((M.exists_acceptsWithin_iff input).mp ⟨_, htest⟩)
  · intro hL
    obtain ⟨k, c, hc, ha, hk⟩ := hp input ((hrec input).mpr hL)
    exact (M.acceptsWithin_iff_bounded input _).mpr ⟨k, hk, c, hc, ha⟩

end PNP.Complexity
