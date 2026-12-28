import Std

-- Abstract induction/threshold logic; actual code, record checks, and
-- complexity consequences are external mathematics in NOTE.md.
theorem shorter_proof_induction
    {C : Type} (len : C → Nat) (accepted sound : C → Prop)
    (check : ∀ c, accepted c → (∀ c', len c' < len c → accepted c' → sound c') → sound c) :
    ∀ c, accepted c → sound c := by
  have aux : ∀ n, ∀ c, len c = n → accepted c → sound c := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hlen hacc
      apply check c hacc
      intro c' hlt ha
      exact ih (len c') (by simpa [hlen] using hlt) c' rfl ha
  intro c hc
  exact aux (len c) c rfl hc

theorem length_rule_sound_step
    {C : Type} (len : C → Nat) (accepted sound : C → Prop)
    (c : C) (cap : Nat)
    (tooLong : cap < len c)
    (shortSound : ∀ c', len c' < len c → accepted c' → sound c')
    (badForcesShort : ¬ sound c → ∃ c', accepted c' ∧ len c' ≤ cap ∧ ¬ sound c') :
    sound c := by
  apply Classical.byContradiction
  intro hbad
  obtain ⟨c',ha,hlen,hn⟩ := badForcesShort hbad
  exact hn (shortSound c' (Nat.lt_of_le_of_lt hlen tooLong) ha)

theorem near_threshold_minimum
    {C : Type} (len : C → Nat) (accepted : C → Prop)
    (cap : Nat) (c : C) (ha : accepted c) (hLen : len c = cap+1)
    (noShort : ∀ c', accepted c' → cap < len c') :
    ∃ x, accepted x ∧ len x = cap+1 ∧ ∀ y, accepted y → len x ≤ len y := by
  refine ⟨c,ha,hLen,?_⟩
  intro y hy
  have h := noShort y hy
  omega

theorem source_repair_contradiction
    {F W Z : Type} (Q : F → W → Z → Prop)
    (f : F) (w : W) (winningAtNext : ∀ z, ¬ Q f w z)
    (repaired : ∃ z, Q f w z) : False := by
  obtain ⟨z,hz⟩ := repaired
  exact winningAtNext z hz

#print axioms shorter_proof_induction
#print axioms length_rule_sound_step
#print axioms near_threshold_minimum
#print axioms source_repair_contradiction
