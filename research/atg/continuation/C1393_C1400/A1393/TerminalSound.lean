import Std

-- Abstract logic for a fixed maximum prefix, a rank-decreasing proof rule,
-- and a continuation certificate. Actual compiler/EF encodings external.
theorem maximal_prefix_next_negative
    {P F W : Type} (pref : P → Prop) (canExtend : P → Prop)
    (next : P → F) (valid : F → W → Prop)
    (realYes : P → Prop)
    (maximum : ∀ p, pref p → ¬ canExtend p)
    (appendYes : ∀ p w, realYes p → valid (next p) w → canExtend p)
    {p : P} (hp : pref p) (hy : realYes p) :
    ¬ ∃ w, valid (next p) w := by
  rintro ⟨w,hw⟩
  exact maximum p hp (appendYes p w hy hw)

theorem rank_rule_sound
    {C : Type} (rank : C → Nat) (accepted sound : C → Prop)
    (rule : ∀ c, accepted c → (∀ c', rank c' < rank c → accepted c' → sound c') → sound c) :
    ∀ c, accepted c → sound c := by
  have aux : ∀ n, ∀ c, rank c = n → accepted c → sound c := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hrc hc
      apply rule c hc
      intro c' hlt hacc
      exact ih (rank c') (by simpa [hrc] using hlt) c' rfl hacc
  intro c hc
  exact aux (rank c) c rfl hc

theorem completion_implies_negative
    {W : Type} (valid : W → Prop) (success : W → Prop)
    (winning : ∀ w, ¬ success w) (complete : ∀ w, valid w → success w) :
    ∀ w, ¬ valid w := by
  intro w hv
  exact winning w (complete w hv)

theorem negative_implies_completion
    {W : Type} (valid : W → Prop) (success : W → Prop)
    (negative : ∀ w, ¬ valid w) : ∀ w, valid w → success w := by
  intro w hw
  exact False.elim (negative w hw)

#print axioms maximal_prefix_next_negative
#print axioms rank_rule_sound
#print axioms completion_implies_negative
#print axioms negative_implies_completion
