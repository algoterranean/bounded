/- Abstract locality and ground contradiction logic. This does not formalize
   LPV syntax, the halting reduction, native traces, or proof extraction. -/
theorem different_outputs_not_local {S H O : Type}
    (view : S → H → O) (f : S → H → Bool) (s : S) (a b : H)
    (same : view s a = view s b) (diff : f s a ≠ f s b) :
    ¬ (∀ x y, view s x = view s y → f s x = f s y) := by
  intro localProperty
  exact diff (localProperty a b same)

theorem ground_failed_disjunction_contradiction
    {I : Type} {Q : I → Prop} (allPass : ∀ i, Q i)
    (winning : ∃ i, ¬ Q i) : False := by
  obtain ⟨i, fails⟩ := winning
  exact fails (allPass i)

theorem absolute_nonproof_implies_consistency
    {ProofCode : Type} {IsProofOfNegD IsProofOfFalse : ProofCode → Prop}
    (exFalso : ∀ p, IsProofOfFalse p → ∃ q, IsProofOfNegD q)
    (noNegD : ¬ ∃ q, IsProofOfNegD q) :
    ¬ ∃ p, IsProofOfFalse p := by
  intro h
  obtain ⟨p, hp⟩ := h
  exact noNegD (exFalso p hp)

#print axioms different_outputs_not_local
#print axioms ground_failed_disjunction_contradiction
#print axioms absolute_nonproof_implies_consistency
