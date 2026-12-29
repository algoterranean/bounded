import Std
namespace D1898

theorem lex_flip (lead block oldSuffix newSuffix : Nat)
    (ho : oldSuffix < block) :
    lead + oldSuffix < lead + block + newSuffix := by omega

theorem rank_growth (rank : Nat → Nat) (k : Nat)
    (steps : ∀ i < k, rank i < rank (i+1)) : rank 0 + k ≤ rank k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpre : ∀ i < k, rank i < rank (i+1) := by
      intro i hi
      exact steps i (by omega)
    have h := ih hpre
    have hs := steps k (by omega)
    omega

theorem finite_budget (rank : Nat → Nat) (k budget : Nat)
    (steps : ∀ i < k, rank i < rank (i+1)) (bound : rank k < budget) : k < budget := by
  have h := rank_growth rank k steps
  omega

theorem stale_recipe_safe (val : α → Prop) [DecidablePred val]
    (recipe challenge : α) :
    (∃ w, (if val recipe then some recipe else if val challenge then some challenge else none) = some w ∧ ¬ val w) → False := by
  intro h
  obtain ⟨w, he, hn⟩ := h
  by_cases hr : val recipe
  · simp [hr] at he
    exact hn (he ▸ hr)
  · by_cases hc : val challenge
    · simp [hr, hc] at he
      exact hn (he ▸ hc)
    · simp [hr, hc] at he

#print axioms lex_flip
#print axioms rank_growth
#print axioms finite_budget
#print axioms stale_recipe_safe
end D1898
