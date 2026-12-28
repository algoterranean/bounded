import Std
namespace ROOT1415

theorem guessed_prefix_equivalence {A V : Type}
    (R : A → V → Prop) (satNext : A → Prop)
    (correct : ∀ a, satNext a ↔ ∃ v, ¬ R a v) :
    (∃ a, ¬ satNext a) ↔ ∃ a, ∀ v, R a v := by
  classical
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, ?_⟩
    intro v
    by_cases hR : R a v
    · exact hR
    · exact False.elim (h ((correct a).mpr ⟨v,hR⟩))
  · rintro ⟨a, h⟩
    exact ⟨a, fun hs => by
      obtain ⟨v,hv⟩ := (correct a).mp hs
      exact hv (h v)⟩

theorem supplied_prefix_exact {A V : Type}
    (R : A → V → Prop) (satNext : A → Prop)
    (correct : ∀ a, satNext a ↔ ∃ v, ¬R a v)
    (a : A) : ¬satNext a ↔ ∀ v, R a v := by
  classical
  constructor
  · intro h v
    by_cases hv : R a v
    · exact hv
    · exact False.elim (h ((correct a).mpr ⟨v,hv⟩))
  · intro h hs
    obtain ⟨v,hv⟩ := (correct a).mp hs
    exact hv (h v)

theorem graft_preserves_win (q1 q2 : Prop) (SuffixWins : Prop)
    (suffix : q1 → q2 → SuffixWins) : ¬q1 ∨ ¬q2 ∨ SuffixWins := by
  classical
  by_cases h1 : q1
  · by_cases h2 : q2
    · exact Or.inr (Or.inr (suffix h1 h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

#print axioms guessed_prefix_equivalence
#print axioms supplied_prefix_exact
#print axioms graft_preserves_win
end ROOT1415
