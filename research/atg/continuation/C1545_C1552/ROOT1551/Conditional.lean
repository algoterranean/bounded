import Lean
namespace Root1551
theorem forbidden_pattern {X B : Type} (truth : X → B) (guess : X → B)
    (pass : X → Prop) (no_pass : ∀ x, ¬ pass x)
    (sound : ∀ x, truth x = guess x → pass x) :
    ∀ x, truth x ≠ guess x := by
  intro x h
  exact no_pass x (sound x h)
theorem partial_forbidden {X B : Type} (truth : X → B) (guess : X → B)
    (valid pass : X → Prop) (no_pass : ∀ x, ¬ pass x)
    (sound : ∀ x, valid x → truth x = guess x → pass x) :
    ∀ x, valid x → truth x ≠ guess x := by
  intro x hv h
  exact no_pass x (sound x hv h)
theorem real_match_contradicts {X B : Type} (truth : X → B) (guess : X → B)
    (valid pass : X → Prop)
    (sound : ∀ x, valid x → truth x = guess x → pass x)
    (hit : ∃ x, valid x ∧ truth x = guess x) : ∃ x, pass x := by
  rcases hit with ⟨x,hv,he⟩
  exact ⟨x,sound x hv he⟩
end Root1551
