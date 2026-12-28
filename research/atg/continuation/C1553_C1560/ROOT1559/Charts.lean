import Lean
namespace Root1559

theorem chart_excluded {B : Type} (truth : B) (chart : B → Prop) (pass : Prop)
    (sound : chart truth → pass) (collapse : ¬ pass) : ¬ chart truth :=
  fun h => collapse (sound h)

theorem deletion_safe {I : Type} [DecidableEq I] {B : Type}
    (sat : I → Prop) (label : I → B) (actual : B) (chart : B → Prop)
    (excluded : ¬ chart actual) (i : I) (hit : chart (label i))
    (unique_sign : sat i → (∀ j, j ≠ i → ¬ sat j) → actual = label i)
    (has : ∃ j, sat j) : ∃ j, j ≠ i ∧ sat j := by
  classical
  by_cases h : ∃ j, j ≠ i ∧ sat j
  · exact h
  · exfalso
    have absent : ∀ j, j ≠ i → ¬ sat j := by
      intro j hn hs
      exact h ⟨j, hn, hs⟩
    have hi : sat i := by
      rcases has with ⟨j, hj⟩
      by_cases e : j = i
      · simpa [e] using hj
      · exact False.elim (absent j e hj)
    apply excluded
    rw [unique_sign hi absent]
    exact hit

theorem detect_nonzero {I B : Type} (sat : I → Prop) (actual zero : B)
    (chart : B → Prop) (excluded : ¬ chart actual) (zero_hit : chart zero)
    (all_no : (∀ i, ¬ sat i) → actual = zero) : ∃ i, sat i := by
  classical
  by_cases h : ∃ i, sat i
  · exact h
  · exfalso
    have hn : ∀ i, ¬ sat i := fun i hi => h ⟨i,hi⟩
    apply excluded
    rw [all_no hn]
    exact zero_hit

#print axioms chart_excluded
#print axioms deletion_safe
#print axioms detect_nonzero
end Root1559
