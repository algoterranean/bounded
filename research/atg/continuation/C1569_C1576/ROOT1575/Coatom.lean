import Lean
namespace Root1575

theorem coatom_monotone {I : Type} (t : I → Bool) (a : I → I → Bool)
    (f : (I → Bool) → Prop)
    (mono : ∀ x y, (∀ j, x j = true → y j = true) → f x → f y)
    (j : I) (hj : t j = false)
    (ha : ∀ i, i ≠ j → a j i = true) (h : f t) : f (a j) := by
  classical
  apply mono t (a j) ?_ h
  intro i hi
  by_cases e : i = j
  · subst i; simp [hj] at hi
  · exact ha i e

theorem one_negative_path {I : Type} (t a : I → Bool) (j : I)
    (hj : t j = false) (aj : a j = false)
    (other : ∀ i, i ≠ j → a i = true) :
    (∀ i, t i = true → a i = true) ∧ a j = false := by
  classical
  constructor
  · intro i hi
    by_cases e : i = j
    · subst i; simp [hj] at hi
    · exact other i e
  · exact aj

theorem two_negative_barrier :
    (false = false ∧ false = false) ∧
    ¬ (false = false ∧ true = false) ∧
    ¬ (true = false ∧ false = false) ∧
    ¬ (true = false ∧ true = false) := by decide

theorem candidate_sum_sound {J Y W : Type} (val : W → Prop)
    (lift : J → Y → W)
    (has : (∃ w, val w) → ∃ j y, val (lift j y)) :
    (∃ j y, val (lift j y)) ↔ ∃ w, val w :=
  ⟨fun ⟨j,y,h⟩ => ⟨lift j y,h⟩, has⟩

#print axioms coatom_monotone
#print axioms one_negative_path
#print axioms two_negative_barrier
#print axioms candidate_sum_sound
end Root1575
