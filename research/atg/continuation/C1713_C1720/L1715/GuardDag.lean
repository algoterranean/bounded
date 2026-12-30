import Std
namespace L1715
-- Abstract finite-node instance: if node j were positive, either a root
-- safety violation occurs, or some strictly earlier checked guard is positive.
theorem dag_sound (P : Nat → Prop)
    (step : ∀ j, P j → ∃ i, i < j ∧ P i) (j : Nat) : ¬ P j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro h
    obtain ⟨i,hi,hp⟩ := step j h
    exact ih i hi hp
theorem checked_guard {F B C W : Type} (Acc : F → C → Prop)
    (Val : F → W → Prop) (BadVal : B → Prop)
    (f : F) (c : C) (b : B) (ha : Acc f c)
    (lift : Acc f c → ∀ w, Val f w → BadVal b)
    (negative : ¬ BadVal b) : ¬ ∃ w, Val f w := by
  rintro ⟨w,hw⟩
  exact negative (lift ha w hw)
theorem dependency_failure {X : Type} (Covered : X → Prop)
    (bad : X → X) (step : ∀ f, Covered (bad f) → Covered f)
    (f : X) (fail : ¬ Covered f) : ¬ Covered (bad f) :=
  fun h => fail (step f h)
theorem ranked_coverage {X : Type} (Covered : X → Prop)
    (rank : X → Nat) (step : ∀ x, Covered x ∨
      ∃ y, rank y < rank x ∧ (Covered y → Covered x)) :
    ∀ x, Covered x := by
  have h : ∀ n, ∀ x, rank x = n → Covered x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx
      rcases step x with c | ⟨y,hy,transport⟩
      · exact c
      · apply transport
        exact ih (rank y) (hx ▸ hy) y rfl
  intro x
  exact h (rank x) x rfl
#print axioms dag_sound
#print axioms checked_guard
#print axioms dependency_failure
#print axioms ranked_coverage
end L1715
