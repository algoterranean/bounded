import Std
namespace Z1571

theorem singletonImpossible (ls : List Bool) (h1 : ls.any id = true)
    (h2 : ls.all not = true) : False := by
  induction ls with
  | nil => simp at h1
  | cons l ls ih =>
      cases l
      · change (false || ls.any id) = true at h1
        change (true && ls.all not) = true at h2
        simp only [Bool.false_or] at h1
        simp only [Bool.true_and] at h2
        exact ih h1 h2
      · simp at h2

theorem noPair (a b : Bool) (h : !(a && b) = true) (ha : a=true) :
    b=false := by simp [ha] at h;exact h

theorem bankSubset {I : Type} (j : I) (violates : I → Prop)
    (h : ∀ i, violates i ↔ i=j) (S : I → Prop) (hj : ¬S j) :
    ∀ i, S i → ¬violates i := by
  intro i hi hbad
  exact hj ((h i).mp hbad ▸ hi)

theorem bankFull {I : Type} (j : I) (violates : I → Prop)
    (h : ∀ i, violates i ↔ i=j) : ¬(∀ i, ¬violates i) := by
  intro hv
  exact hv j ((h j).mpr rfl)

theorem noChallengePass (candidateValid separateValid : Bool)
    (h : candidateValid=false) :
    (if false then separateValid else !candidateValid)=true := by simp [h]

theorem commonProjection {W U : Type} (v : W → Prop) (a : U → Prop)
    (project : U → W) (h : ∀ u, a u → v (project u)) :
    (∃ u, a u) → ∃ w, v w := by
  intro e
  obtain ⟨u, hu⟩ := e
  exact ⟨project u,h u hu⟩

#print axioms singletonImpossible
#print axioms noPair
#print axioms bankSubset
#print axioms bankFull
#print axioms noChallengePass
#print axioms commonProjection
end Z1571
