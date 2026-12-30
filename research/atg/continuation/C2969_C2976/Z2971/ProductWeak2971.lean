import Std
namespace ProductWeak2971

/- Finite successful tuple incidence count. `rows` contains only successful
   trials, including repetitions. Every tall trial contributes ≥ cutoff. -/
def badCount {X : Type} (bad : X → Bool) (row : List X) : Nat :=
  (row.filter bad).length

def incidences {X : Type} (bad : X → Bool) (rows : List (List X)) : Nat :=
  (rows.map (badCount bad)).sum

theorem tall_incidence_lower {X : Type} (bad : X → Bool)
    (rows : List (List X)) (cutoff : Nat) :
    cutoff * (rows.filter (fun row => decide (cutoff ≤ badCount bad row))).length
        ≤ incidences bad rows := by
  induction rows with
  | nil => simp [incidences]
  | cons row rows ih =>
    by_cases h : cutoff ≤ badCount bad row
    · simp [h, incidences, Nat.mul_add]
      simp [incidences] at ih
      omega
    · simp [h, incidences]
      simp [incidences] at ih
      omega

/- Object-model sharp collection is the supplied antecedent. The conclusion
   is about a missing ORIGINAL-coordinate witness, not merely no packed tuple. -/
theorem omitted_original {I W Pack : Type} (R : I → W → Prop)
    (acceptPack : Pack → Prop)
    (collect : (∀ i, ∃ w, R i w) → ∃ p, acceptPack p)
    (noPack : ∀ p, ¬ acceptPack p) : ∃ i, ∀ w, ¬ R i w := by
  classical
  apply Classical.byContradiction
  intro hn
  have all : ∀ i, ∃ w, R i w := by
    intro i
    apply Classical.byContradiction
    intro hi
    exact hn ⟨i, fun w hw => hi ⟨w,hw⟩⟩
  obtain ⟨p,hp⟩ := collect all
  exact noPack p hp

/- In an efficient planted-witness sampler, inversion of the public part
   supplies an actual witness even if its random seed differs. -/
theorem planted_inversion {Seed X W : Type} (pubPart : Seed → X)
    (hidden : Seed → W) (R : X → W → Prop)
    (valid : ∀ r, R (pubPart r) (hidden r))
    (target r' : Seed) (same : pubPart r' = pubPart target) :
    R (pubPart target) (hidden r') := by
  rw [← same]
  exact valid r'

#print axioms tall_incidence_lower
#print axioms omitted_original
#print axioms planted_inversion
end ProductWeak2971
