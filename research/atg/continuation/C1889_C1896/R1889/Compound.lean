import Std
namespace R1889

theorem negativeProjection {W I : Type} (valid : W → Prop)
    (selector : W → I → Bool) (allowed : I → Bool) (c : (I → Bool) → Prop)
    (sound : ∀ w, valid w → c (selector w))
    (mono : ∀ a b, (∀ i, a i = true → b i = true) → c a → c b)
    (hneg : ¬c allowed) (w : W) (hw : valid w) :
    ∃ i, selector w i = true ∧ allowed i = false := by
  classical
  apply Classical.byContradiction
  intro h
  apply hneg
  apply mono (selector w) allowed
  · intro i hi
    cases ha : allowed i with
    | false => exact False.elim (h ⟨i,hi,ha⟩)
    | true => rfl
  · exact sound w hw

theorem minimumProjection {W I : Type} (valid : W → Prop)
    (smaller : W → W → Prop) (selector : W → I → Bool) (allowed : I → Bool)
    (w : W) (minRestricted : ∀ z, valid z → (∀ i, selector z i = true → allowed i = true) → ¬smaller z w)
    (z : W) (hz : valid z) (hsmall : smaller z w) :
    ∃ i, selector z i = true ∧ allowed i = false := by
  classical
  apply Classical.byContradiction
  intro h
  apply minRestricted z hz _ hsmall
  intro i hi
  cases ha : allowed i with
  | false => exact False.elim (h ⟨i,hi,ha⟩)
  | true => rfl

theorem anyHiddenTarget {W I V : Type} (valid : W → Prop) (selected : W → I → Bool)
    (allowed : I → Bool) (target : I → V → Prop) (project : W → I → V)
    (badIndex : ∀ w, valid w → ∃ i, selected w i = true ∧ allowed i = false)
    (sound : ∀ w i, valid w → selected w i = true → target i (project w i))
    (omission : ∀ i, allowed i = false → ∀ v, ¬target i v) : ∀ w, ¬valid w := by
  intro w hw
  obtain ⟨i,hi,ha⟩ := badIndex w hw
  exact omission i ha (project w i) (sound w i hw hi)

theorem greedyZeroExclusion {I : Type} (feasible : (I → Bool) → Prop)
    (upper : I → Bool) (monotone : ∀ a b, (∀ i, a i = true → b i = true) → feasible a → feasible b)
    (failed : ¬feasible upper) :
    ∀ a, (∀ i, a i = true → upper i = true) → ¬feasible a := by
  intro a h ha
  exact failed (monotone a upper h ha)

#print axioms negativeProjection
#print axioms minimumProjection
#print axioms anyHiddenTarget
#print axioms greedyZeroExclusion
end R1889
