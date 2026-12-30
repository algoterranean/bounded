import Std
namespace G1426

theorem terminal_residual (yes guard : Bool) (Sat Pass : Prop)
    (win : ¬ Pass)
    (safeNo : yes = false → Pass)
    (completeYes : yes = true → Sat → Pass)
    (guardNo : guard = true → yes = false) :
    yes = true ∧ ¬ Sat ∧ guard = false := by
  have hy : yes = true := by
    cases h : yes with
    | false => exact False.elim (win (safeNo h))
    | true => rfl
  have hn : ¬ Sat := fun hs => win (completeYes hy hs)
  have hg : guard = false := by
    cases h : guard with
    | false => rfl
    | true => exact False.elim (win (safeNo (guardNo h)))
  exact ⟨hy,hn,hg⟩

theorem minimum_excludes_cover {r : Nat} (Winning : Nat → Prop) (Cover : Prop)
    (hr : 1 < r) (min : ∀ s, 0 < s → s < r → ¬ Winning s)
    (reduce : Cover → Winning (r-1)) : ¬ Cover := by
  intro h
  exact min (r-1) (by omega) (by omega) (reduce h)

theorem split_gives_separator {Param : Type} (A_sat B_sat : Param → Prop)
    (split : Param → Bool)
    (sound : ∀ a, split a = true → ¬ A_sat a)
    (complete : ∀ a, B_sat a → split a = true) :
    (∀ a, A_sat a → split a = false) ∧ (∀ a, B_sat a → split a = true) := by
  constructor
  · intro a ha
    cases h : split a with
    | false => rfl
    | true => exact False.elim ((sound a h) ha)
  · exact complete

theorem separator_gives_split {Param : Type} (A_sat B_sat : Param → Prop)
    (sep : Param → Bool)
    (left : ∀ a, A_sat a → sep a = false)
    (right : ∀ a, B_sat a → sep a = true) :
    (∀ a, sep a = true → ¬ A_sat a) ∧ (∀ a, B_sat a → sep a = true) := by
  constructor
  · intro a hs ha
    have h := left a ha
    rw [hs] at h
    contradiction
  · exact right

#print axioms terminal_residual
#print axioms minimum_excludes_cover
#print axioms split_gives_separator
#print axioms separator_gives_split
end G1426
