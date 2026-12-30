import Std

namespace D1243

theorem prefix_weakening {Code Reply : Type}
    (winTail : Code → List Reply → Prop)
    (badDummy : Code → List Reply → Prop)
    (tailWins : ∀ e zs, winTail e zs) :
    ∀ e pre suffix,
      badDummy e pre ∨ winTail e suffix :=
  fun e _ suffix => Or.inr (tailWins e suffix)

theorem finite_bad_prefix {X : Type}
    (bad : X → Bool) (pre suffix : List X)
    (h : suffix.any bad = true) :
    (pre ++ suffix).any bad = true := by
  simp [List.any_append, h]

theorem list_find_verified {W : Type}
    (check : W → Bool) (xs : List W)
    (h : ∃ w, w ∈ xs ∧ check w = true) :
    ∃ w, xs.find? check = some w ∧ check w = true := by
  cases he : xs.find? check with
  | none =>
    obtain ⟨w, hw, hc⟩ := h
    exact False.elim ((List.find?_eq_none.mp he w hw) hc)
  | some w =>
    exact ⟨w, rfl, (List.find?_eq_some_iff_append.mp he).1⟩

theorem cover_yields_preimage {Challenge Core Witness : Type}
    (f : Core → Challenge) (valid : Challenge → Witness → Bool)
    (project : Witness → Core) (cover : Challenge → List Witness)
    (sound : ∀ y w, valid y w = true → f (project w) = y)
    (h : ∀ y, ∃ w, w ∈ cover y ∧ valid y w = true) :
    ∀ y, ∃ w, (cover y).find? (valid y) = some w ∧ f (project w) = y := by
  intro y
  obtain ⟨w, hw, hv⟩ := list_find_verified (valid y) (cover y) (h y)
  exact ⟨w, hw, sound y w hv⟩

theorem no_list_normalization {X Y : Type}
    (key : X → Y) (covered : X → List Y) (x : X)
    (hb : key x ∉ covered x) :
    ¬ (∀ q, key q ∈ covered q) := fun h => hb (h x)

#print axioms prefix_weakening
#print axioms finite_bad_prefix
#print axioms list_find_verified
#print axioms cover_yields_preimage
#print axioms no_list_normalization
end D1243
