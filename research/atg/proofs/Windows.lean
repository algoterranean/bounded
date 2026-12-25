import Std

namespace TrackA.Windows

-- D94d. Every error on the patched program must have a pullback.
theorem perfectPatch {α β : Type} (err : α → Prop) (bad : β → Prop)
    (listed : α → Prop)
    (pull : ∀ y, bad y → ∃ x, err x ∧ ¬ listed x)
    (covered : ∀ x, err x → listed x) : ∀ y, ¬ bad y := by
  intro y h
  obtain ⟨x,e,n⟩ := pull y h
  exact n (covered x e)

-- PI-118. A stopped search plus a new short error supplies a failed tag.
theorem stopped {α β : Type} (miss : α → Prop) (old : α → Prop)
    (short : α → Prop) (fail : β → Prop)
    (encode : ∀ x, miss x → short x → ¬old x → ∃ y, fail y)
    (x : α) (m : miss x) (n : ¬old x) :
    (miss x ∧ ¬short x) ∨ (∃ y, fail y) := by
  by_cases h : short x
  · exact .inr (encode x m h n)
  · exact .inl ⟨m,h⟩

-- PI-119. Construct a clean group if no simultaneous choice is possible.
theorem clean {ι κ : Type} (hit : ι → κ → Prop)
    (h : ¬ ∃ f : ι → κ, ∀ i, hit i (f i)) :
    ∃ i, ∀ j, ¬ hit i j := by
  classical
  apply Classical.byContradiction
  intro bad
  have w : ∀ i, ∃ j, hit i j := by
    intro i
    apply Classical.byContradiction
    intro no
    exact bad ⟨i, fun j e => no ⟨j,e⟩⟩
  exact h ⟨fun i => Classical.choose (w i), fun i => Classical.choose_spec (w i)⟩

-- PI-116. Adjacencies broken per operator error.
theorem power (s r a intact : Nat) (runs : r ≤ s)
    (adj : r ≤ intact + 2*a + 2) :
    s ≤ (s-r) + 2*a + intact + 2 := by omega

end TrackA.Windows
#print axioms TrackA.Windows.perfectPatch
#print axioms TrackA.Windows.stopped
#print axioms TrackA.Windows.clean
#print axioms TrackA.Windows.power
