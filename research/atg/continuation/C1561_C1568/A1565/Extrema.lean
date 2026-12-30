import Std

theorem minimal_label_single_live {I : Type} (chosen : I)
    (live smaller : I → Prop)
    (someLive : ∃ i, live i)
    (contained : ∀ i, live i → smaller i)
    (minimal : ∀ i, smaller i → i = chosen) :
    live chosen ∧ ∀ i, live i → i = chosen := by
  obtain ⟨i, hi⟩ := someLive
  have e := minimal i (contained i hi)
  constructor
  · simpa [e] using hi
  · intro j hj
    exact minimal j (contained j hj)

theorem monotone_extreme {W Y : Type} (valid : W → Prop)
    (obs : W → Y) (le : Y → Y → Prop) (test : Y → Prop)
    (extreme : W) (hv : valid extreme)
    (maximal : ∀ w, valid w → le (obs w) (obs extreme))
    (mono : ∀ x y, le x y → test x → test y) :
    (∃ w, valid w ∧ test (obs w)) ↔ test (obs extreme) := by
  constructor
  · intro ⟨w, hw, ht⟩
    exact mono _ _ (maximal w hw) ht
  · intro ht
    exact ⟨extreme, hv, ht⟩

theorem all_fibers_negative {W C : Type} (valid : W → Prop)
    (palette : W → C) (test : W → Prop)
    (noFiber : ∀ c, ¬ ∃ w, valid w ∧ palette w = c ∧ test w) :
    ¬ ∃ w, valid w ∧ test w := by
  intro ⟨w, hv, ht⟩
  exact noFiber (palette w) ⟨w, hv, rfl, ht⟩

theorem isolated_tests_need_all {W : Type} (valid stored : W → Prop)
    (isolating : W → W → Prop)
    (unique : ∀ w v, valid w → valid v → isolating w v → v = w)
    (cover : ∀ w, valid w → ∃ v, valid v ∧ stored v ∧ isolating w v) :
    ∀ w, valid w → stored w := by
  intro w hw
  obtain ⟨v, hv, hs, ht⟩ := cover w hw
  have e := unique w v hw hv ht
  simpa [e] using hs

#print axioms minimal_label_single_live
#print axioms monotone_extreme
#print axioms all_fibers_negative
#print axioms isolated_tests_need_all
