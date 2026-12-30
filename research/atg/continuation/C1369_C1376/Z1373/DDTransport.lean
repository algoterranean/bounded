import Lean

theorem false_joint {A G : Prop} (h : ¬ (A ∨ ¬G)) : ¬A ∧ G := by
  classical
  exact ⟨fun ha => h (Or.inl ha), Classical.byContradiction (fun hn => h (Or.inr hn))⟩

theorem joint_taut_if_sat {X Y : Type} (A : X → Prop) (G : Y → Prop)
    (h : ∀ x y, A x ∨ ¬G y) (hy : ∃ y, G y) :
    ∀ x, A x := by
  obtain ⟨y,hg⟩ := hy
  intro x
  rcases h x y with ha | hn
  · exact ha
  · exact False.elim (hn hg)

theorem joint_taut_if_unsat {X Y : Type} (A : X → Prop) (G : Y → Prop)
    (h : ∀ y, ¬G y) : ∀ x y, A x ∨ ¬G y :=
  fun _ y => Or.inr (h y)

theorem genuine_refutation_not_solution {X : Type} (A : X → Prop)
    (x : X) (h : ¬A x) : ¬ (∀ x, A x) :=
  fun ht => h (ht x)

theorem no_aggregate_with_individual_witnesses {I W A : Type}
    (V : I → W → Prop) (aggregate : (I → W) → A)
    (bad : A → Prop)
    (sound : ∀ a, ¬bad a)
    (combine : ∀ f, (∀ i, V i (f i)) → bad (aggregate f)) :
    ¬ (∃ f : I → W, ∀ i, V i (f i)) := by
  intro h
  obtain ⟨f,hf⟩ := h
  exact sound _ (combine f hf)

#print axioms false_joint
#print axioms joint_taut_if_sat
#print axioms joint_taut_if_unsat
#print axioms genuine_refutation_not_solution
#print axioms no_aggregate_with_individual_witnesses
