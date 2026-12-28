import Lean

theorem classifier_correct_positive {F W : Type} (sat : F → Prop)
    (V : F → W → Prop) (sound : ∀ f w, V f w → sat f)
    (find : F → W) (f : F) (hn : ¬sat f) :
    ¬ V f (find f) := fun hv => hn (sound f _ hv)

theorem transport_excludes_joint {P Y W : Type}
    (anchor : P → Y) (VA : Y → W → Prop)
    (V1 V2 : P → W → Prop) (decoder : P → W → W → W)
    (transport : ∀ p x y, V1 p x → V2 p y → VA (anchor p) (decoder p x y))
    (p : P) (hn : ∀ w, ¬ VA (anchor p) w) :
    ¬ (∃ x y, V1 p x ∧ V2 p y) := by
  intro h
  obtain ⟨x,y,hx,hy⟩ := h
  exact hn _ (transport p x y hx hy)

theorem joint_pivot_finite {P W : Type} (V : Nat → P → W → Prop)
    (anchor : P → W → Prop) (decode : P → (Nat → W) → W)
    (k : Nat) (p : P)
    (transport : ∀ f, (∀ i, i < k → V i p (f i)) → anchor p (decode p f))
    (noanchor : ∀ w, ¬anchor p w) :
    ¬(∃ f : Nat → W, ∀ i, i < k → V i p (f i)) := by
  intro h
  obtain ⟨f,hf⟩ := h
  exact noanchor _ (transport f hf)

theorem dual_physical_positive {P F W : Type}
    (yes : P → F → Prop) (V : F → W → Prop)
    (noSafe : ∀ p f w, ¬yes p f → ¬V f w)
    (p : P) (f : F) (w : W) (hv : V f w) : yes p f := by
  classical
  exact Classical.byContradiction (fun hn => noSafe p f w hn hv)

theorem hard_label_not_stable : ∃ F : Bool → Nat, F false ≠ F true :=
  ⟨fun c => if c then 1 else 0, by decide⟩

#print axioms classifier_correct_positive
#print axioms transport_excludes_joint
#print axioms joint_pivot_finite
#print axioms dual_physical_positive
#print axioms hard_label_not_stable
