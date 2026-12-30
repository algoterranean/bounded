import Std

theorem lowerEnvelope {T W : Type} (G : T → Prop) (V : T → W → Prop)
    (t : T) (w : W) (hg : G t) (hv : V t w) :
    ∃ t w, G t ∧ V t w := ⟨t,w,hg,hv⟩

theorem upperSection {T W : Type} (G : T → Prop) (V : T → W → Prop)
    (C : T → W) (h : ∀ t, G t → V t (C t)) :
    ∀ t, G t → ∃ w, V t w := fun t ht => ⟨C t,h t ht⟩

theorem negativeLower {T W : Type} (G : T → Prop) (V : T → W → Prop)
    (t : T) (ht : G t) (h : ¬ ∃ t w, G t ∧ V t w) :
    ∀ w, ¬V t w := fun w hw => h ⟨t,w,ht,hw⟩

theorem noSection {T W : Type} (G : T → Prop) (V : T → W → Prop)
    (t : T) (ht : G t) (h : ∀ w, ¬V t w) :
    ¬ ∃ C : T → W, ∀ u, G u → V u (C u) := by
  rintro ⟨C,hC⟩
  exact h _ (hC t ht)

#print axioms lowerEnvelope
#print axioms noSection
