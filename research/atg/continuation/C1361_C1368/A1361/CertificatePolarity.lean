import Std

-- Local logic only: Cook--Reckhow complexity, compactness and the
-- random-oracle probability argument are external mathematics.
theorem atomic_diagram_negative_cert
    {F P W : Type} (legal : F → Prop) (diagram : F → P → Prop)
    (valid : F → W → Prop)
    (consequence : ∀ f p, diagram f p → ∀ w, ¬ valid f w) :
    ∀ f p, legal f ∧ diagram f p → ¬ ∃ w, valid f w := by
  rintro f p ⟨_,hd⟩ ⟨w,hw⟩
  exact consequence f p hd w hw

theorem same_code_witness_flip_unsafe
    {F W Z : Type} (R N : F → Z → Prop) (valid : F → W → Prop)
    {f : F} {w : W} {z : Z}
    (hr : R f z) (hn : N f z) (hw : valid f w) :
    ¬ (∀ f w z, R f z → N f z → ¬ valid f w) := by
  intro hs
  exact hs f w z hr hn hw

theorem witnessed_total_replay_not_negative
    {F P W : Type} (replay : F → P → Prop) (valid : F → W → Prop)
    (total : ∀ f, ∃ p, replay f p)
    (soundNegative : ∀ f p, replay f p → ¬ ∃ w, valid f w) :
    ¬ ∃ f w, valid f w := by
  rintro ⟨f,w,hw⟩
  obtain ⟨p,hp⟩ := total f
  exact soundNegative f p hp ⟨w,hw⟩

#print axioms atomic_diagram_negative_cert
#print axioms same_code_witness_flip_unsafe
#print axioms witnessed_total_replay_not_negative
