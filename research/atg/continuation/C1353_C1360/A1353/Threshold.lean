import Std

-- Abstract closure logic. Tower estimates, real native simulator and models
-- are external; the matrix is the old challenge-independent factorization.
theorem safe_total_records_answer_all
    {F W Z : Type} (R : F → Z → Prop) (N : F → Z → Prop)
    (Val : F → W → Prop)
    (total : ∀ f, ∃ z, R f z)
    (safe : ∀ f w z, R f z → N f z → ¬ Val f w) :
    ∀ f w, ∃ z, R f z ∧ (N f z → ¬ Val f w) := by
  intro f w
  obtain ⟨z,hz⟩ := total f
  exact ⟨z,hz,fun hn => safe f w z hz hn⟩

theorem bounded_reconstruction_closes
    {F Z B : Type} (R : F → Z → Prop) (bound : F → B)
    (old : Z → Prop) (sim : F → B → Z)
    (ambientTotal : ∀ f, ∃ z, R f z)
    (reconstruct : ∀ f z, R f z → R f (sim f (bound f)))
    (represented : ∀ f, old (sim f (bound f))) :
    ∀ f, ∃ z, old z ∧ R f z := by
  intro f
  obtain ⟨z,hz⟩ := ambientTotal f
  exact ⟨sim f (bound f), represented f, reconstruct f z hz⟩

theorem no_closure_implies_no_threshold
    {B : Type} (safe threshold : B → Prop) (D : Prop)
    (sufficient : ∀ b, safe b → threshold b → D) (h : ¬ D) :
    ∀ b, safe b → ¬ threshold b := by
  intro b hs ht
  exact h (sufficient b hs ht)

theorem packaged_decoder_is_finder
    {I P F W : Type} (unpack : I → P) (key : P → F)
    (wit : P → W) (valid : F → W → Prop)
    (good : I → Prop) (verified : ∀ i, good i → valid (key (unpack i)) (wit (unpack i))) :
    ∃ find : I → W, ∀ i, good i → valid (key (unpack i)) (find i) := by
  exact ⟨fun i => wit (unpack i), verified⟩

#print axioms safe_total_records_answer_all
#print axioms bounded_reconstruction_closes
#print axioms no_closure_implies_no_threshold
#print axioms packaged_decoder_is_finder
