import Std
namespace ATG.ReductionTotality2988

-- Actual conjunction and Cook projection/lift identities as interface.
-- Every R instance can be encoded in a trivially satisfiable literal key.
theorem preservation_iff_totality {I F W Rw T : Type}
    (Val : F → W → Prop) (R : I → Rw → Prop) (ValT : F → T → Prop)
    (payload : F → I) (easy : I → F) (known : I → W)
    (f : F → F)
    (payload_exact : ∀ i, payload (easy i)=i)
    (easy_valid : ∀ i, Val (easy i) (known i))
    (combine : ∀ F w r, Val F w → R (payload F) r → ∃ t, ValT (f F) t)
    (projectF : ∀ F t, ValT (f F) t → ∃ w, Val F w)
    (projectR : ∀ F t, ValT (f F) t → ∃ r, R (payload F) r) :
    (∀ F, (∃ w, Val F w) ↔ (∃ t, ValT (f F) t)) ↔
    (∀ i, ∃ r, R i r) := by
  constructor
  · intro h i
    obtain ⟨t,ht⟩ := (h (easy i)).mp ⟨known i,easy_valid i⟩
    obtain ⟨r,hr⟩ := projectR (easy i) t ht
    exact ⟨r,by rwa [payload_exact] at hr⟩
  · intro h F
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨r,hr⟩ := h (payload F)
      exact combine F w r hw hr
    · rintro ⟨t,ht⟩
      exact projectF F t ht

theorem lift_solves_total {I F W Rw T : Type}
    (Val : F → W → Prop) (R : I → Rw → Prop) (ValT : F → T → Prop)
    (payload : F → I) (easy : I → F) (known : I → W) (f : F → F)
    (lift : F → W → T) (project : F → T → Rw)
    (payload_exact : ∀ i, payload (easy i)=i)
    (easy_valid : ∀ i, Val (easy i) (known i))
    (lift_valid : ∀ F w, Val F w → ValT (f F) (lift F w))
    (project_valid : ∀ F t, ValT (f F) t → R (payload F) (project F t)) :
    ∀ i, R i (project (easy i) (lift (easy i) (known i))) := by
  intro i
  have h := project_valid (easy i) _ (lift_valid _ _ (easy_valid i))
  rwa [payload_exact] at h

theorem omitted_counterexample {I F W Rw T : Type}
    (Val : F → W → Prop) (R : I → Rw → Prop) (ValT : F → T → Prop)
    (payload : F → I) (easy : I → F) (known : I → W) (f : F → F)
    (payload_exact : ∀ i, payload (easy i)=i)
    (easy_valid : ∀ i, Val (easy i) (known i))
    (projectR : ∀ F t, ValT (f F) t → ∃ r, R (payload F) r)
    (i : I) (missing : ∀ r, ¬ R i r) :
    (∃ w, Val (easy i) w) ∧ ¬ ∃ t, ValT (f (easy i)) t := by
  refine ⟨⟨known i,easy_valid i⟩,?_⟩
  rintro ⟨t,ht⟩
  obtain ⟨r,hr⟩ := projectR (easy i) t ht
  rw [payload_exact] at hr
  exact missing r hr

-- An authentic same-NO-sign transport is impossible at that key pair:
-- the target has no represented witness, but the source has a known one.
theorem rejected_sign_impossible {W T : Type}
    (ValA : W → Prop) (ValB : T → Prop)
    (noA : W → Prop) (noB : T → Prop)
    (ha : ∀ w, noA w ↔ ¬ ValA w)
    (hb : ∀ t, noB t ↔ ¬ ValB t)
    (known : W) (hw : ValA known) (missing : ∀ t, ¬ ValB t) :
    (∀ t, noB t) ∧ ¬ noA known :=
  ⟨fun t => (hb t).2 (missing t),fun h => (ha known).1 h hw⟩

-- The two total search tasks associated to any standard SAT decision
-- self-reduction: on invalid input witnesses their dummy branch is harmless.
theorem two_total_tasks_transfer {F W T : Type}
    (Val : F → W → Prop) (ValT : F → T → Prop) (f : F → F)
    (forward : ∀ F w, ∃ t, Val F w → ValT (f F) t)
    (reverse : ∀ F t, ∃ w, ValT (f F) t → Val F w) :
    ∀ F, (∃ w, Val F w) ↔ (∃ t, ValT (f F) t) := by
  intro F
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨t,ht⟩ := forward F w
    exact ⟨t,ht hw⟩
  · rintro ⟨t,ht⟩
    obtain ⟨w,hw⟩ := reverse F t
    exact ⟨w,hw ht⟩

#print axioms two_total_tasks_transfer
#print axioms preservation_iff_totality
#print axioms lift_solves_total
#print axioms omitted_counterexample
#print axioms rejected_sign_impossible
end ATG.ReductionTotality2988
