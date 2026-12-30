import Std

-- finite-feature spanning completeness abstracted as a hitting property
theorem adaptive_path_hits {A O W : Type} (menu : A → Prop)
    (obs : A → O) (decode : A → W) (valid : W → Prop) (a : A)
    (hit : ∃ a', menu a' ∧ obs a' = obs a)
    (det : ∀ x y, obs x = obs y → decode x = decode y)
    (good : valid (decode a)) :
    ∃ a', menu a' ∧ valid (decode a') := by
  obtain ⟨a',hm,he⟩ := hit
  exact ⟨a',hm,by rwa [det a' a he]⟩

theorem late_descriptor_provider {A E W : Type} (menu : A → Prop)
    (enum : E → Prop) (decode : A → E → W) (valid : W → Prop)
    (late : ∃ a e, menu a ∧ enum e ∧ valid (decode a e))
    (complete : (∃ a e, menu a ∧ enum e ∧ valid (decode a e)) → False) :
    False := complete late

theorem observed_path_only {A O W : Type} (obs : A → O)
    (decode : A → W) (a a' : A)
    (pathSound : ∀ x, obs x = obs a → decode x = decode a)
    (h : obs a' = obs a) :
    decode a' = decode a := pathSound a' h

theorem clock_product_bound (work expFactor sizeFactor clock : Nat)
    (h1 : work ≤ expFactor * sizeFactor)
    (h2 : expFactor * sizeFactor ≤ clock) : work ≤ clock :=
  Nat.le_trans h1 h2

#print axioms adaptive_path_hits
#print axioms late_descriptor_provider
#print axioms observed_path_only
#print axioms clock_product_bound
