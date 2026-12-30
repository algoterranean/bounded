import Std

-- Pointwise/abstract core only. Complexity classes and actual native
-- source/compactness are external mathematics in NOTE.md.
theorem residual_indicator_or (a u : Bool) (sound : a = false → u = true) :
    u = ((!a) || (a && u)) := by
  cases a with
  | false => simp [sound rfl]
  | true => simp

theorem residual_reduce
    {F : Type} (yes : F → Bool) (unsat : F → Prop)
    (sound : ∀ f, yes f = false → unsat f)
    (star : F) (hsY : yes star = true) (hsU : unsat star) :
    ∀ f, unsat f ↔
      (yes (if yes f then f else star) = true ∧ unsat (if yes f then f else star)) := by
  intro f
  cases hf : yes f with
  | false => simp [hsY, hsU, sound f hf]
  | true => simp [hf]

theorem frozen_context_transport
    {F W Y : Type} (valid : F → W → Prop) (anchor : Y → Prop)
    (physicalBad transportBad : Prop)
    (candidate : F → W → Y)
    (certificate : ∀ f w, valid f w → anchor (candidate f w) ∨ physicalBad ∨ transportBad)
    (goodPhysical : ¬ physicalBad) (goodTransport : ¬ transportBad) :
    ∀ f w, valid f w → anchor (candidate f w) := by
  intro f w hw
  cases certificate f w hw with
  | inl ha => exact ha
  | inr h => cases h with
    | inl hp => exact False.elim (goodPhysical hp)
    | inr ht => exact False.elim (goodTransport ht)

theorem no_residual_total
    {F W Z : Type} (phys yes : F → Z → Prop) (valid : F → W → Prop)
    (total : ∀ f, ∃ z, phys f z)
    (allYesWitnessed : ∀ f z, phys f z → yes f z → ∃ w, valid f w)
    (noSafe : ∀ f z w, phys f z → ¬ yes f z → ¬ valid f w) :
    ∀ f, ∃ z, phys f z ∧ (yes f z → ∃ w, valid f w) ∧
        (¬ yes f z → ∀ w, ¬ valid f w) := by
  intro f
  obtain ⟨z,hz⟩ := total f
  exact ⟨z,hz,allYesWitnessed f z hz,fun hn w => noSafe f z w hz hn⟩

#print axioms residual_indicator_or
#print axioms residual_reduce
#print axioms frozen_context_transport
#print axioms no_residual_total
