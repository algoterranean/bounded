import Std

namespace R1741

/-- If actual encryption provenance is a represented SAT query, ambient-faithful
    witness closure is incompatible with omission of its projected secret. -/
theorem provenance_reflection
    {F W S : Type} (ambient internal : F → W → Prop)
    (secret : S → Prop) (decode : W → S) (g : F)
    (faithful : ∀ f, (∃ w, ambient f w) → ∃ w, internal f w)
    (project : ∀ w, internal g w → secret (decode w))
    (hidden : ¬ ∃ s, secret s)
    (actual : ∃ w, ambient g w) : False := by
  obtain ⟨w, hw⟩ := faithful g actual
  exact hidden ⟨decode w, project w hw⟩

/-- An authentication bit separating the actual and hypothetical payload is an
    immediate distinguishing test, without decryption. -/
theorem authenticated_distinguishes {Token : Type}
    (check : Token → Bool) (real dummy : Token)
    (hr : check real = true) (hd : check dummy = false) :
    check real ≠ check dummy := by
  rw [hr, hd]
  decide

/-- Condition on all other tapes. If every good rollback retains a canonical
    witness determined by finite control, exact recovery injects into that
    control; the witness bitlength disappears from the counting argument. -/
theorem canonical_recovery_injective
    {Nonce Control State : Type}
    (good : Nonce → Prop) (ctr : Nonce → Control)
    (state : Nonce → State) (canonical : Control → State)
    (recover : State → Nonce)
    (norm : ∀ r, good r → state r = canonical (ctr r))
    (r₁ r₂ : Nonce) (g₁ : good r₁) (g₂ : good r₂)
    (h₁ : recover (state r₁) = r₁)
    (h₂ : recover (state r₂) = r₂)
    (hc : ctr r₁ = ctr r₂) : r₁ = r₂ := by
  calc
    r₁ = recover (state r₁) := h₁.symm
    _ = recover (canonical (ctr r₁)) := by rw [norm r₁ g₁]
    _ = recover (canonical (ctr r₂)) := by rw [hc]
    _ = recover (state r₂) := by rw [← norm r₂ g₂]
    _ = r₂ := h₂

/-- Even a witness produced without seeing a challenge ciphertext may be
    unsuitable for retaining if every valid witness projects forbidden data. -/
theorem extraction_not_safe
    {W S : Type} (val : W → Prop) (forbidden : S → Prop)
    (project : W → S) (projection : ∀ w, val w → forbidden (project w))
    (w : W) (hw : val w) : ∃ s, forbidden s :=
  ⟨project w, projection w hw⟩

#print axioms provenance_reflection
#print axioms authenticated_distinguishes
#print axioms canonical_recovery_injective
#print axioms extraction_not_safe
end R1741
