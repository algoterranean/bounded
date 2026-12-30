import Std

-- All candidate assignments occur among the genuine positive reservoir replies.
theorem robust_iff_unsat {W P : Type} (Val : W → Prop)
    (good : P → Prop) (extract : P → W)
    (coverage : ∀ w, ∃ p, good p ∧ extract p = w) :
    (∀ p, good p → ¬ Val (extract p)) ↔ ¬ ∃ w, Val w := by
  constructor
  · intro h ⟨w,hw⟩
    obtain ⟨p,hp,he⟩ := coverage w
    exact h p hp (by simpa [he] using hw)
  · intro h p _ hv
    exact h ⟨extract p,hv⟩

theorem conditional_robust_iff_unsat (Sat U : Prop)
    (equiv : U ↔ ¬ Sat) :
    (Sat → U) ↔ ¬ Sat := by
  constructor
  · intro h hs
    exact equiv.mp (h hs) hs
  · intro h hs
    exact False.elim (h hs)

theorem robust_provider_witness {W : Type} (Val : W → Prop)
    (provider : Option W)
    (actualYES : Bool)
    (yes_has : actualYES = true → ∃ w, provider = some w ∧ Val w)
    (coverage : (∃ w, Val w) → actualYES = true)
    (hs : ∃ w, Val w) :
    ∃ w, provider = some w ∧ Val w := yes_has (coverage hs)

theorem padding_preserves_failure (preamble suffix : Prop)
    (h : ¬ suffix) : ¬ (preamble ∧ suffix) := fun hp => h hp.2

#print axioms robust_iff_unsat
#print axioms conditional_robust_iff_unsat
#print axioms robust_provider_witness
#print axioms padding_preserves_failure
