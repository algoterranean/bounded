import Std

def verdict (firstValid providerValid : Bool) : Bool := firstValid || providerValid
def pass (yes validChallenge storedValid : Bool) : Prop :=
  if yes then storedValid = true else validChallenge = false

theorem fresh_pass (w h : Bool) :
    pass (verdict w h) w (w || h) := by
  cases w <;> cases h <;> rfl

theorem repeat_failure_exact (w h later : Bool) :
    ¬ pass (verdict w h) later (w || h) ↔
      w = false ∧ h = false ∧ later = true := by
  cases w <;> cases h <;> cases later <;> simp [pass, verdict]

theorem upgrade_guard_pass (w h later : Bool)
    (guard : later = true → w = true ∨ h = true) :
    pass (verdict w h) later (w || h) := by
  cases w <;> cases h <;> cases later <;> simp_all [pass, verdict]

theorem positive_provider_no_trust {W : Type} (Val : W → Prop)
    (candidate : Option W) (accepted : W → Bool)
    (sound : ∀ w, accepted w = true → Val w)
    (has : ∃ w, candidate = some w ∧ accepted w = true) :
    ∃ w, Val w := by
  obtain ⟨w,_,hw⟩ := has
  exact ⟨w,sound w hw⟩

#print axioms fresh_pass
#print axioms repeat_failure_exact
#print axioms upgrade_guard_pass
#print axioms positive_provider_no_trust
