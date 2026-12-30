import Std

theorem causal_two_sided_success {Program : Type}
    (represented incompatible : Prop)
    (checkedPositive checkedNegative : Program → Prop)
    (h : represented ∨ incompatible)
    (positiveProgram : represented → ∃ p, checkedPositive p)
    (negativeProgram : incompatible → ∃ p, checkedNegative p) :
    ∃ p, checkedPositive p ∨ checkedNegative p := by
  rcases h with hp | hn
  · obtain ⟨p,hp'⟩ := positiveProgram hp
    exact ⟨p,Or.inl hp'⟩
  · obtain ⟨p,hn'⟩ := negativeProgram hn
    exact ⟨p,Or.inr hn'⟩

theorem fair_stage_includes (programSize runtime : Nat) :
    programSize ≤ max programSize runtime ∧
    runtime ≤ max programSize runtime :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

theorem early_within_cap (work earlyBound cap : Nat)
    (h : work ≤ earlyBound) (hcap : earlyBound ≤ cap) : work ≤ cap :=
  Nat.le_trans h hcap

theorem remaining_case (represented incompatible : Prop)
    (miss : ¬ (represented ∨ incompatible)) :
    ¬ represented ∧ ¬ incompatible := by
  exact ⟨fun h => miss (Or.inl h), fun h => miss (Or.inr h)⟩

#print axioms causal_two_sided_success
#print axioms fair_stage_includes
#print axioms early_within_cap
#print axioms remaining_case
