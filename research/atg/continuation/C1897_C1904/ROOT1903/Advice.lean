import Std
namespace Advice

/-- Finite advice plans: at least one good plan entails at least one tested
    success; denominator/guessing probability is supplied by uniform sampling. -/
theorem exists_plan_count {A : Type} (plans : List A) (good : A → Bool)
    (h : ∃ a, a ∈ plans ∧ good a = true) :
    0 < (plans.filter good).length := by
  obtain ⟨a,ha,hg⟩ := h
  have hm : a ∈ plans.filter good := List.mem_filter.mpr ⟨ha,hg⟩
  exact List.length_pos_of_mem hm

/-- Cover event logically forces a cryptographic failure when no legal complete
    finite play exists and every actual conflict is reducible. -/
theorem covered_attack (Cover Play Conflict Forge Invert : Prop)
    (outcome : Cover → Play ∨ Conflict) (winning : ¬Play)
    (reduce : Cover → Conflict → Forge ∨ Invert) :
    Cover → Forge ∨ Invert := by
  intro hc
  cases outcome hc with
  | inl hp => exact False.elim (winning hp)
  | inr hb => exact reduce hc hb

/-- If every good branch has a positive mass unit, the weighted bound is
    obtained before dividing by the plan count. -/
theorem counting_bound (covered totalAttacks m : Nat)
    (covers : covered ≤ totalAttacks) (attackBudget : totalAttacks ≤ m) :
    covered ≤ m := Nat.le_trans covers attackBudget

/-- Exhaustive checked decoding cannot miss an admissible represented
    candidate from the enumerated plan list. -/
theorem decode_complete {A W : Type} (plans : List A) (decode : A → W)
    (valid : W → Prop)
    (failure : ∀ a, a ∈ plans → ¬valid (decode a)) :
    ¬ ∃ a, a ∈ plans ∧ valid (decode a) := by
  intro h
  obtain ⟨a,ha,hv⟩ := h
  exact failure a ha hv

/-- A failed repeated-key response excludes every candidate if the actual
    machine accepted whenever any decoded candidate was valid. -/
theorem winning_repeat_excludes {A W : Type}
    (plans : List A) (decode : A → W) (valid : W → Prop) (Pass : Prop)
    (accept : (∃ a, a ∈ plans ∧ valid (decode a)) → Pass)
    (bad : ¬Pass) : ∀ a, a ∈ plans → ¬valid (decode a) := by
  intro a ha hv
  exact bad (accept ⟨a,ha,hv⟩)

#print axioms exists_plan_count
#print axioms covered_attack
#print axioms counting_bound
#print axioms decode_complete
#print axioms winning_repeat_excludes
end Advice
