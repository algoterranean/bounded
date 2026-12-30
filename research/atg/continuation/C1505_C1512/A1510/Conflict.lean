import Std

theorem unitPathConflict (a b : Bool) (h : a=true → b=false)
    (ha : a=true) (hb : b=true) : False := by
  have hc := h ha
  rw [hb] at hc
  contradiction

theorem conflictPin (a b : Bool) (h : ¬(a=true ∧ b=true)) :
    a=false ∨ b=false := by
  cases a <;> cases b <;> simp_all

theorem protectedChoice (a b : Bool) (ha : a=true)
    (h : ¬(a=true ∧ b=true)) : b=false := by
  rcases conflictPin a b h with ha' | hb
  · simp_all
  · exact hb

theorem disclosureCriterion {ι : Type} (M R : ι → Prop) (E : ι → ι → Prop) :
    ((∀ i, M i → R i) ∧ (∀ i j, E i j → R i ∨ R j)) ↔
      (¬ ∃ i, M i ∧ ¬R i) ∧ (¬ ∃ i j, E i j ∧ ¬R i ∧ ¬R j) := by
  classical
  constructor
  · intro h
    constructor
    · rintro ⟨i,hi,hr⟩
      exact hr (h.1 i hi)
    · rintro ⟨i,j,he,hi,hj⟩
      exact (h.2 i j he).elim hi hj
  · intro h
    constructor
    · intro i hi
      by_cases hr : R i
      · exact hr
      · exact False.elim (h.1 ⟨i,hi,hr⟩)
    · intro i j he
      by_cases hi : R i
      · exact Or.inl hi
      · by_cases hj : R j
        · exact Or.inr hj
        · exact False.elim (h.2 ⟨i,j,he,hi,hj⟩)
#print axioms conflictPin
#print axioms disclosureCriterion
