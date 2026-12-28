import Std

-- Elementary reduction abstraction. Actual FP closure and NP/coNP are paper-level.
theorem decreasing_lift_complements {X Y : Type}
    (satX : X → Bool) (satY : Y → Bool) (L : X → Y)
    (b0 b1 : Bool)
    (h : ∀ x, satY (L x) = (if satX x then b1 else b0))
    (h0 : b0 = true) (h1 : b1 = false) :
    ∀ x, satY (L x) = !(satX x) := by
  intro x
  rw [h, h0, h1]
  cases satX x <;> rfl

theorem no_complement_forces_positive {X Y : Type}
    (satX : X → Bool) (satY : Y → Bool) (L : X → Y)
    (b0 b1 : Bool)
    (h : ∀ x, satY (L x) = (if satX x then b1 else b0))
    (noComp : ¬ ∀ x, satY (L x) = !(satX x)) :
    b0 = true → b1 = true := by
  intro h0
  cases hb : b1 with
  | true => rfl
  | false => exact False.elim (noComp (decreasing_lift_complements satX satY L b0 b1 h h0 hb))

theorem opposite_lifts_force_equal (a b : Bool)
    (h1 : a = true → b = true) (h2 : b = true → a = true) :
    a = b := by
  cases a <;> cases b <;> simp_all

theorem ambient_negative_preserves {H M : Type} (embed : H → M)
    (valid : M → Prop) (h : ¬ ∃ w, valid w) :
    ¬ ∃ w, valid (embed w) := by
  intro hex
  obtain ⟨w, hw⟩ := hex
  exact h ⟨embed w, hw⟩

#print axioms decreasing_lift_complements
#print axioms no_complement_forces_positive
#print axioms opposite_lifts_force_equal
#print axioms ambient_negative_preserves
