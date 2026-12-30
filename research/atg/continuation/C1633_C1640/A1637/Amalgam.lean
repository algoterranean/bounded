import Std

theorem protected_nonamalgamation {W : Type}
    (left right anchor : W → Prop)
    (lift : ∀ x y, left x → right y → ∃ a, anchor a)
    (hL : ∃ x, left x) (hR : ∃ y, right y)
    (protect : ¬ ∃ a, anchor a) :
    False := by
  obtain ⟨x,hx⟩ := hL
  obtain ⟨y,hy⟩ := hR
  exact protect (lift x y hx hy)

theorem projected_list_success {A Y : Type}
    (validA : A → Prop) (validY : Y → Prop)
    (project : A → Y)
    (sound : ∀ a, validA a → validY (project a))
    (good : ∃ a, validA a) :
    ∃ y, validY y := by
  obtain ⟨a,ha⟩ := good
  exact ⟨project a,sound a ha⟩

theorem finite_complement_survives (univ left right : Nat)
    (h : left + right < univ) :
    0 < univ - (left + right) := Nat.sub_pos_of_lt h

theorem fuel_relative_obstruction {F W J : Type}
    (fuel : F → Prop) (witness : W → Prop) (violation : J → Prop)
    (transport : ∀ f w, fuel f → witness w → ∃ j, violation j)
    (knownFuel : ∃ f, fuel f) (protect : ¬ ∃ j, violation j) :
    ¬ ∃ w, witness w := by
  intro ⟨w,hw⟩
  obtain ⟨f,hf⟩ := knownFuel
  exact protect (transport f w hf hw)

#print axioms protected_nonamalgamation
#print axioms projected_list_success
#print axioms finite_complement_survives
#print axioms fuel_relative_obstruction
