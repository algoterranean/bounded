import Std

theorem protected_fuel_forces_right {Fuel W P : Type}
    (fuelOK : Fuel → Prop) (right : W → Prop) (refutesRight : P → Prop)
    (refutesAnchor : P → Prop)
    (exhaust : ∀ f, fuelOK f → (∃ w, right w) ∨ ∃ p, refutesRight p)
    (compose : ∀ p, refutesRight p → ∃ q, refutesAnchor q)
    (protect : ¬ ∃ q, refutesAnchor q)
    (existsFuel : ∃ f, fuelOK f) :
    ∃ w, right w := by
  obtain ⟨f,hf⟩ := existsFuel
  rcases exhaust f hf with h | ⟨p,hp⟩
  · exact h
  · exact False.elim (protect (compose p hp))

theorem fuel_and_left_incompatible {Fuel W : Type}
    (fuelOK : Fuel → Prop) (left right anchor : W → Prop)
    (force : ∀ f, fuelOK f → ∃ y, right y)
    (lift : ∀ x y, left x → right y → ∃ a, anchor a)
    (protect : ¬ ∃ a, anchor a) :
    ¬ ((∃ f, fuelOK f) ∧ ∃ x, left x) := by
  intro ⟨⟨f,hf⟩,⟨x,hx⟩⟩
  obtain ⟨y,hy⟩ := force f hf
  exact protect (lift x y hx hy)

theorem record_supplies_fuel {Record Fuel : Type}
    (valid : Record → Prop) (fuelOK : Fuel → Prop)
    (extract : Record → Fuel)
    (sound : ∀ r, valid r → fuelOK (extract r))
    (existsRecord : ∃ r, valid r) :
    ∃ f, fuelOK f := by
  obtain ⟨r,hr⟩ := existsRecord
  exact ⟨extract r,sound r hr⟩

theorem timer_clock_enough (marks elapsed recordLength : Nat)
    (ticks : marks ≤ elapsed) (recordCovers : elapsed ≤ recordLength) :
    marks ≤ recordLength := Nat.le_trans ticks recordCovers

#print axioms protected_fuel_forces_right
#print axioms fuel_and_left_incompatible
#print axioms record_supplies_fuel
#print axioms timer_clock_enough
