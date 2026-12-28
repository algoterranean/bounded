import Std

theorem protected_fuel_ceiling {F J : Type} (available : F → Prop)
    (bad : J → Prop) (hOmit : ¬ ∃ j, bad j)
    (exhaust : ∀ f, available f → ∃ j, bad j) :
    ∀ f, ¬ available f := by
  intro f hf
  exact hOmit (exhaust f hf)

theorem gap_blocks_full_table {W R : Type}
    (eligible : W → Prop) (encode : W → R) (listed : R → Prop)
    (full : ∀ w, eligible w → listed (encode w))
    (gap : ∃ w, eligible w ∧ ¬ listed (encode w)) :
    False := by
  obtain ⟨w,hw,hn⟩ := gap
  exact hn (full w hw)

theorem complete_window_positive {R P W : Type}
    (short : R → Prop) (pin : R → P → Prop)
    (valid : R → P → W → Prop) (yes : R → P → Prop)
    (stored : R → P → W)
    (truth : ∀ r q, short r → pin r q → yes r q → valid r q (stored r q)) :
    ∀ r q, short r → pin r q → yes r q → ∃ w, valid r q w := by
  intro r q hr hq hyes
  exact ⟨stored r q,truth r q hr hq hyes⟩

theorem complete_window_negative {R P W : Type}
    (short : R → Prop) (pin : R → P → Prop)
    (valid : R → P → W → Prop) (yes : R → P → Prop)
    (truth : ∀ r q, short r → pin r q → (yes r q ↔ ∃ w, valid r q w)) :
    ∀ r q, short r → pin r q → ¬ yes r q → ¬ ∃ w, valid r q w := by
  intro r q hr hp hn hw
  exact hn ((truth r q hr hp).mpr hw)

#print axioms protected_fuel_ceiling
#print axioms gap_blocks_full_table
#print axioms complete_window_positive
#print axioms complete_window_negative
