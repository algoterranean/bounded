import Std

namespace ATGRoot1759

theorem lower_not_extra (g h e : Nat) (lower : g < h) (extra : h ≤ e) :
    g ≠ e := by omega

theorem readout_negative {G Z S : Type}
    (eligible : G → Z → Prop) (signedP : G → S → Prop)
    (satPositive : Prop)
    (positive : satPositive)
    (safe : ∀ j z s, eligible j z → signedP j s → ¬satPositive) :
    ¬(∃ j z s, eligible j z ∧ signedP j s) := by
  rintro ⟨j,z,s,he,hs⟩
  exact safe j z s he hs positive

theorem filter_obstruction {G Z S : Type}
    (eligible : G → Z → Prop) (signedP signedE : G → S → Prop)
    (satPositive satE : Prop)
    (positive : satPositive)
    (project : satE → ∃ j z s, eligible j z ∧ signedP j s)
    (safe : ∀ j z s, eligible j z → signedP j s → ¬satPositive)
    (noFilter : ∀ j z s, eligible j z → ¬signedE j s)
    (complete : ¬satE → ∃ j z s, eligible j z ∧ signedE j s) : False := by
  have negE : ¬satE := fun h =>
    readout_negative eligible signedP satPositive positive safe (project h)
  obtain ⟨j,z,s,he,hs⟩ := complete negE
  exact noFilter j z s he hs

theorem cutoff_is_filter (j b : Nat) (h : j ≤ b) :
    (fun x : Nat => x ≤ b) j := h

#print axioms lower_not_extra
#print axioms readout_negative
#print axioms filter_obstruction
#print axioms cutoff_is_filter
end ATGRoot1759
