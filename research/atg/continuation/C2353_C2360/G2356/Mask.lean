import Std
namespace ATG.G2356
theorem sound_selected {N : Type} (hit cert : N → Nat → Prop)
    (sound : ∀ n j, cert n j → ¬ hit n j)
    (chosen : Nat → N) (i j : Nat)
    (h : j≤i) (covered : ∀ k, k≤i → cert (chosen i) k) :
    ¬ hit (chosen i) j := sound _ _ (covered j h)

theorem conflict_before_stage {i j : Nat} (h : ¬ j≤i) : i<j := by omega

theorem upper_envelope_last (n a N : Nat)
    (covered : a≤n → n<N) : n < max a N := by
  by_cases h : a≤n
  · exact Nat.lt_of_lt_of_le (covered h) (Nat.le_max_right a N)
  · exact Nat.lt_of_lt_of_le (by omega : n<a) (Nat.le_max_left a N)

theorem diagonal_no_cert (Cert Valid : Prop)
    (equiv : Valid ↔ Cert) (sound : Cert → ¬ Valid) : ¬ Cert :=
  fun h => sound h (equiv.mpr h)

theorem diagonal_completeness_impossible (Cert Valid : Prop)
    (equiv : Valid ↔ Cert) (sound : Cert → ¬ Valid)
    (complete : ¬Valid → Cert) : False := by
  have no : ¬Cert := diagonal_no_cert _ _ equiv sound
  exact no (complete (fun h => no (equiv.mp h)))

theorem syndrome_sound (x y : Bool) (h : x ≠ y) :
    ¬ x = y := h

#print axioms sound_selected
#print axioms conflict_before_stage
#print axioms upper_envelope_last
#print axioms diagonal_no_cert
#print axioms diagonal_completeness_impossible
#print axioms syndrome_sound
end ATG.G2356
