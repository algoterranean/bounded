import Std
namespace R2353

-- Exact mask barrier: an infinite P routine eventually sees a first acceptance
-- after activation; that very point is excluded by its singleton row.
theorem active_first_outside (j n : Nat) (active : Nat → Nat → Prop)
    (A : Nat → Nat → Prop)
    (S : Nat → Prop)
    (defS : ∀ t, S t ↔ ∀ i, active i t → ¬A i t)
    (hact : active j n) (hit : A j n) : ¬ S n :=
  fun h => (defS n).mp h j hact hit

theorem no_subset_from_excluded_accept (D S : Nat → Prop)
    (n : Nat) (hd : D n) (hs : ¬ S n) : ¬ (∀ t,D t → S t) :=
  fun sub => hs (sub n hd)

theorem unique_row {A : Nat → Prop} (t i j : Nat)
    (hi : t ≤ i ∧ A i ∧ ∀ k,t ≤ k → k < i → ¬ A k)
    (hj : t ≤ j ∧ A j ∧ ∀ k,t ≤ k → k < j → ¬ A k) :
    i = j := by
  by_cases h : i < j
  · exact False.elim (hj.2.2 i hi.1 h hi.2.1)
  · by_cases h' : j < i
    · exact False.elim (hi.2.2 j hj.1 h' hj.2.1)
    · omega

theorem packet_cap_exclusion (length fuel : Nat)
    (needs : length ≤ fuel) (cap : fuel < length) : False := by omega

theorem large_trace_not_poly (L T cap : Nat)
    (packet : T ≤ L) (super : cap < T) : cap < L := Nat.lt_of_lt_of_le super packet

theorem late_upgrade {W : Type} (Val : W → Prop) (early late : W)
    (first : ¬ Val early) (later : Val late) :
    (¬Val early) ∧ ¬ (¬Val late) := ⟨first,fun h => h later⟩

theorem last_index_count (n N : Nat) (h : n < N) : n ≤ N := by omega

theorem log_power_threshold (L C : Nat) (h : 2*C < L) :
    C*(1+L) < L*L := by
  have hl : 1 ≤ L := by omega
  have h1 : C*(1+L) ≤ C*(2*L) := Nat.mul_le_mul_left C (by omega)
  have h2 : 2*C*L < L*L := Nat.mul_lt_mul_of_pos_right h (by omega)
  have he : C*(2*L) = 2*C*L := by
    rw [←Nat.mul_assoc,Nat.mul_comm C 2]
  exact Nat.lt_of_le_of_lt (he ▸ h1) h2

#print axioms active_first_outside
#print axioms no_subset_from_excluded_accept
#print axioms unique_row
#print axioms packet_cap_exclusion
#print axioms large_trace_not_poly
#print axioms late_upgrade
#print axioms last_index_count
#print axioms log_power_threshold
end R2353
