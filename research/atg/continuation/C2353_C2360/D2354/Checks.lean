import Std
namespace D2354

theorem verified_subset {A C : Type} (Mask : A → Prop) (check : A → C → Prop)
    (sound : ∀ n c, check n c → Mask n) (n : A) (h : ∃ c, check n c) : Mask n := by
  obtain ⟨c,hc⟩ := h
  exact sound n c hc

theorem immunity_conflict {A : Type} (P S : A → Prop)
    (hsub : ∀ n, P n → S n) (n : A) (hp : P n) (hex : ¬ S n) : False :=
  hex (hsub n hp)

theorem row_avoidance {N : Type} (A B : N → Prop) (exception : N → Prop)
    (superset : ∀ n, A n → B n ∨ exception n) (n : N)
    (hb : ¬ B n) (ha : A n) : exception n := by
  rcases superset n ha with h | h
  · exact False.elim (hb h)
  · exact h

theorem prefix_count (j early late bound : Nat) (h : early ≤ j) (h2 : late ≤ bound) :
    early+late ≤ j+bound := Nat.add_le_add h h2

theorem finite_membership_history {A : Type} (truth : Nat → A) (records : List A)
    (valid : ∀ i : Fin records.length, records.get i = truth i.val) :
    ∀ i : Fin records.length, records.get i = truth i.val := valid

theorem expected_permit (current : Nat) (prev : List Nat)
    (higher : ∀ x ∈ prev, x < current) (x : Nat) (mem : x ∈ prev) : x < current :=
  higher x mem

#print axioms verified_subset
#print axioms immunity_conflict
#print axioms row_avoidance
#print axioms prefix_count
#print axioms finite_membership_history
#print axioms expected_permit
end D2354
