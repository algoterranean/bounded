import Std
namespace L2070

theorem nodup_subset_length {A : Type} [DecidableEq A] (xs ys : List A)
    (hd : xs.Nodup) (hs : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      have hx : x ∈ ys := hs x (by simp)
      have hnd := List.nodup_cons.mp hd
      have hsub : ∀ a ∈ xs, a ∈ ys.erase x := by
        intro a ha
        have hn : a ≠ x := by
          intro he
          subst a
          exact hnd.1 ha
        exact (List.mem_erase_of_ne hn).mpr (hs a (by simp [ha]))
      have hh := ih (ys.erase x) hnd.2 hsub
      rw [List.length_erase_of_mem hx] at hh
      have hp := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega

theorem support_excludes_roster {A : Type} [DecidableEq A] (support roster : List A)
    (r : Nat) (hb : support.length ≤ r) (hl : roster.length = r+1)
    (hd : roster.Nodup) : ¬ (∀ a ∈ roster, a ∈ support) := by
  intro h
  have hh := nodup_subset_length roster support hd h
  omega

theorem individual_not_aggregate {Q Z : Type} (Good : Q → Z → Prop)
    (R : Q → Prop) (Aggregate : Prop)
    (h : ∀ q, R q → ∃ z, Good q z)
    (hne : ¬ Aggregate) : (∀ q, R q → ∃ z, Good q z) ∧ ¬ Aggregate :=
  ⟨h,hne⟩

theorem carrier_conflict {Q Z : Type} (Good : Q → Z → Prop)
    (R : Q → Prop) (Carrier Aggregate : Prop)
    (coverage : ∀ q, R q → ∃ z, Good q z)
    (collect : Carrier → (∀ q, R q → ∃ z, Good q z) → Aggregate)
    (guard : ¬ Aggregate) : ¬ Carrier := by
  intro hc
  exact guard (collect hc coverage)

theorem first_bad_excluded {Q : Type} (Roster Valid : Q → Prop)
    (ok : Prop) (all : ∀ q, Roster q → Valid q)
    (extractBad : ¬ ok → ∃ q, Roster q ∧ ¬ Valid q) : ok := by
  classical
  by_cases h : ok
  · exact h
  · obtain ⟨q,hr,hv⟩ := extractBad h
    exact False.elim (hv (all q hr))

#print axioms nodup_subset_length
#print axioms support_excludes_roster
#print axioms individual_not_aggregate
#print axioms carrier_conflict
#print axioms first_bad_excluded
end L2070
