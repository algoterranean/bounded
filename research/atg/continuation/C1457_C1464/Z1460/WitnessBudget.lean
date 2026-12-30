import Init
namespace Z1460

def Pass (yes valid witness : Bool) : Prop := if yes then witness = true else valid = false

theorem verified_budget_exclusion {A : Type} (valid eligible : A → Prop)
    (found : Prop) (complete : ∀ a, valid a → eligible a → found)
    (noneFound : ¬ found) : ∀ a, valid a → ¬ eligible a := by
  intro a ha he
  exact noneFound (complete a ha he)

theorem force_pass (found submitted : Bool) :
    Pass (found || submitted) submitted (found || submitted) := by
  cases found <;> cases submitted <;> simp [Pass]

theorem actual_upgrade_budget_failure (found first later : Bool)
    (h : ¬ Pass (found || first) later (found || first)) :
    found = false ∧ first = false ∧ later = true := by
  cases found <;> cases first <;> cases later <;> simp_all [Pass]

theorem unit_minor_entries {J L : Type} [DecidableEq L]
    (c : J → L) (inj : ∀ i j, c i = c j → i = j)
    (i j : J) : (if c i = c j then (1 : Int) else 0) = 1 ↔ i = j := by
  constructor
  · intro h
    split at h
    · exact inj i j (by assumption)
    · contradiction
  · intro h
    subst j
    simp

#print axioms verified_budget_exclusion
#print axioms force_pass
#print axioms actual_upgrade_budget_failure
#print axioms unit_minor_entries
end Z1460
