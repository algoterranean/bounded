import Std
namespace A1690

-- The local correctness invariant at each topologically ordered node gives
-- correctness for every represented finite prefix.
theorem local_to_all (P : Nat → Prop)
    (h : ∀ i, (∀ j < i, P j) → P i) : ∀ i, P i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind n ih => exact h n (fun j hj => ih j hj)

theorem protected_disjoint {Sat Cert Omitted : Prop}
    (transport : Sat → Cert → Omitted) (h : ¬ Omitted) :
    ¬ (Sat ∧ Cert) := by
  intro hc
  exact h (transport hc.1 hc.2)

theorem exhaustive {Sat Cert Omitted : Prop}
    (transport : Sat → Cert → Omitted) (h : ¬ Omitted)
    (cover : ¬ Sat → Cert) : (Sat ∨ Cert) ∧ ¬ (Sat ∧ Cert) := by
  constructor
  · by_cases hs : Sat
    · exact Or.inl hs
    · exact Or.inr (cover hs)
  · exact protected_disjoint transport h

theorem extra_template_truth {A Eval : Prop}
    (translate : A ↔ Eval) (h : A) : Eval := translate.mp h

#print axioms local_to_all
#print axioms protected_disjoint
#print axioms exhaustive
#print axioms extra_template_truth
end A1690
