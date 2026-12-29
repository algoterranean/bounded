import Std
namespace L2358
theorem union_budget (bad slots each total : Nat)
    (hb : bad ≤ slots * each) (h : slots * each < total) :
    bad < total := Nat.lt_of_le_of_lt hb h
theorem safe_key (all bad : Nat) (h : bad < all) :
    0 < all - bad := by omega
theorem represented_sound (accept truth : Prop) (noBad : ¬ (accept ∧ ¬ truth))
    (h : accept) : truth := by
  apply Classical.byContradiction
  intro ht
  exact noBad ⟨h,ht⟩
theorem independent_test (X A : Type) (bad : X → A → Prop)
    (fixed : A) (safe : ∀ a x, ¬ bad x a) (x : X) : ¬ bad x fixed :=
  safe fixed x
theorem advice_all_pairs (X P : Type) (bad : X → P → Prop)
    (k : X) (h : ∀ a : P, ¬ bad k a) : ¬ ∃ p, bad k p := by
  intro ⟨p,hp⟩; exact h p hp
theorem verifier_composition (X P : Type) (produce : X → P)
    (verify : X → P → Bool) (truth : X → Prop)
    (exactness : ∀ x, verify x (produce x) = true ↔ truth x) :
    ∀ x, verify x (produce x) = true ↔ truth x := exactness
#print axioms union_budget
#print axioms safe_key
#print axioms represented_sound
#print axioms independent_test
#print axioms advice_all_pairs
#print axioms verifier_composition
end L2358
