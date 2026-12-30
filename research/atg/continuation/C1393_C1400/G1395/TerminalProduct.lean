import Std
namespace G1395

theorem local_certificate_negative {Prefix Yes Valid Success : Prop}
    (winning : ¬ Success)
    (assemble : Prefix → Yes → Valid → Success)
    (pre : Prefix) (yes : Yes) : ¬ Valid :=
  fun valid => winning (assemble pre yes valid)

theorem product_negative {Prefix Yes Valid Success : Prop}
    (winning : ¬ Success)
    (assemble : Prefix → Yes → Valid → Success) :
    ¬ ((Prefix ∧ Yes) ∧ Valid) :=
  fun h => winning (assemble h.1.1 h.1.2 h.2)

theorem projected_negative {H J : Prop} (project : H → J) (neg : ¬ J) : ¬ H :=
  fun w => neg (project w)

theorem monotone_upper_negative {n : Nat} {eval : (Fin n → Bool) → Bool}
    (mono : ∀ a b, (∀ i, a i = true → b i = true) → eval a = true → eval b = true)
    (upper actual : Fin n → Bool) (le : ∀ i, actual i = true → upper i = true)
    (bad : eval upper = false) : eval actual = false := by
  cases h : eval actual with
  | false => rfl
  | true => have h' := mono actual upper le h; rw [bad] at h'; contradiction

#print axioms local_certificate_negative
#print axioms product_negative
#print axioms projected_negative
#print axioms monotone_upper_negative
end G1395
