import Std

-- Abstract integral incidence/valuation identities. Smith decomposition,
-- actual KPT checker and full local-global theorem external mathematics.
theorem unit_incidence_pivot
    {A F W : Type} [DecidableEq F] (key : A → F)
    (val : F → W → Bool) (chooseA : F → A) (chooseW : A → W)
    (reach : ∀ f, key (chooseA f)=f)
    (sourceValid : ∀ f, val f (chooseW (chooseA f))=true) :
    ∀ f g, (if key (chooseA f)=g then val g (chooseW (chooseA f)) else false)
       = decide (f=g) := by
  intro f g
  rw [reach f]
  by_cases h : f=g
  · subst g
    simp [sourceValid f]
  · simp [h]

theorem primitive_power_bad_tuple
    (a b extra : Nat) (h : a < b) : a < b + extra := by omega

theorem primitive_zero_coordinate_cost (a n : Nat) : a+n*0=a := by simp

theorem scalar_power_precision_bound (a b n : Nat) (h : b ≤ n*a) : b ≤ a*n := by
  simpa [Nat.mul_comm] using h

theorem denominator_tuple_upper (delta : Nat → Nat) (D : Nat)
    (bounded : ∀ i, delta i ≤ D) : ∀ l : List Nat, (l.map delta).sum ≤ l.length*D := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := bounded a
    omega

#print axioms unit_incidence_pivot
#print axioms primitive_power_bad_tuple
#print axioms primitive_zero_coordinate_cost
#print axioms scalar_power_precision_bound
#print axioms denominator_tuple_upper
