import Std
namespace C1154

def Unbounded (P : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ P m

theorem unbounded_mono {P Q : Nat → Prop} (h : ∀ m, P m → Q m)
    (hp : Unbounded P) : Unbounded Q := by
  intro n
  obtain ⟨m, hnm, hm⟩ := hp n
  exact ⟨m, hnm, h m hm⟩

theorem diagonal_permit {P : Nat → Prop} {A : Nat → Nat → Prop}
    (diag : ∀ m, A 0 m ↔ P m)
    (only : ∀ j m, A j m → P m)
    (safe : ¬ Unbounded (fun m => P m ∧ A 0 m))
    (cover : (∀ j, ¬ Unbounded (A j)) → Unbounded P) : False := by
  have nP : ¬ Unbounded P := by
    intro hp
    exact safe (unbounded_mono (fun m hm => ⟨hm, (diag m).mpr hm⟩) hp)
  apply nP
  apply cover
  intro j hj
  exact nP (unbounded_mono (only j) hj)

theorem halt_bound_decides (halt : Nat → Nat → Prop) (B : Nat → Nat)
    (bound : ∀ e t, halt e t → t ≤ B e) (e : Nat) :
    (∃ t, halt e t) ↔ (∃ t, t ≤ B e ∧ halt e t) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, bound e t ht, ht⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

theorem count_supplies_halt_bound (t b c : Nat)
    (count : t + 1 ≤ c) (modulus : c ≤ b) : t ≤ b := by omega

-- Same tail overhead in the clock-selector normal form.
theorem clock_selector_split {A U : Nat → Prop} (j : Nat)
    (h : ∀ m, j ≤ m → A m → U m) :
    ∀ m, A m → m < j ∨ U m := by
  intro m hm
  by_cases hj : j ≤ m
  · exact Or.inr (h m hj hm)
  · exact Or.inl (Nat.lt_of_not_ge hj)

theorem hard_selector_finite {A U : Nat → Prop} (j : Nat)
    (h : ∀ m, j ≤ m → A m → U m) (hu : ¬ Unbounded U) :
    ¬ Unbounded A := by
  intro ha
  apply hu
  intro n
  obtain ⟨m,hm,hma⟩ := ha (max n j)
  exact ⟨m, Nat.le_trans (Nat.le_max_left n j) hm,
    h m (Nat.le_trans (Nat.le_max_right n j) hm) hma⟩

-- Universal guard plus finite negative catalog prefix.
theorem catalog_compat {R : Nat → Prop} {Neg : Nat → Prop} (j : Nat)
    (guard : ∀ r, j ≤ r → R r → False)
    (negative : ∀ r, r < j → R r → Neg r)
    (safe : ∀ r, r < j → ¬ Neg r) : ∀ r, ¬ R r := by
  intro r hr
  by_cases h : j ≤ r
  · exact guard r h hr
  · have lt : r < j := Nat.lt_of_not_ge h
    exact safe r lt (negative r lt hr)

#print axioms catalog_compat
#print axioms unbounded_mono
#print axioms diagonal_permit
#print axioms halt_bound_decides
#print axioms count_supplies_halt_bound
#print axioms clock_selector_split
#print axioms hard_selector_finite
end C1154
