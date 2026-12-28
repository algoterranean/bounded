import Std
namespace C1156

-- Abstract proof-length relation; guards inspect only the base proof system.
def Guard (hasSmall : Nat → Prop) (a b : Nat) : Prop :=
  ¬ hasSmall a ∧ ¬ hasSmall b

theorem guard_extract_or_base (hasSmall : Nat → Prop) (a b : Nat)
    (ta : Prop) (tb : Prop) (h : ta ∨ tb) :
    hasSmall a ∨ hasSmall b ∨ (Guard hasSmall a b ∧ (ta ∨ tb)) := by
  classical
  by_cases ha : hasSmall a
  · exact Or.inl ha
  · by_cases hb : hasSmall b
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨⟨ha,hb⟩,h⟩)

theorem base_fdp_blocks_guard {small : Nat → Prop} {a b}
    (fdp : small a ∨ small b) : ¬ Guard small a b := by
  rintro ⟨ha,hb⟩
  rcases fdp with h | h
  · exact ha h
  · exact hb h

theorem guard_monotone {smallLarge smallSmall : Nat → Prop}
    (h : ∀ t, smallSmall t → smallLarge t) {a b}
    (g : Guard smallLarge a b) : Guard smallSmall a b :=
  ⟨fun x => g.1 (h a x), fun x => g.2 (h b x)⟩

-- First-extra-rule argument on a finite proof tree.
inductive Derivation where
  | base
  | combine (left right : Derivation)
  | extraction (sub : Derivation)

def Derivation.HasExtra : Derivation → Prop
  | .base => False
  | .combine l r => l.HasExtra ∨ r.HasExtra
  | .extraction _ => True

def Derivation.Valid (allow : Derivation → Prop) : Derivation → Prop
  | .base => True
  | .combine l r => l.Valid allow ∧ r.Valid allow
  | .extraction p => p.Valid allow ∧ allow p

theorem no_first_extra (allow : Derivation → Prop)
    (blocks : ∀ p, ¬ p.HasExtra → ¬ allow p) (d : Derivation)
    (valid : d.Valid allow) : ¬ d.HasExtra := by
  induction d with
  | base => simp [Derivation.HasExtra]
  | combine l r il ir =>
    intro h
    rcases h with h | h
    · exact il valid.1 h
    · exact ir valid.2 h
  | extraction p ih =>
    intro _
    exact blocks p (ih valid.1) valid.2

theorem finite_prefix_disables (bound : Nat) (S : Nat → Nat)
    (h : ∀ s, s ≤ bound → S s ≤ bound)
    (a : Nat) (ha : bound ≤ a) :
    ∀ s, s ≤ bound → S s ≤ a := by
  intro s hs
  exact Nat.le_trans (h s hs) ha

#print axioms guard_extract_or_base
#print axioms base_fdp_blocks_guard
#print axioms guard_monotone
#print axioms no_first_extra
#print axioms finite_prefix_disables
end C1156
